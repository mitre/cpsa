"""Maintainer check for keeping the manual's executable examples up to date.

Run this from a Git checkout with explicitly selected, already-built CPSA tools:
    python3 doc/examples/check-examples.py --bin-dir /absolute/path/to/bin \
        --results-dir /tmp/cpsa-example-check

This script and its companion cases.json are repository maintenance tools,
excluded from both the source release and installed package. They check the
manual's example copies, not the regression suite or the manual's prose/layout.
Only the Python standard library is needed; ordinary CPSA use needs neither.

cases.json records the reviewed release version, query/shape/fringe counts and
SAS-to-primary query mappings. Update it deliberately when an example changes;
do not infer new expectations merely because a fresh analysis produced them.
The manifest stays beside this script even when --examples-dir selects a copy
of installed examples and --expectations-dir selects release-source baselines.

Check mode never changes sources or expectations. All commands run on temporary
copies; their outputs and diagnostics remain under --results-dir for review.
--refresh permits generated version/provenance updates and new baselines only
after all selected checks pass. It rejects structural changes to existing
results, so it cannot silently approve a changed analysis. Review those changes
separately before replacing a baseline. A refresh backs up previous files, but
its final sequence of copies is not an atomic filesystem transaction.
"""
import argparse
import difflib
import json
import math
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path
import xml.etree.ElementTree as ET

HERE = Path(__file__).resolve().parent


def parse(text):
    """Read CPSA output as nested lists for structural comparisons.

    Keep quoted strings as tokens, discard semicolon comments, and ignore
    whitespace. This is a small output reader, not the CPSA input validator.
    """
    tokens = re.findall(r';[^\n]*|"(?:\\.|[^"\\])*"|[()]|[^\s();"]+', text)
    roots, stack = [], []
    for token in tokens:
        if token.startswith(';'):
            continue
        if token == '(':
            form = []
            (stack[-1] if stack else roots).append(form)
            stack.append(form)
        elif token == ')':
            if not stack:
                raise ValueError('Unexpected closing parenthesis')
            stack.pop()
        else:
            (stack[-1] if stack else roots).append(token)
    if stack:
        raise ValueError('Unclosed S-expression')
    # Reject malformed strings that the token matcher would otherwise skip.
    stripped = re.sub(r';[^\n]*|"(?:\\.|[^"\\])*"', '', text)
    if '"' in stripped:
        raise ValueError('Unclosed string')
    return roots


def emit(form):
    return '(' + ' '.join(map(emit, form)) + ')' if isinstance(form, list) else form


def key(form, name):
    return next((x for x in form if isinstance(x, list) and x and x[0] == name), None)


def chunks(forms):
    """Group repeated protocol declarations with their per-query search output."""
    result = []
    for form in forms:
        if isinstance(form, list) and form and form[0] == 'defprotocol':
            result.append([form])
        elif result:
            result[-1].append(form)
    return result


def skeletons(chunk):
    return [x for x in chunk if isinstance(x, list) and x and x[0] == 'defskeleton']


def stable(forms):
    # Only generated top-level version/source provenance is volatile. Historical
    # input comments, goals, rules, labels and full search history remain checked.
    return [x for x in forms if not (
        isinstance(x, list) and len(x) == 2 and x[0] == 'comment'
        and isinstance(x[1], str)
        and (re.fullmatch(r'"CPSA \d+\.\d+\.\d+"', x[1])
             or x[1].startswith('"All input read from ')))]


def query_summary(forms):
    """Require completed searches and count shapes, goal stops and other fringe.

    A successful goals-sat stop is distinct from an unexplored search branch.
    The caller checks other fringe against the manifest: priority_test retains
    deliberate fringe, whereas ordinary examples must have none.
    """
    result = []
    for chunk in chunks(forms):
        ks = skeletons(chunk)
        if not ks:
            raise ValueError('Protocol chunk has no POV skeleton')
        shapes = [k for k in ks if key(k, 'shape') is not None]
        if any(key(k, 'shape') != ['shape'] for k in shapes):
            raise ValueError('Output contains unfinalized shape candidates')
        if any(key(k, 'aborted') is not None for k in ks):
            raise ValueError('Incomplete analysis: aborted skeleton')
        if ['comment', '"Nothing left to do"'] not in chunk:
            raise ValueError('Missing successful completion marker')
        result.append({'protocol': chunk[0][1], 'shapes': len(shapes),
                       'satisfies_all': sum(key(k, 'satisfies-all') is not None for k in ks),
                       'fringe': sum(key(k, 'fringe') is not None and key(k, 'satisfies-all') is None
                                     for k in ks)})
    return result


class Validator:
    """Run tools in isolation and collect reviewed reference updates for later."""
    def __init__(self, args):
        self.args = args
        self.examples = args.examples_dir.resolve()
        self.expected = args.expectations_dir.resolve()
        self.out = args.results_dir.resolve()
        for folder in [self.examples, self.expected]:
            if self.out == folder or folder in self.out.parents:
                raise ValueError('Results must be outside sources and expectations')
        if self.out.exists() and any(self.out.iterdir()):
            raise ValueError('Use a new, empty results directory')
        self.out.mkdir(parents=True, exist_ok=True)
        self.work = self.out / 'inputs'
        shutil.copytree(self.examples, self.work, ignore=shutil.ignore_patterns(
            '*.tst', '*.txt', '*.xhtml', '*.svg', '*_sas.text', '__pycache__'))
        # Installed examples deliberately omit the maintainer's manifest.
        self.manifest = json.loads((HERE / 'cases.json').read_text())
        self.commands, self.cases, self.pending = [], {}, []
        self.original = {p.relative_to(self.expected): p.read_bytes()
                         for p in self.expected.glob('*') if p.is_file()}
        self.tools = {name: (args.bin_dir.resolve() / name) for name in
                      ['cpsa4', 'cpsa4sas', 'cpsa4cmp', 'cpsa4graph', 'cpsa4prot', 'cpsa4pp']}
        for name, path in self.tools.items():
            if not path.is_file():
                raise ValueError('Missing tool: ' + str(path))
            version = self.run(name + '-version', [str(path), '--version'], version=True).strip()
            if version != 'CPSA ' + self.manifest['version']:
                raise ValueError(f'{name}: expected CPSA {self.manifest["version"]}, got {version!r}')

    def run(self, label, command, version=False):
        """Log one bounded command; unexpected diagnostics count as failure.

        Version commands may print to stderr. Analysis commands must exit zero
        with empty stderr; an expected result never excuses a timeout/crash.
        """
        start = time.monotonic()
        try:
            r = subprocess.run(command, cwd=self.work, text=True, capture_output=True,
                               timeout=self.args.timeout)
        except subprocess.TimeoutExpired as error:
            (self.out / (label + '.timeout')).write_text(str(error) + '\n')
            self.commands.append({'stage': label, 'command': command, 'timeout': True,
                                  'seconds': time.monotonic() - start})
            raise ValueError('Wall timeout: ' + label) from error
        (self.out / (label + '.stdout')).write_text(r.stdout)
        (self.out / (label + '.stderr')).write_text(r.stderr)
        self.commands.append({'stage': label, 'command': command, 'exit': r.returncode,
                              'seconds': time.monotonic() - start})
        if r.returncode != 0:
            raise ValueError(f'{label}: exit {r.returncode}; see saved stdout/stderr')
        if r.stderr and not version:
            raise ValueError(f'{label}: unexpected stderr; see saved diagnostic')
        return r.stdout + r.stderr if version else r.stdout

    def solve(self, name, source, output):
        self.run(name, [str(self.tools['cpsa4']), '+RTS', '-M' + self.args.memory,
                        '-N2', '-RTS', '-o', str(output), source])
        forms = parse(output.read_text())
        if ['comment', '"CPSA ' + self.manifest['version'] + '"'] not in forms:
            raise ValueError('Missing candidate version in ' + name)
        if any(isinstance(x, list) and x and x[0] == 'comment'
               and any('aborting run' in str(v) for v in x[1:]) for x in forms):
            raise ValueError('Search abort in ' + name)
        return forms, query_summary(forms)

    def reference(self, relative, actual):
        """Compare all parsed forms, then require exact bytes in check mode.

        Full histories, labels, rules and goal annotations remain significant;
        shape isomorphism alone would miss changes relevant to manual listings.
        Refresh tolerates only stable()'s generated provenance differences,
        formatting/comments ignored by parse(), or a missing baseline.
        Queue writes until every requested analysis has passed.
        """
        target = self.expected / relative
        if not target.exists():
            if not self.args.refresh:
                raise ValueError('Missing baseline: ' + str(target))
            status = 'new'
        else:
            before, after = target.read_text(), actual.read_text()
            if stable(parse(before)) != stable(parse(after)):
                diff = ''.join(difflib.unified_diff(before.splitlines(True), after.splitlines(True),
                                                  fromfile=str(target), tofile=str(actual)))
                (self.out / (relative.replace('/', '-') + '.diff')).write_text(diff)
                raise ValueError('Structural output change needs review: ' + relative)
            if before != after and not self.args.refresh:
                raise ValueError('Baseline differs in generated version/provenance: ' + relative)
            status = 'version/provenance update' if before != after else 'identical'
        if self.args.refresh:
            self.pending.append((actual, target))
        return status

    def graph(self, name, source):
        # This checks graph generation and XML syntax, not visual correctness.
        target = self.out / (name + '.xhtml')
        self.run(name + '-graph', [str(self.tools['cpsa4graph']), '-o', str(target), str(source)])
        ET.parse(target)

    def check_case(self, case):
        """Check a primary analysis and, where specified, its SAS round trip."""
        name = case['name']
        output = self.out / (name + '.tst')
        forms, summary = self.solve(name + '-solve', name + '.scm', output)
        if len(summary) != case['queries']:
            raise ValueError('Query count changed: ' + name)
        if [q['fringe'] for q in summary] != case['fringe']:
            raise ValueError('Unexpected search fringe: ' + name)
        if case['shapes'] is not None and [q['shapes'] for q in summary] != case['shapes']:
            raise ValueError('Shape counts changed: ' + name)
        if case['shapes'] is None and not self.args.refresh:
            raise ValueError('Record reviewed shape counts in cases.json first: ' + name)
        record = {'queries': summary, 'baseline': self.reference(name + '.tst', output)}
        self.graph(name, output)
        baseline = self.expected / (name + '.tst')
        if baseline.exists():
            self.run(name + '-baseline-shapes', [str(self.tools['cpsa4cmp']), str(baseline), str(output)])
        if case.get('sas_queries') is not None:
            sas_name = name + '_sas'
            sas_source = self.work / (sas_name + '.scm')
            self.run(name + '-sas', [str(self.tools['cpsa4sas']), '-o', str(sas_source), str(output)])
            emitted = [f for f in parse(sas_source.read_text()) if f and f[0] == 'defgoal']
            mapping = case['sas_queries']
            # Entries are one-based primary query numbers, in emitted SAS order.
            # Already-terminal POVs can emit no sentence; [] tests that omission,
            # while an absent sas_queries field means SAS is not checked here.
            if len(emitted) != len(mapping):
                raise ValueError('SAS goal count/mapping changed: ' + name)
            record['sas_primary_queries'] = mapping
            if mapping:
                sas_output = self.out / (sas_name + '.tst')
                readback, rows = self.solve(sas_name + '-solve', sas_name + '.scm', sas_output)
                if len(rows) != len(mapping):
                    raise ValueError('SAS readback query count changed: ' + name)
                for chunk in chunks(readback):
                    for k in skeletons(chunk):
                        if key(k, 'shape') is not None and key(k, 'satisfies') != ['satisfies', 'yes']:
                            raise ValueError('SAS sentence not satisfied: ' + name)
                selected = self.out / (name + '-sas-primary.tst')
                # Compare only the primary queries actually represented in SAS.
                selected.write_text('\n'.join(emit(f) for i in mapping for f in chunks(forms)[i - 1]) + '\n')
                self.run(name + '-roundtrip', [str(self.tools['cpsa4cmp']), str(selected), str(sas_output)])
                record['sas_input_baseline'] = self.reference(sas_name + '.scm', sas_source)
                record['sas_output_baseline'] = self.reference(sas_name + '.tst', sas_output)
                record['sas_readback'] = rows
                self.graph(sas_name, sas_output)
            elif emitted:
                raise ValueError('Terminal POV unexpectedly emitted a SAS goal: ' + name)
        self.cases[name] = record

    def extra_checks(self):
        """Exercise small supporting examples that are not standalone cases.

        The state fragment must match complete generated formulas, not merely
        parse or use the same rule names. These checks run only in a full run,
        since they depend on the open-closed case's fresh output.
        """
        output = self.out / 'include-example.tst'
        _, summary = self.solve('include-example', 'models/main.scm', output)
        if len(summary) != 1 or summary[0]['shapes'] != 1:
            raise ValueError('File include example changed')
        before = (self.work / 'blanchet.scm').read_bytes()
        converted = self.out / 'blanchet_converted.scm'
        self.run('conversion', [str(self.tools['cpsa4prot']), '-o', str(converted), 'blanchet.prot'])
        if not any(f and f[0] == 'defprotocol' for f in parse(converted.read_text())):
            raise ValueError('Conversion produced no protocol')
        if (self.work / 'blanchet.scm').read_bytes() != before:
            raise ValueError('Conversion overwrote tutorial input')
        self.run('state-rule-syntax', [str(self.tools['cpsa4pp']), '-o', str(self.out / 'state-rules.scm'),
                                      'reference/state-rules.scm'])
        expected_rules = parse((self.work / 'reference/state-rules.scm').read_text())
        primary = parse((self.out / 'open-closed.tst').read_text())
        protocol = chunks(primary)[0][0]
        generated = {r[1]: r for r in protocol if isinstance(r, list) and r and r[0] == 'defgenrule'}
        for rule in expected_rules:
            if generated.get(rule[1]) != rule:
                raise ValueError('Generated state-rule fragment changed: ' + rule[1])

    def report(self, error=None):
        result = {'version': self.manifest['version'], 'mode': 'refresh' if self.args.refresh else 'check',
                  'status': 'FAIL' if error else 'PASS', 'cases': self.cases,
                  'commands': self.commands, 'error': str(error) if error else None,
                  'written_expectations': [] if error else [str(t) for _, t in self.pending]}
        (self.out / 'validation.json').write_text(json.dumps(result, indent=2) + '\n')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--bin-dir', type=Path, required=True)
    p.add_argument('--examples-dir', type=Path, default=HERE)
    p.add_argument('--expectations-dir', type=Path, default=HERE)
    p.add_argument('--results-dir', type=Path, required=True)
    p.add_argument('--timeout', type=float, default=120)
    p.add_argument('--memory', default='1g')
    p.add_argument('--case', action='append', default=[])
    p.add_argument('--refresh', action='store_true')
    args = p.parse_args()
    if not math.isfinite(args.timeout) or args.timeout <= 0 or not re.fullmatch(r'[1-9][0-9]*[kKmMgG]?', args.memory):
        p.error('Use a positive timeout and valid RTS heap size')
    v = None
    try:
        v = Validator(args)
        cases = v.manifest['cases']
        names = {c['name'] for c in cases}
        # New primary inputs must receive an explicit review/manifest entry.
        actual = {f.stem for f in v.examples.glob('*.scm')
                  if not f.stem.endswith(('_sas', '_converted'))}
        if len(names) != len(cases):
            raise ValueError('Duplicate names in the case manifest')
        if names != actual:
            raise ValueError('Manifest does not cover the primary input collection')
        if set(args.case) - names:
            raise ValueError('Unknown selected case')
        for case in cases:
            if not args.case or case['name'] in args.case:
                v.check_case(case)
                print('PASS ' + case['name'], flush=True)
        if not args.case:
            v.extra_checks()
        # All validation passes before refresh writes any reference. Reject
        # concurrent expectation edits; preserve old files for review/rollback.
        for _, expected in v.pending:
            current = expected.read_bytes() if expected.exists() else None
            if current != v.original.get(expected.relative_to(v.expected)):
                raise ValueError('Expectation changed during validation: ' + str(expected))
        for actual, expected in v.pending:
            if expected.exists():
                backup = v.out / 'previous' / expected.relative_to(v.expected)
                backup.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(expected, backup)
            expected.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(actual, expected)
        v.report()
        return 0
    except (ValueError, OSError, ET.ParseError) as error:
        if v:
            v.report(error)
        print(str(error), file=sys.stderr)
        return 1


if __name__ == '__main__':
    sys.exit(main())
