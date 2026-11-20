# Behavior regressions

This suite promotes selected bug reproducers and controls into maintained release
checks. Files are named for the behavior they exercise and live directly in this
directory. Successful cases for the same behavior share an input, with sections
for the original examples and controls. Each input is self-contained and starts
with the CPSA 4.4.9 regression context and the required behavior. Historical
failure descriptions explicitly name CPSA 4.4.9. Expected outputs record the
corrected behavior.

The [cpsatst runner](../../cpsatst) runs both the legacy suite and these
behavior regressions. It requires Bash 3.2 or newer, ordinary Unix tools, and
CPSA; neither Python nor GNU `timeout` is needed. The separate Bash and Python
runners have been removed.

## Running

From the repository root, with the project's Haskell dependencies available:

```sh
./cpsatst                             # Both suites
./cpsatst --legacy-only               # Legacy analyses and related tools
./cpsatst --regressions-only           # Complete-output behavior checks
./cpsatst --group cyclic-substitution  # Just this regression group
./cpsatst --group state-locations --group transition-boundaries --no-build
./cpsatst --regressions-only --list
./cpsatst --regressions-only --cpsa /path/to/cpsa4
./cpsatst tst-harder --timeout 120     # A different legacy directory
```

With no arguments, the runner executes both suites. A directory argument selects
legacy tests only, and `--group` selects regressions only, unless an explicit
suite option (`--all`, `--legacy-only`, or `--regressions-only`) is supplied.
A directory with `--regressions-only` or groups with `--legacy-only` is an error.
`--all DIRECTORY` runs that legacy directory together with the behavior suite.
Relative directory arguments are resolved from the caller's working directory.
The runner itself works from the repository root, keeping regression source paths
and diagnostics independent of the checkout location.

The runner first builds the required executables with `cabal build --offline`.
Regressions alone require `cpsa4`; legacy tests also require `cpsa4cmp`,
`cpsa4graph`, `cpsa4shapes`, `cpsa4sas`, and `cpsa4prot`. Use `--no-build` only
when those executables are current. `--cpsa PATH` selects a solver directly and
skips building; any other tools needed for a legacy run must already be built.

Each command has a 90-second timeout; `--timeout 180` allows slower machines or
longer examples more time. The shell watchdog sends TERM at the deadline and
KILL after a further two seconds if needed. A timeout is always a failure, even
if the process exits successfully after TERM. A CPSA search limit cannot
interrupt a hang inside one unification. Interrupting the script also cleans up
its active command and timer.

Actual regression `.txt` outputs, stdout, stderr, and unified diffs go to
`dist/cpsatst/regressions/`. Legacy outputs and per-tool diagnostic logs go to
`dist/cpsatst/legacy/`. Legacy output names omit the input suffix: `ns.txt`,
`ns.xhtml`, `ns_shapes.txt`, `ns_shapes.xhtml`, and `ns_sas.text`, matching the
Makefile convention. If sources share a basename, the runner selects `.scm`
before `.prot` before `.lsp` and explicitly names every duplicate source not
run, together with the selected source. Matching `.lisp` sources are reported
as excluded; `.lisp` files never run. The same selection and skip reporting
apply to `--list`. Source directories are not used for generated results.
Set `--results-dir PATH` to choose another results root outside the selected
input directories.

Legacy `.scm` and `.prot` inputs must succeed. `.prot` inputs are converted before
analysis. Historical `.lsp` inputs must exit 1 if their saved `.tst` contains a
step-limit or strand-bound abort, and must succeed otherwise. An expected abort
must also appear in the actual output; an arbitrary failure is not accepted.
The runner compares legacy shape sets with `cpsa4cmp` and generates full graphs,
extracted shapes, shape graphs, and shape-analysis sentences. Failures in any of
these steps count as test failures. `.lisp` inputs are excluded.

The runner discovers all active regression `.scm` and `.bad` inputs automatically;
`--group` selects a filename prefix. A selector matching no inputs is an error.
`priority-fringe.scm` is also run with `--noisochk`.
`absence-enforcement.scm` is also run with `--reverse-nodes`, against
`absence-enforcement-reverse.tst`. Deferred inputs are excluded.
`goals-stop.scm` is run in all four combinations of `--noisochk` and
`--goals-sat`, checking early goal satisfaction and retained counterexamples.

The runner continues after test failures and exits 1 if any case failed. Setup
and command-line errors exit 2. It never updates expected results and rejects
results directories inside the fixtures or selected legacy input directory.

## What a case contains

For example, the atomic-predicate checks consist of:

```text
atomic-predicates.scm
atomic-predicates.tst
atomic-predicates-non.bad
atomic-predicates-non.stderr
atomic-predicates-pnon.bad
atomic-predicates-pnon.stderr
atomic-predicates-uniq.bad
atomic-predicates-uniq.stderr
atomic-predicates-uniq-at.bad
atomic-predicates-uniq-at.stderr
atomic-predicates-ugen.bad
atomic-predicates-ugen.stderr
```

An accepted input has a matching `.tst` containing the complete expected CPSA
output, compared byte for byte. That includes the herald, version, protocols,
search history, terminal skeletons, goal verdicts, and completion comments.
Exit status must be 0, and stdout and stderr must be empty when output is directed
to the actual `.txt` file.

Label changes, variable renaming, search-order changes, version updates, and
other harmless formatting differences will fail a comparison and need review.
The runner does not normalize or discard output. It passes relative input paths
so the source-path comment does not depend on the checkout location.

An input ending in `.bad` must be rejected during loading. It is run independently
so the first invalid formula cannot hide another rejection case. Its matching
`.stderr` file records the expected diagnostic, including the relative input path
and source position. The runner invokes CPSA from the repository root using
relative input paths to make that output independent of the checkout location.
Exit status must be 1, stdout must be empty, and the solver must not produce
normal output in its `.txt` file. After editing a `.bad` file, review and update
its diagnostic if line numbers move.

Multiple protocols can share one `.scm` input. Every protocol declares the
single algebra name `basic`, including protocols using Diffie-Hellman operators.
The fact-sort and existential-component checks retain their separate `-dh.scm`
and `-dh.tst` files to identify the DH cases. The protocol names within a combined
file are unique; for example, the two cyclic channel cases use distinct names.
The `single-algebra` cases cover mixed ordinary/DH inputs and rejection of
retired herald selection and unsupported protocol algebra names.

Full-output comparison retains coverage of shape counts, goal verdicts, completion
markers, fringe annotations, channel assumptions, and displayed facts. It reports
the output difference rather than interpreting the semantic cause. The priority
input is also run with `--noisochk`, against `priority-fringe-no-iso.tst`.

For diagnosis, inspect the saved diff or compare shape sets separately:

```sh
diff -u tst/regressions/channel-isomorphism.tst dist/cpsatst/regressions/channel-isomorphism.txt
cabal run cpsa4cmp -- tst/regressions/channel-isomorphism.tst dist/cpsatst/regressions/channel-isomorphism.txt
```

## Coverage and scope

| Behavior group | Coverage |
|---|---|
| `absence-enforcement` | Interacting DH absences retain both queries' shapes in default and reversed node order |
| `absence-subject` | Role and skeleton absence subjects require rndx variables, with an explicit diagnostic |
| `responder-completeness` | Original search and explicit responder witness |
| `wonthull` | Search must discover both shapes; explicit witness retained |
| `deorigination` | Direct-value augmentation and contraction; seven contraction controls |
| `channel-isomorphism` | Auth/conf alternatives, unary closure, and the goal counterexample |
| `priority-fringe` | Priority-zero fringe in both modes; default-priority control |
| `goals-stop` | Early goal stopping and counterexample retention with and without isomorphism checks |
| `trans-facts` | User `trans` fact collision, ordinary-fact control, and output retention |
| `state-locations` | Collapsed loads/stores at input and during search; duplicate role template |
| `transition-boundaries` | Channel/state alias and segment boundaries; positive state transitions |
| `index-equality` | Invalid basic/DH equality; well-sorted index and message controls |
| `fact-sorts` | Cross-sort fact matching including DH; three same-sort controls |
| `ugen-at` | Impossible `ugen-at` conclusion must terminate without shapes |
| `cyclic-substitution` | Original and compound cycles; acyclic positive control |
| `component-sorts` | Ground index component rejected; valid message component accepted |
| `existential-component` | Existential message and DH component goals |
| `bound-component` | Component satisfaction after instantiating the bound container |
| `structured-channels` | Structured auth/conf rules and explicit-assumption controls |
| `unary-equality` | Impossible unary equalities; satisfiable structured equality control |
| `rule-component` | Unary/general component conclusions rejected; antecedent/equality controls |
| `index-bounds` | Wrapped zero length and negative node index rejected; valid controls |
| `atomic-predicates` | Independently rejected compound `non`, `pnon`, `uniq`, `uniq-at`, `ugen`; atomic control |
| `deferred/goal-scope-*.scm` | Goal scope over CPSA-added strands; point-of-view control |
| `deferred/existential-equality-*.scm` | Two existential equality operands, basic/DH; one-side control |

The deorigination group follows the current scope decision: it tests the retained
repairs for direct values, excluding the reverted extensions for message
variables. The seven contraction controls are motivated by shape existence, not
a theoretical exact count; the golden output additionally preserves the reviewed
search results. LTK and exponent variable separation concern obsolete
generalization paths and have no executable placeholders in this suite. The
component-sorts group uses a ground-index input to exercise the sort guard directly.

Directory names, protocol names, test names, and command-line selectors identify
the behavior under test.

## Deferred cases

The goal-scope and existential-equality inputs live directly under `deferred/`,
the only remaining fixture subdirectory. The Bash runner excludes them. They
describe intended correct behavior and have no accepted baseline recording an
incorrect verdict or crash. Their comments explain what remains to be fixed.
To investigate a deferred input, run `cpsa4` on it directly and inspect the
result against its comments. These inputs intentionally have no accepted failing
baseline. When promoting a deferred case, review its corrected complete output,
add a `.tst` expectation, and move the input into the active directory.

## Reviewing changes

When adding a case, explain the version-specific failure and required behavior.
Put successful examples and controls in the behavior's `.scm` file when they use
the same algebra. Use a descriptive filename such as `behavior-case.bad` for each
independently rejected input. Add the matching `.tst` or `.stderr`; the Bash
runner discovers the input automatically. A case needing extra solver options,
like the priority test's second run, requires an explicit invocation in the runner.

For an accepted input, review the complete actual output in
`dist/cpsatst/regressions/` before copying it into the matching `.tst`. Check the
intended verdicts, shapes, and completion behavior. Do not copy a failing verdict
or a missing shape into an expectation merely to make the test pass. Keep the
entire output; this runner's expectations are not shape-only excerpts.

For a rejected input, review the `.stderr` transcript and ensure that it reports
the intended loader error. Do not accept a crash or an unrelated earlier error
merely because the exit status is nonzero. Keep the input and its expected
behavior understandable within this directory. For behavior regressions, graph generation remains an optional interactive
task through the existing tools; legacy runs generate graphs automatically.

## Initial verification

The Bash suite passes all 38 executions across the 22 successful inputs and
15 rejected inputs, including a second priority run. Before expanding the golden
files to complete outputs, all shape sets were checked against the previous
compact expectations with `cpsa4cmp`. The Python structural checks also passed
before that runner was removed.

The script was exercised under Bash 3.2. Failure-injection checks covered changed
output, unexpected stdout, a wrong rejection status, a crash added to a diagnostic,
termination by a signal, continuing after a failure, timeouts despite ignored
TERM, interruption cleanup, invalid options, and protection of expected files.

After integration into `cpsatst`, all 38 behavior checks passed under Bash 3.2.
Five legacy smoke cases covered a successful `.scm`, a case with no shapes,
`.prot` conversion, an expected `.lsp` search-limit abort, and a successful
`.lsp`. Failure injection confirmed that failures in the solver, converter,
comparator, graph generator, shape extractor, and SAS generator produce exit 1
while later cases still run. Additional checks covered timeouts, suite selection,
invalid options, unexpected success for an expected abort, and input-directory
protection. The complete legacy suite still requires release validation.

The combined runner and fixtures are listed in `cpsa.cabal` for source distribution.
The stale entries for the renamed `bug_example` and `reflect` inputs and the
Rocq project files have been repaired. Static inventory checks include all
active and deferred regression files and exclude editor backups. Validation of
the actual Cabal source archive and builds from its extracted contents remains
part of the release checks.
