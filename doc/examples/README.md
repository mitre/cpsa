# Manual examples

This is the maintained example collection for the CPSA 4 manual. In a source
checkout it is `doc/examples/`; in an installed package it is `examples/` under
the documentation directory printed by `cpsa4 --help`.

Copy the whole directory to a writable working directory, then run the tools
there. This preserves relative includes, including the files under `models/`.
For example:

```sh
cpsa4 -o ns.txt ns.scm
cpsa4graph -o ns.xhtml ns.txt
```

With GNU make, `make ns.xhtml ns_shapes.xhtml` runs that example and extracts
its shapes. `make` processes the primary `.scm` inputs. It excludes saved SAS
inputs, the state-rule fragment, and converted inputs. Large examples may require additional time or memory.
The Haskell helper is available as `Make4.hs`. The file-inclusion example can
be run from this directory with `cpsa4 -o models/main.txt models/main.scm`.
The names `prob.scm`, `foo.scm`, and `protocol.scm` in command illustrations
are placeholders for the reader's own input. The bare `common.scm` in the
include discussion illustrates a different lookup location; the supplied file
is `models/common.scm`.

`blanchet.prot` is the short conversion example printed in the tools chapter.
Use a distinct output name so the full tutorial input is preserved:

```sh
cpsa4prot -o blanchet_converted.scm blanchet.prot
```

The full `blanchet.scm` contains additional protocols and queries. The supplied
Makefile protects it from implicit replacement by the conversion example.

## Inputs and provenance

The examples previously maintained under `doc/src/cpsa4manual/examples/` have
moved here. Their current contents, including ongoing edits, were preserved.
`PROVENANCE.md` records additions and reconstructed examples. The collection now
also contains the manual's lemma, AIK, message-channel, Envelope, and conversion
examples, and the restored `station.scm`, `bltk_or.scm`, and
`priority_test.scm` entry points. The Unified Model examples are supplied directly
as `dhcr_um_implicit_auth.scm` and `dhcr_um_forward_secrecy.scm`.

`ns.scm` is the manual's two-key-assumption version. `ns-primer.scm` preserves
the different root-level documentation sample with a weaker responder premise.
`blanchet.scm` uses arbitrary asymmetric keys and role freshness declarations;
`blanchet-named.scm` preserves the named-key sample with skeleton assumptions.
The root-level documentation samples remain available for older documents.
Identical copies of `or.scm` and `rules.scm` were reconciled without changing
queries. Copies from `tst/` are maintained teaching examples; they need not
remain identical to regression inputs as their purposes evolve.

`reference/state-rules.scm` is a reference fragment containing generated state rules,
not a standalone analyzer input.

`door-disclosure.scm` illustrates both listener deletion and final shape
comparison in one analysis. Items 5 and 6 show removal of an added key listener;
item 4 is covered by shape 6 despite containing an additional ordinary door.
In a Git checkout, the repository-only `make-shape-figures.py` regenerates the
two figure pairs directly from current analyzer/graph output. The script is
excluded from release packages; see `doc/src/cpsa4manual/shape-figures.md`
in the source tree for commands and interpretation.

`dhcr_um_implicit_auth.scm` explains and checks agreement between regular
initiator/responder instances that compute the same key. Its `goals-sat` setting
can stop successful branches with `satisfies-all` before they become shapes.
`dhcr_um_forward_secrecy.scm` tests session-key secrecy after explicit static
exponent disclosures. Its three queries give zero, one, and one shapes: the
latter two are controls showing that both static exponents can be learned.
Both files include commands and interpretations and run directly, without a
wrapper. Validated bounded runs use `+RTS -M1g -N2 -RTS`.

`cpsa4.mk`, `Make4.hs`, and `cpsa4prolog.pl` are snapshots of the shared helpers
in `doc/`. Update these snapshots when changing the originals. In a source
checkout, `make check-support` checks that they agree.

## Maintainer checks (Git checkout only)

The repository's `check-examples.py` and `cases.json` help maintainers keep the
manual examples and saved results consistent. Both files are excluded from the
release source archive and installed package. They use Python 3's standard
library only; building CPSA and running examples normally do not require them.
From a Git checkout, run:

```sh
python3 doc/examples/check-examples.py --bin-dir /absolute/path/to/bin \
  --results-dir /tmp/cpsa-example-check
```

Choose a new results directory outside the examples and expectations. The
validator checks the 34 primary inputs listed in `cases.json`, complete saved
outputs and shape sets, and the sixteen saved SAS inputs and their fresh
readbacks. It also checks file inclusion, distinct-name protocol conversion,
and the generated state-rule reference fragment. It preserves the input heralds,
uses a 1 GiB solver heap and two capabilities, and allows 120 seconds per command.
Use `--timeout`, `--memory`, or repeatable `--case NAME` to select a targeted run.
A wall timeout, unexpected search fringe/abort, unsatisfied SAS sentence, or
changed reference fails the check. Successful `goals-sat` branch stops are
recorded separately from incomplete search fringe. The first `priority_test`
query intentionally retains one priority-zero fringe skeleton; its manifest
entry requires that outcome, rather than treating it as a completed shape.

SAS queries are aligned explicitly with their primary queries: Plain DH emits
no sentence; the first `bltk_test` query and seventh role-level channel-Yahalom
query are already terminal and also emit no sentence. These omissions do not
count as successful readback tests. All remaining emitted goals must have the
reviewed shape sets and satisfy their sentences.

Installed examples omit the development `.tst` expectations. To validate them,
run the checker from the matching Git checkout, use `--examples-dir` to select
a copy of installed examples, and point `--expectations-dir` at `doc/examples/`
from the matching source distribution. The manifest stays beside the checker.
In a Git checkout, `make check-examples` provides the same check with
`EXAMPLE_BIN_DIR`, `EXAMPLE_RESULTS_DIR` and `EXAMPLE_EXPECTATIONS_DIR`; that
target is unavailable when the maintenance files are absent.

Check mode never changes sources or expectations. Maintainers can use
`--refresh` to update generated version/provenance and add new baselines after
review. Existing structural output changes are rejected for separate review.
Refresh writes references only after every selected check passes, preserves
previous files beside the report, and rejects concurrent edits to expectations.
Complete outputs, command logs and the case summary are kept in the results
directory. New shape counts must be reviewed and recorded in `cases.json` before
check mode can certify a newly added case.

## Saved results and pending review

Graph and analysis outputs (`.xhtml`, `.txt`, `.svg`, and `_sas.text`) are
created locally. The source distribution additionally contains `.tst` saved
expectations for development review; these are not installed as reader outputs.
The saved `_sas.scm` files are retained and installed as example inputs, but
are being reviewed against current analyses. To generate a fresh sentence:

```sh
make ns_sas.text
```

Relocation does not certify the historical saved results. Release-checklist
items E1–E5 and the example/figure consistency review still govern regeneration
and checking. In particular:

- `plaindh.scm`, its saved analysis, and its SAS input require the E1
  modernization and teaching-example review before release.
- DHCR/Unified Model and PKINIT conclusions and SAS results require semantic
  review. The restored STS and bidirectional-key examples also need comparison
  with the corresponding manual explanations.
- Minipay and DHCR SAS analyses need deliberate resource budgets.

The historical diagnostics formerly under `review/` were archived outside the
release collection during E6. They are not release inputs or saved expectations;
`PROVENANCE.md` records their disposition.
