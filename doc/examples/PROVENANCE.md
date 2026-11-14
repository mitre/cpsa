# Provenance of the manual collection

The 73 tracked files formerly under `doc/src/cpsa4manual/examples/` were
relocated on 2026-11-14, preserving existing contents and ongoing source edits.
The three orphan diagnostic outputs are retained under `review/`; all ordinary
saved inputs and expectations remain next to their primary inputs.

Additional sources and adaptations are listed below. Paths in the source
column refer to the repository. A copied test is a maintained manual example,
not an automatically synchronized regression fixture.

| File | Source | Treatment |
| --- | --- | --- |
| `blanchet-named.scm` | `doc/blanchet.scm` | copied |
| `ffgg.scm` | `doc/ffgg.scm` | copied |
| `goals.scm` | `doc/goals.scm` | copied |
| `ns-primer.scm` | `doc/ns.scm` | copied |
| `woolam.scm` | `doc/woolam.scm` | copied |
| `yahalom.scm` | `doc/yahalom.scm` | copied |
| `aik.scm` | `tst/aik.scm` | copied |
| `lemmas.scm` | `tst/lemmas.scm` | copied |
| `chan-mesg.scm` | `tst/chan-mesg.scm` | copied |
| `disclosure.scm` | `tst/disclosure.scm` | copied |
| `reference/state-rules.scm` | `doc/src/cpsa4manual/state-rules.scm` | moved fragment |
| `cpsa4.mk` | `doc/cpsa4.mk` | shared helper snapshot |
| `Make4.hs` | `doc/Make4.hs` | shared helper snapshot |
| `cpsa4prolog.pl` | `doc/cpsa4prolog.pl` | shared helper snapshot |
| `station.scm` | `tst/sts.scm + tst/sts_non_role.scm` | reconstructed |
| `iadh-um.scm` | `dhcr_um_expt_assume.scm` | include wrapper |
| `bltk_or.scm` | `or.scm` | reconstructed: ltk -> bltk |
| `priority_test.scm` | `tst/regressions/priority-fringe.scm` | copied |
| `envelope.scm` | `tst/envelope.scm` | adapted macros; same expansion |
| `blanchet.prot` | `tools.tex printed defprot input` | reconstructed |

The existing manual `or.scm` and `rules.scm` were byte-identical to the root-level
samples; the relocated manual copies supply those names here. The root copies
remain for compatibility with older documentation. The distinct root NS and
Blanchet variants are preserved here as `ns-primer.scm` and `blanchet-named.scm`.

`station.scm` concatenates both test models under one herald. The first keeps
role-level exponent freshness; the second retains the original per-query
assumptions. No protocol events or security assumptions were changed.

`iadh-um.scm` includes the maintained `dhcr_um_expt_assume.scm` rather than
maintaining another protocol copy. Its herald repeats the current search budgets
because herald options are read before includes are expanded.

`bltk_or.scm` consistently replaces `ltk` by `bltk` in `or.scm` and names the
protocol `bltk-or`. `priority_test.scm` preserves the priority-zero regression
and its ordinary-priority control.

`envelope.scm` uses `extend` as a hash macro and passes the initial PCR value
`"0"` explicitly to the five-argument `refuse` macro printed in the manual.
Its macro-expanded input is identical to `tst/envelope.scm`.

The shared helper snapshots have authoritative originals in `doc/`. They are
installed directly from this directory with the manual collection; the older
root-level copies remain available to `cpsa4init` and older documentation.

`models/main.scm` and `models/common.scm` make the file-inclusion example from
`input.tex` runnable. Invoke the main file from this directory, as in the manual.
