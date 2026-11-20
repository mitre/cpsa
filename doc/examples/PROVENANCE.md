# Provenance of the manual collection

The 73 tracked files formerly under `doc/src/cpsa4manual/examples/` were
relocated on 2026-11-14, preserving existing contents and ongoing source edits.
All ordinary saved inputs and expectations remain next to their primary inputs.
Three historical diagnostics were initially retained under `review/`. On
2026-11-18, E6 classified and moved them unchanged to the local development
archive `bugs/manual-example-history/`, excluded from release source and
installed examples:

- `new_dhcr_um_expt_assume.tst`: CPSA 4.3.1 DHCR analysis with legacy generated
  state rules, superseded as a release reference by the reviewed current model.
- `kerberos-variant-guar.tst`: CPSA 4.3.1 guarantee example with no matching source
  input or active manual citation; preserved for possible future reconstruction.
- `cpsa4diff_out.tst`: a historical shell comparison transcript, not analyzer
  output.

The archive records original paths, Git provenance, file sizes and SHA-256
hashes; these files also remain recoverable from Git history. No maintained
model or expected result was removed.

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
| `door-disclosure.scm` | first model/query in `tst/attest.scm` | simplified: omit appraisal exchange; assume its key-secrecy conclusion directly |
| `dhcr_um_implicit_auth.scm` | `tst/diffie-hellman-examples/dhcr_um_implicit_auth.scm` | copied executable forms; revised teaching comments |
| `dhcr_um_forward_secrecy.scm` | query 3 of `tst/diffie-hellman-examples/dhcr_um_forward_expr.scm` | same protocol/secrecy query; add two disclosure controls |
| `reference/state-rules.scm` | `doc/src/cpsa4manual/state-rules.scm` | moved fragment |
| `cpsa4.mk` | `doc/cpsa4.mk` | shared helper snapshot |
| `Make4.hs` | `doc/Make4.hs` | shared helper snapshot |
| `cpsa4prolog.pl` | `doc/cpsa4prolog.pl` | shared helper snapshot |
| `station.scm` | `tst/sts.scm + tst/sts_non_role.scm` | reconstructed |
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
assumptions. No protocol events or security assumptions were changed. Review
comments now label all thirteen queries and distinguish the secrecy consequences
of role-level versus query-level freshness and of signing-key disclosure.

`bltk_or.scm` consistently replaces `ltk` by `bltk` in `or.scm` and names the
protocol `bltk-or`. Structural comparison confirms those are its only executable
changes from `or.scm`. Source comments explain the additional client/server
identity-overlap shapes and the distinct-identity comparison.
`priority_test.scm` preserves the priority-zero regression
and its ordinary-priority control.

`envelope.scm` uses `extend` as a hash macro and passes the initial PCR value
`"0"` explicitly to the five-argument `refuse` macro printed in the manual.
Its macro-expanded input is identical to `tst/envelope.scm`.

The shared helper snapshots have authoritative originals in `doc/`. They are
installed directly from this directory with the manual collection; the older
root-level copies remain available to `cpsa4init` and older documentation.

`door-disclosure.scm` retains the key exchange, challenge-response, and
key-disclosing `squealer` from the first attestation model. It omits the
person's initial appraisal request/reply, the appraiser role, and its rule;
the person's POV directly assumes both `(non-orig (invk d) (invk p))`.
The person still uniquely originates `k`, and the ordinary door uniquely
originates `t`. Only this one person POV is included. It illustrates listener
deletion (items 5 to 6) and final shape comparison (item 4 covered by item 6)
in one analysis. It is a teaching adaptation, not an equivalent replacement
for the full attestation/trust models in the test suite.

`models/main.scm` and `models/common.scm` make the file-inclusion example from
`input.tex` runnable. Invoke the main file from this directory, as in the manual.

`dhcr_um_implicit_auth.scm` preserves all executable forms of the test model,
including the goal, state-generation behavior, search bounds, and `goals-sat`.
Its comments explain the equal-key premise, the four agreement conclusions,
the undisclosed/static-key assumptions, and early goal-stopping output. The
`harder` variant that omits the generator's first load was not used.

`dhcr_um_forward_secrecy.scm` retains the forward-expression model's complete
protocol and third active query. The unused `rel-fn` macro, preliminary queries,
and inactive experiments are omitted. The herald retains its search bounds.
Two additional queries replace the session-key listener with `l` and `l-b`,
respectively, without other changes. They verify disclosure reachability.
No signing-key non-origination assumptions or static-key agreement constraints
were added to the source model. The file describes secrecy for its stated POV,
not a general forward-secrecy theorem for every Unified Model execution.

The manual's Unified Model paragraph now cites these two examples directly.
The interim reconstructed `iadh-um.scm` wrapper, which included the different
`dhcr_um_expt_assume.scm` scenario collection, was retired after that correction.
It was not a recovered historical model. The ten-query collection remains
available independently and supports the goals chapter's syntax examples.
