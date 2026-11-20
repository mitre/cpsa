# Build and verify the maintained figures

The seven Python generation/checking scripts are repository-only maintenance
tools. They are excluded from release source archives and installed data;
the generated assets remain packaged. Rebuilding the release manual uses
those assets and does not require these scripts. The `figures` and
`check-figures` targets are available only when all seven scripts are present.

From the Git repository root:

```sh
make -C doc/src/cpsa4manual figures
make -C doc/src/cpsa4manual check-figures
```

These targets require Python 3, `cpsa4`, `cpsa4graph`, `rsvg-convert` and
Ghostscript (`gs`). Select an isolated tool build with `CPSA_BIN_DIR=/path/to/bin`.
The directory must contain executables named `cpsa4` and `cpsa4graph`.
No Cabal command is run. Individual regeneration targets are `figures-shapes`,
`figures-ns`, `figures-blanchet`, `figures-kerberos`, `figures-yahalom` and
`figures-state`. Use `FIGURE_OUTPUT_DIR=/absolute/path` to preview elsewhere.

`figures` reruns analysis and graph generation, validates the selected results,
and writes the 14 maintained figures as SVG/PDF/EPS, plus two Yahalom PNG
fallbacks. Query selection, options and annotations are described below and
checked in the generators. The Makefile inventories the assets, scripts and
seven protocol inputs. `check-figures` verifies that the assets, inputs and
supporting build files are packaged and the scripts are excluded. It regenerates in a
temporary directory, and compares SVG/PNG bytes and PDF/EPS rendered pixels.
Run comparisons with the same tools/fonts as asset generation; renderer or
font changes can require visual review and deliberate regeneration.

Ordinary `make -C doc/src/cpsa4manual` uses the shipped figures and rebuilds the
manual when their PDFs change. It does not rerun analyses. After changing a
protocol or builder, explicitly regenerate its figures and check the manual
text against any changed results. Saved example `.tst` expectations remain a
separate workflow in `doc/examples`; figure generation does not replace them.

After every diagram update, rebuild the manual in isolation and inspect the
complete containing page and relevant adjacent pages: image size, captions,
page-number separation, margins and surrounding text. Automated rendering
comparisons do not replace this layout review. A final release also requires
the version-finalized manual rebuild and source-archive/install checks.

# Generalization and shape comparison figures

Input: `doc/examples/door-disclosure.scm`, one complete person point of view,
default analyzer options. Provenance is recorded in the examples collection.
The current run has labels 0 through 6 and shapes 3 and 6.

From the repository root, with the release tools on PATH:

```sh
python3 doc/src/cpsa4manual/make-shape-figures.py
```

For isolated direct-GHC binaries, pass `--bin-dir /path/to/binaries`.
The script also requires `rsvg-convert` and Ghostscript (`gs`), writes only
its named figure files, and runs analysis/graph generation in a temporary
directory. Each CPSA command has a 60-second timeout. It uses no Cabal commands.

Outputs alongside the script, in PDF, EPS, and editable SVG:

- `door_listener_deletion`: realized item 5 and shape 6, with the deletion
  operation and derivation strand map taken from item 6.
- `door_shape_comparison`: realized item 4 and shape 6, with the seen-child
  and homomorphism-check fields taken from item 4.

The node positions, colors, and ordering arrows come from `cpsa4graph`.
The script adds item/status headings, strand indices, the listener label,
and selected output fields. Blue nodes are receptions; black nodes are
transmissions. Dashed arrows denote ordering with intervening adversary
activity, following the graph tool's convention. Diagrams use a common scale.
These are selected diagrams/output fields, not full screenshots or listings.

The central arrow points toward item 6 in both figures, matching the child or
seen-child link in the analysis. In the comparison figure the homomorphism
itself goes in the opposite direction, from shape 6 into candidate 4. Its
strand map `(0 2)` sends person to person and squealer to squealer, omitting
candidate 4's extra door. No derivation deletes that door from item 4.

The builder checks the relevant output fields before generating images so
changed analysis labels cannot silently acquire the old explanation. If those
checks fail, review the new result and update both the figures and manual prose.
Regenerate the saved `door-disclosure.tst` separately from the examples directory:

```sh
cpsa4 -o door-disclosure.tst door-disclosure.scm
```

Both PDF assets were rendered through Ghostscript and visually inspected.
The manual section's LaTeX replacement is supplied to the author separately;
the distributed manual PDF still needs its final rebuild.


# NS tutorial figures

Input: `doc/examples/ns.scm`, both maintained POV queries, default search
settings, analyzer margin 60. Both private-key assumptions and each query's
nonce-freshness assumption are preserved. Run from the repository root:

```sh
python3 doc/src/cpsa4manual/make-ns-figures.py
```

Use `--bin-dir /path/to/binaries` for an isolated build, or `--output-dir DIR`
to preview without replacing the maintained assets. Requires `cpsa4`,
`cpsa4graph`, `rsvg-convert` and Ghostscript; uses no Cabal commands. Analyzer
runs use `+RTS -M512m -N2 -RTS`; each tool invocation has a 60-second limit.

The script regenerates PDF, EPS and editable SVG assets for these figures:

- `ns_search_tree`: tree roots 0 and 6; tree 0 branches at item 1. Shape 2 is
  also shown by the two seen-child links from realized non-shapes 4 and 5.
- `ns_skel1_cursor`: item 1, parent 0, children 2 and 3; shows the red reception's
  actual message tooltip and the complete current skeleton listing.
- `ns_skel2_cursor`: shape 2, parent 1; shows the responder's actual role-parameter
  tooltip and the complete current skeleton listing.
- `ns_skel4`: responder shape 7, parent 6. The legacy asset basename is retained
  so the manual's existing include resolves to the refreshed result.

These are static compositions of current `cpsa4graph` SVG diagrams, navigation
text and skeleton listings. Callout text is taken directly from the native SVG
hover titles; cursor shapes and tooltip boxes make that text visible in print.
They are not browser screenshots. Node geometry, colors, arrows and tooltips
come from the graph tool. Headers retain the graph's link styling. The builder
checks labels, branching, shape status, coverage links and callout content, so
changed analysis results require review instead of silently reusing old prose.

All four PDFs were rendered and visually inspected. The search-tree paragraph
in `basic.tex` must describe branching and repeated references to shape 2;
the existing skeleton/shape interpretations remain valid. Final manual page
layout and version-finalization checks remain separate.

Header/text audit (2026-11-17): the item/parent/children header in each skeleton
figure aligns with the diagram box's left edge. Independently reran the analyzer
with only `-o OUTPUT ns.scm`, without formatting, runtime or search overrides.
Its parsed output equals the generation run's output, and its graph's listings,
headers, native diagrams and hover titles match the figures. The builder's
`-m 60` controls line wrapping; the RTS options only bound resources.
Audit evidence is located by `/tmp/cpsa-ns-figure-audit-path`.


# Blanchet tutorial figures

Input: `doc/examples/blanchet.scm`, all eight queries with default search,
formatting and runtime settings. Run from the repository root:

```sh
python3 doc/src/cpsa4manual/make-blanchet-figures.py
```

The builder uses shared layout functions from the adjacent `make-ns-figures.py`.
Use `--bin-dir /path/to/binaries` for an isolated build, or `--output-dir DIR`
for previews. Requires `cpsa4`, `cpsa4graph`, `rsvg-convert` and Ghostscript;
each invocation has a 60-second limit. No Cabal commands or search overrides.

Outputs in PDF, EPS and editable SVG:

- `blanchet_tree6`: the initiator-with-data-listener secrecy search, root 6,
  containing labels 6 through 10. All labels are red and there are no shapes.
  A short legend identifies the red labels.
- `blanchet_skel13`: the sole responder-with-data-listener shape, item 13,
  parent 12. Three strands and five events: responder, unnamed listener for d,
  and a height-one initiator whose encryption key b-0 differs from the
  responder's b. Includes the complete current skeleton listing.

Diagram geometry, colors and arrows, and all navigation/listing text, come from
the native graph output. Headers align with the diagram boxes, as in the NS
figures. The builder guards expected labels, secrecy result and shape structure.
Both PDFs were rendered and visually inspected, and their native diagrams,
headers and listing were checked against a separate unadorned default run.
The manual's existing explanations remain valid. Final manual page layout and
version-finalization checks remain separate.


# Required page-layout verification

After changing any diagram or its inclusion size, rebuild the manual in an
isolated directory and visually inspect the complete containing page and relevant
adjacent pages. Check the figure, caption, margins, page number and surrounding
text together. Standalone figure previews do not complete this check. This is
the author's requested workflow as of 2026-11-18. Figures 3.8 and 3.12 use a
7-inch inclusion height so their listings and captions fit within the page.


# Kerberos tutorial figures

Input: `doc/examples/kerb.scm`, both maintained queries, default search,
formatting and runtime settings. Run from the repository root:

```sh
python3 doc/src/cpsa4manual/make-kerberos-figures.py
```

Uses shared layout helpers in the adjacent `make-ns-figures.py`. Accepts
`--bin-dir /path/to/binaries` and `--output-dir DIR`. Requires `cpsa4`,
`cpsa4graph`, `rsvg-convert` and Ghostscript; each command has a 60-second
limit. No Cabal commands or search overrides.

Outputs in PDF, EPS and editable SVG:

- `kerb_skel3_operation_circled`: item 3, parent 2, child 4, for Figure 5.1.
  Includes the complete current listing with a clean vector outline emphasizing
  the displacement operation. The red reception is the message listener (1 0).
- `kerb_skel4`: dead item 4, parent 3, in the overly restrictive model. Four
  strands and nine events; the sole red node is key-listener reception (3 0).
  Includes the entire current skeleton listing instead of the old cropped one.
- `kerb_skel7`: realized attack shape 7, parent 6, in the opaque-ticket model.
  Three strands and seven events, including the unnamed listener for m. The
  key server's b-0 differs from the initiator's b. Includes the entire current
  listing with `(realized)` and `(shape)`.

Native diagrams are uniformly scaled to 75 percent to balance diagram/listing
space, with unchanged geometry, colors, arrows and text. Headers align with
diagram boxes. Listings/navigation text match native graph output exactly.
The builder guards expected labels, status, listener counts, event counts and
red-node identity. The two includes in algebra.tex and Figure 5.1 in algorithm.tex
use height 7in. An isolated
manual rebuild was checked on printed pages 29/31 and surrounding pages 28/30/32;
figures, captions and page numbers fit with clear separation. The existing
protocol explanations remain valid. Evidence and previous asset backups:
`/tmp/cpsa-kerb-figure-refresh-path`. Final release-PDF synchronization remains
separate.


# Channel-Yahalom figures

Inputs: `doc/examples/chan-yahalom-role-decl.scm` and `chan-yahalom.scm`.
Default CLI search settings, preserving each source herald's strand bound 15.
Run from the repository root:

```sh
python3 doc/src/cpsa4manual/make-yahalom-figures.py
```

Uses the adjacent NS builder's layout helpers; accepts `--bin-dir` and
`--output-dir`. Requires `cpsa4`, `cpsa4graph`, `rsvg-convert` and Ghostscript.
Each invocation has a 60-second wall limit. No Cabal commands or CLI search
settings are added.

Outputs PDF/EPS/SVG plus 300-dpi PNG fallbacks:

- `yahalom_ch_resp_pov`: role-declaration model, shape 4, parent 2; responder,
  server and initiator, ten events. The current `(auth ch2 ch3)` and
  `(conf ch2 ch3)` assumptions are printed below the native diagram.
- `yahalom_q_resp_pov1`: per-query model, shape 1, parent 0; responder/server,
  seven events. The only channel assumption is `(auth ch2)`.

Headers and diagrams come from native graph output, with unchanged labels,
geometry, node colors and arrows. Header/diagram label fonts are enlarged to
18 points in the source SVG for legibility in side-by-side figures. Channel
callouts are actual output declarations. Headers align with the diagram boxes.
The manual now includes the vector PDFs; PNG fallbacks are also refreshed.
Both abbreviated strand listings were checked against the corresponding shapes.

The side-by-side minipages and images use heights 3in (Figure 8.2) and 2.5in
(Figure 8.3). An isolated manual rebuild was visually checked on printed pages
85/86 and adjacent pages 84/87, including captions, margins and surrounding text.
Both existing explanations remain valid. Evidence and previous assets/source:
`/tmp/cpsa-yahalom-figure-review-path`. Final release-PDF synchronization remains
separate.

Figure 5.1 presentation follow-up (2026-11-18): replaced the retained raster
screenshot with PDF/EPS/SVG vector output from the same builder. Its diagram,
header and full listing match a fresh default run. The operation highlight is
placed around the two actual operation lines. Kerberos Figures 4.3/4.5 are
unchanged by this builder extension. Rebuilt the manual and visually checked
printed page 44 (PDF 51) plus adjacent pages 43/45; caption, margins and surrounding
text fit. Evidence and previous asset/source backups:
`/tmp/cpsa-kerb-operation-figure-path`.


# State visualization for section 8.2.4

Input: `doc/examples/open-closed.scm`, intermediate item 6 of the second query,
using default CLI settings and the existing herald bound 40. This example was
already introduced in the chapter and uses native load/stor events. Run:

```sh
python3 doc/src/cpsa4manual/make-state-figure.py
```

Uses adjacent NS layout helpers; accepts `--bin-dir` and `--output-dir`.
Requires `cpsa4`, `cpsa4graph`, `rsvg-convert` and Ghostscript, without Cabal.
The analyzer is bounded at 120 seconds, other tools at 60 seconds.
Outputs: `state_visual_elements.pdf`, `.eps` and editable `.svg`.

The left panel is the actual native graph, uniformly scaled to 65 percent;
its viewport has extra right padding so the long owner role label is visible.
No node coordinates, edges, colors, labels or hover titles are changed. The
right panel identifies:

- Light steel blue load (0 0), reading device-key state from store (1 3).
- Gray store (1 3), writing to location lk.
- Orange load (0 1), whose opened-door state is still unexplained.
- Blue leads-to edge (1 3) -> (0 0), carrying the stored state value.
- Black dashed precedence (1 4) -> (0 0), enforced by the dev-up critical-section
  effect rule; the store at (1 4) is to ls, while the load at (0 0) is from lk.
- Ordinary message sends/receptions and vertical strand ordering. The solid
  black edge (2 0) -> (1 0) is the power-up message.

The builder guards item/role heights, relations, intermediate status, event
count and colors. An independent fresh run agrees isomorphically with saved
open-closed.tst; native graph primitives, header, node indices, trace messages,
state transfer and message-order annotations were checked against that output.

The author's proposed insertion follows the existing state-visualization text,
before the Summary subsection. A draft was tested in an isolated manual copy:
new Figure 8.9 on printed page 96, with surrounding pages 95/97 visually checked.
The insertion ends with clearpage to keep the full-page illustration before the
Summary. The repository's manual prose has not been changed; insertion remains
for the author. Draft text, complete preview, source analysis and validation are
located by `/tmp/cpsa-state-visualization-path` (manual-insertion.tex and
validation.json). Both existing door-disclosure figures' full-page layouts were
also checked in this rebuild, on printed pages 46/47.
