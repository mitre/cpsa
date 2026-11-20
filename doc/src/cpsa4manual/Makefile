BASE_NAME = cpsa4manual
BIB_NAME = secureprotocols
MP_MACROS = strands.mp cmstrands.mp
export BIBINPUTS = .:
include ltxmp.mk

# Regeneration is explicit; ordinary manual builds use the shipped assets.
PYTHON ?= python3
CPSA_BIN_DIR ?=
FIGURE_OUTPUT_DIR ?= $(CURDIR)
FIGURE_BIN_ARG = $(if $(CPSA_BIN_DIR),--bin-dir "$(CPSA_BIN_DIR)")
FIGURE_STEMS = door_listener_deletion door_shape_comparison \
 ns_search_tree ns_skel1_cursor ns_skel2_cursor ns_skel4 \
 blanchet_tree6 blanchet_skel13 kerb_skel4 kerb_skel7 \
 kerb_skel3_operation_circled yahalom_ch_resp_pov yahalom_q_resp_pov1 \
 state_visual_elements
FIGURE_FILES = $(foreach ext,pdf eps svg,$(addsuffix .$(ext),$(FIGURE_STEMS))) \
 yahalom_ch_resp_pov.png yahalom_q_resp_pov1.png
FIGURE_SCRIPTS = make-shape-figures.py make-ns-figures.py \
 make-blanchet-figures.py make-kerberos-figures.py \
 make-yahalom-figures.py make-state-figure.py check-figures.py
FIGURE_INPUTS = door-disclosure.scm ns.scm blanchet.scm kerb.scm \
 chan-yahalom-role-decl.scm chan-yahalom.scm open-closed.scm
FIGURE_GROUPS = shapes ns blanchet kerberos yahalom state

$(BASE_NAME).pdf: Makefile ltxmp.mk $(addsuffix .pdf,$(FIGURE_STEMS))

# Maintenance scripts stay in Git; release builds use the shipped figure PDFs.
ifeq ($(words $(wildcard $(FIGURE_SCRIPTS))),$(words $(FIGURE_SCRIPTS)))
.PHONY: figures check-figures $(addprefix figures-,$(FIGURE_GROUPS))
figures: $(addprefix figures-,$(FIGURE_GROUPS))

figures-shapes:
	$(PYTHON) make-shape-figures.py $(FIGURE_BIN_ARG) --output-dir "$(FIGURE_OUTPUT_DIR)"
figures-state:
	$(PYTHON) make-state-figure.py $(FIGURE_BIN_ARG) --output-dir "$(FIGURE_OUTPUT_DIR)"
figures-ns figures-blanchet figures-kerberos figures-yahalom:
	$(PYTHON) make-$(patsubst figures-%,%,$@)-figures.py $(FIGURE_BIN_ARG) --output-dir "$(FIGURE_OUTPUT_DIR)"

check-figures:
	$(PYTHON) check-figures.py $(FIGURE_BIN_ARG) --make "$(MAKE)"
endif

.PHONY: print-figure-files print-figure-scripts print-figure-inputs
print-figure-files:
	@printf '%s\n' $(FIGURE_FILES)
print-figure-scripts:
	@printf '%s\n' $(FIGURE_SCRIPTS)
print-figure-inputs:
	@printf '%s\n' $(FIGURE_INPUTS)
