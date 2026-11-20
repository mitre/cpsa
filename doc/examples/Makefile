# Copy this directory to a writable location before running the tools.
.DEFAULT_GOAL := all
CPSAFLAGS ?= +RTS -M512m -N -RTS
CPSATIME ?= time

# SAS inputs are reviewed separately; rule fragments live under reference/.
SRCS := $(filter-out %_sas.scm %_converted.scm,$(wildcard *.scm))

include cpsa4.mk

.PHONY: all clean check-support
all: $(SRCS:%.scm=%.xhtml) $(SRCS:%.scm=%_shapes.xhtml)

# Do not let the shared %.scm: %.prot rule replace an existing tutorial
# input: blanchet.prot and the full blanchet.scm deliberately share a stem.
$(filter-out %_converted.scm,$(wildcard *.scm)): ;

blanchet_converted.scm: blanchet.prot
	cpsa4prot $(CPSAPROTFLAGS) -o $@ $<

# Run in the source tree to verify snapshots of the shared build helpers.
check-support:
	cmp ../cpsa4.mk cpsa4.mk
	cmp ../Make4.hs Make4.hs
	cmp ../cpsa4prolog.pl cpsa4prolog.pl

clean:
	$(RM) -- *.txt *.xhtml *.svg *_sas.text *_converted.scm

# Repository-only maintenance tools are excluded from release packages.
ifneq ($(wildcard check-examples.py cases.json),)
.PHONY: check-examples
PYTHON ?= python3
EXAMPLE_BIN_DIR ?=
EXAMPLE_EXPECTATIONS_DIR ?= $(CURDIR)
EXAMPLE_RESULTS_DIR ?=
check-examples:
	$(PYTHON) check-examples.py --bin-dir "$(EXAMPLE_BIN_DIR)" \
	  --expectations-dir "$(EXAMPLE_EXPECTATIONS_DIR)" --results-dir "$(EXAMPLE_RESULTS_DIR)"
endif
