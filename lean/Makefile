# Direct build against a prebuilt Mathlib, compiling only what changed.
#   make -j2 LEAN_PACKAGE_DIR=/path/to/.lake/packages
# Without a prebuilt Mathlib use `lake exe cache get && lake build`.
LEAN ?= $(shell command -v lean || echo $(HOME)/.elan/bin/lean)
OUT := .lake/direct
EMPTY :=
SPACE := $(EMPTY) $(EMPTY)
LIBS := $(subst $(SPACE),:,$(wildcard $(LEAN_PACKAGE_DIR)/*/.lake/build/lib/lean))
FLAGS := -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 $(if $(WERROR),-DwarningAsError=true)
MODULES := $(patsubst ResidueVariance/%.lean,%,$(wildcard ResidueVariance/*.lean))
o = $(patsubst %,$(OUT)/ResidueVariance/%.olean,$(1))

all: $(call o,$(MODULES))
$(OUT)/ResidueVariance/%.olean: ResidueVariance/%.lean
	@test -n "$(LEAN_PACKAGE_DIR)" || { echo "set LEAN_PACKAGE_DIR"; exit 1; }
	@mkdir -p $(OUT)/ResidueVariance
	@LEAN_PATH="$(OUT):$(LIBS)" "$(LEAN)" "+$$(cat lean-toolchain)" $(FLAGS) -o $@ $<
	@echo "built $*"
$(call o,Flip): $(call o,Signs Statement)
$(call o,Coef): $(call o,Flip)
$(call o,Model): $(call o,Coef)
$(call o,Reduce): $(call o,Model)
$(call o,Equality): $(call o,Reduce)
$(call o,Grid): $(call o,Model)
$(call o,Interval): $(call o,Model)
$(call o,Main): $(call o,Equality Grid Interval)
$(call o,Audit): $(call o,Main)
.PHONY: all
