# make pdf     rebuild paper/variance.pdf
# The Lean proof has its own check: see lean/README.md.
export SOURCE_DATE_EPOCH = 1797897600
export FORCE_SOURCE_DATE = 1

.PHONY: pdf clean
pdf:
	mkdir -p build
	cd paper && latexmk -g -pdf -interaction=nonstopmode -halt-on-error -outdir=../build variance.tex
	cp build/variance.pdf paper/variance.pdf
clean:
	rm -rf build
