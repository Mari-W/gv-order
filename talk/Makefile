# Build the talk. The paper's macro files are found through TEXINPUTS (latexmkrc).
.PHONY: all clean

all: main.pdf

main.pdf: main.tex preamble-talk.tex beamerthemeproglang.sty $(wildcard ../paper/*.tex) $(wildcard ../paper/figures/*.tex) $(wildcard ../paper/gen/examples/*.tex)
	latexmk -pdf -interaction=nonstopmode main.tex

clean:
	latexmk -C
