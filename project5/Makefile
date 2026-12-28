PYTHON ?= python3
CXX ?= g++
# Fixed UTC timestamp for repeatable TeX metadata.
export SOURCE_DATE_EPOCH := 1798438800

.PHONY: check check-python check-bounded pdf sources
check: check-python check-bounded

check-python:
	mkdir -p tmp/verify
	$(PYTHON) code/enumerate_gf.py --imax 4 --jmax 4 --upto 30 > tmp/verify/functions.json
	cmp data/functions.json tmp/verify/functions.json
	$(PYTHON) code/check.py > tmp/verify/direct.json
	cmp data/direct.json tmp/verify/direct.json
	$(PYTHON) code/state_collision.py > tmp/verify/state_collision.txt
	cmp data/state_collision.txt tmp/verify/state_collision.txt

check-bounded:
	mkdir -p tmp/verify
	$(CXX) -O3 -std=c++17 -Wall -Wextra code/bounded.cpp -o tmp/verify/bounded
	tmp/verify/bounded > tmp/verify/bounded.csv
	cmp data/bounded.csv tmp/verify/bounded.csv
	$(PYTHON) code/compare.py

pdf:
	mkdir -p tmp/pdfs output/pdf
	latexmk -pdf -halt-on-error -interaction=nonstopmode -outdir=tmp/pdfs paper/rajchgot.tex
	cp tmp/pdfs/rajchgot.pdf output/pdf/rajchgot.pdf

sources:
	bash source/fetch.sh
