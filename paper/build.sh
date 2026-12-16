#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
dest=$PWD
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cp main.tex references.bib "$work/"
mkdir "$work/figures"
cp figures/*.tex "$work/figures/"
cd "$work"

# Build from clean inputs. Keep the previous PDF intact if any pass fails.
typeset_paper() {
    pdflatex -halt-on-error -interaction=nonstopmode -file-line-error \
        -no-shell-escape -jobname=main '\pdfinfoomitdate=1\pdftrailerid{}\input{main.tex}' \
        > typeset.log || { tail -n 40 typeset.log >&2; exit 1; }
}
typeset_paper
bibtex main > bibtex.log || { cat bibtex.log >&2; exit 1; }
typeset_paper
typeset_paper
if grep -E '^!|Warning|Overfull|Underfull' main.log main.blg; then
    echo 'The final TeX or BibTeX run needs attention.' >&2
    exit 1
fi
cp main.{aux,bbl,blg,log,out,pdf} "$dest/"
grep 'Output written on' main.log
