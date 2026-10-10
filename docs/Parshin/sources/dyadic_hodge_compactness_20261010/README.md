# Dyadic Hodge compactness iteration — 2026-10-10

## Files

- `DYADIC_HODGE_COMPACTNESS.md` — paper-level proof and formalization handoff.
- `DYADIC_HODGE_COMPACTNESS.tex` — compilable standalone LaTeX manuscript.
- `DYADIC_HODGE_COMPACTNESS.pdf` — 4-page rendered note.
- `check_dyadic_algebra.py` — exact symbolic and finite regression checks.
- `audit_results.json` — checker output (27,430 primitive rational pairs).
- `latex_header.tex` — Pandoc build header.

## New assertion, precisely scoped

There is a **uniform but non-effective** rank-three stable Hodge lattice bound on the two compact 2-adic parameter disks. Together with the previously established Hodge height estimate and Wilms's published delta lower bound, it yields a uniform thickness inequality **on the rational double-conic pencil**. Neither an explicit stable model at 2 nor a numerical lattice comparison constant has been computed. No Lean proof or GitHub push was performed.

## Reproduce

```sh
python check_dyadic_algebra.py
pandoc DYADIC_HODGE_COMPACTNESS.md -f markdown+tex_math_single_backslash -s \
  --top-level-division=section -H latex_header.tex \
  -M title='Dyadic Stable Hodge Lattices on the Double-Conic Pencil' \
  -M subtitle='A uniform rank-three comparison and a fixed-family thickness bound' \
  -M author='Mathematical iteration note (paper-level)' -M date='10 October 2026' \
  -V documentclass=article -V fontsize=10pt -V geometry:margin=0.82in \
  -V colorlinks=true -V urlcolor=blue -o DYADIC_HODGE_COMPACTNESS.tex
pdflatex -interaction=nonstopmode -halt-on-error DYADIC_HODGE_COMPACTNESS.tex
pdflatex -interaction=nonstopmode -halt-on-error DYADIC_HODGE_COMPACTNESS.tex
```

Checks do not certify continuity of stable model metrics, stable lattices, or Wilms's analytic theorem; these are separately identified mathematical inputs in the manuscript.
