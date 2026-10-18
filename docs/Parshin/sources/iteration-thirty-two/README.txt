Genus-three Parshin iteration XXXII
=================================
This is an independent mathematical research iteration, not a completed
number-field Parshin theorem or a new Lean formalization.

Files:
  parshin_genus3_iteration_xxxii.tex  - reproducible LaTeX source
  parshin_genus3_iteration_xxxii.pdf  - compiled 7-page mathematical note
  verify_extremal_cover.py           - exact symbolic cover/branch audits (d=1..8)
  verify_arithmetic_pullback.py      - exact value/factorization diagnostics
  verify_obstructions.py             - modular-square, weighted-RH, ABC-quality checks

Verification:
  python verify_extremal_cover.py
  python verify_arithmetic_pullback.py
  python verify_obstructions.py
  pdflatex -interaction=nonstopmode -halt-on-error parshin_genus3_iteration_xxxii.tex
  pdflatex -interaction=nonstopmode -halt-on-error parshin_genus3_iteration_xxxii.tex

Key precise distinction:
  R_geom(phi) >= 14 deg(phi)+12 is a sharp GEOMETRIC function-field theorem
  for the weighted divisor of eight nodal parameters. It does NOT imply an
  integer radical lower bound. The attached arithmetic upper bounds are
  for actual integer polynomial values but require a separate stable-model
  comparison before they become a genuine Parshin reduced-node cost.

Status: RH theorem proven in note; explicit maps verified symbolically;
number-field Arakelov/stack-level comparisons remain open.
