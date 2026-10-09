Genus-three arithmetic BMY: radical stress tests -- iteration LaTeX package

Files
  parshin_genus3_stress_test_iteration.tex  : standalone LaTeX research note
  parshin_genus3_stress_test_iteration.pdf  : compiled 8-page PDF
  parshin_genus3_stress_test_verify.py      : exact symbolic / integer-factorization checks

Build
  pdflatex -interaction=nonstopmode parshin_genus3_stress_test_iteration.tex
  pdflatex -interaction=nonstopmode parshin_genus3_stress_test_iteration.tex

Algebra audit
  python parshin_genus3_stress_test_verify.py
  (requires sympy)

Proof status
  Polynomial, Pell and mixed-graph elementary identities are checked.
  The paper deliberately labels arithmetic-surface and model-metric bridges
  as open and does not claim an unconditional arithmetic BMY result.
