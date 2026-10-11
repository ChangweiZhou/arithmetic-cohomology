PARSHIN DOUBLE-CONIC ODD-PRIME COMPENSATION PACKAGE
10 October 2026

Contents
- ODD_COMPENSATION_AND_DYADIC_GATE.md   Markdown mathematical proof note
- ODD_COMPENSATION_AND_DYADIC_GATE.tex  Compilable LaTeX manuscript
- ODD_COMPENSATION_AND_DYADIC_GATE.pdf  Compiled proof note (6 pages)
- verify_odd_compensation.py            Exact arithmetic and SymPy checks
- audit_results.json                    Regression test summary

Claims: all-odd-prime stable-place classification (after an at-most-quadratic
extension at denominator primes); sharp global odd-finite compensation
H_odd <= D0_odd/4; characteristic-two nonreduced-model obstruction; exact
dyadic determinant-lattice change and cancellation identities.

Not claimed: actual stable dyadic lattice determination, dyadic Delta0,
archimedean metric comparison, global BMY, Lean proof or GitHub push.

Reproduce:
  python3 verify_odd_compensation.py --bound 200 --pell-terms 8
  pdflatex -interaction=nonstopmode ODD_COMPENSATION_AND_DYADIC_GATE.tex
  pdflatex -interaction=nonstopmode ODD_COMPENSATION_AND_DYADIC_GATE.tex

The exact checks passed for 24,463 coprime pairs and 8 Pell terms.
LaTeX compilation passed, PDF is 6 pages; no overfull hbox warnings.
