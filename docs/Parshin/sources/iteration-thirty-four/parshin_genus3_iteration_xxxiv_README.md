# Parshin genus-three iteration XXXIV

The PDF and LaTeX source provide an independent investigation of the stable archimedean degeneration at parameter infinity of the Ciani quartic from iteration XXXIII. The verification script checks the reciprocal transformation, 4th-root elliptic blowup charts, semistable-node local implicit equation, Jacobian residue scaling, banana graph epsilon and all degree/slope identities for Chebyshev indices 1-5. It does *not* serve as a trusted proof of algebraic surface gluing or of de Jong's analytic degeneration theorem.

## Status

- New local geometric argument: two elliptic tails and two rational bridges after fourth-root base change; normalized banana lengths 1/2,1/2.
- Published external analytic input: de Jong, *Faltings delta-invariant and semistable degeneration* (2019), Theorem 1.1.
- Main result: Faltings delta near complex infinity is (14/9) log t - 6 log log t + O(1).
- Hodge residue calculation: det Gram = c t^{-11} log t (1+o(1)).
- Conditional arithmetic result: along t ≡ 227 mod 360, hF slope 11/2 and W slope 157/9, assuming small-prime integral model comparisons, genuine p≥7 stable models, and classical Noether normalization.
- Remaining: explicit dyadic stable Hodge / boundary comparison, precise residue-field arithmetic conductor, any general Parshin upper bound.

Run: `python parshin_genus3_iteration_xxxiv_verify.py`

Build: `latexmk -pdf -interaction=nonstopmode -halt-on-error parshin_genus3_iteration_xxxiv.tex`
