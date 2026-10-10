# Parshin genus-three iteration XXXV — independent research output

**Date:** 2026-10-09

## Deliverables

- `parshin_genus3_iteration_xxxv.tex`: eight-page mathematical note.
- `parshin_genus3_iteration_xxxv.pdf`: compiled and visually inspected PDF.
- `verify_xxxv.py`: exact SymPy checks for the two-square Ciani parameterization, moduli/Chern relations, the degree constraint, the archimedean threshold and the comparison values.

## Main theorem (proved in the note)

For nonconstant `n,b in Q[t]` of degrees `d,e>0` and two Ciani factors
`P=1+(b-1)(n-1)=U^2`, `M=1+(b+3)(n-1)=V^2`, with `n-b-2 != 0`, necessarily `d >= 3e`. Equality holds only for the reparametrized family

`n=1+c(c^2-4)/8`, `b=c/2-1`, `c in Q[t] nonconstant`.

The proof is a polynomial-divisibility/degree argument; not merely a CAS observation.

## Additional results and caveats

- The semistable genus-three rational-base geometric BMY bound `kappa<=3*delta` follows from classical Chern formulas and a separate ruled-surface calculation. This is a classical consequence, not a new BMY result.
- Conditional on the unresolved XXXIV archimedean/Arakelov asymptotics, any common coefficient `c > 157/14` forces that one Ciani family's nonnegative-complexity discrepancy to negative infinity regardless of finite conductor.
- The proxy weighted reduced polynomial degree `9d+4e` does **not** bound the *actual* number-field conductor from below. No statement disproves or proves Parshin's arithmetic conjecture.
- Latest GitHub background checked: `codex/parshin-ramification` report XXXIII, and Mumford geometric-product development. None of these was changed in this work.

## Reproduction

`python verify_xxxv.py`

`pdflatex -interaction=nonstopmode -halt-on-error parshin_genus3_iteration_xxxv.tex`

Run twice for references. No network dependence in compilation.
