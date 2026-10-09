# Parshin arithmetic BMY — Iteration XLI

## Result and exact scope

The target is Parshin (1990) formulas (9)--(10), **not** an ABC conditional surrogate.
The 1990 Bost--Mestre--Moret-Bailly genus-two example `y^2+y=x^5` is an
explicit arithmetic curve with good reduction over a published degree-40
extension. The source supplies an exact Gamma-value stable Faltings height
formula, the extension discriminant, and geometric positivity.

The new rational certificate proves `h_F < -2597/1000` and `d_K < 117/25`.
The same-model Noether formula then gives `delta_F < -823/50 - e`.
Thus any normalized corrected Parshin inequality with `(c1,c2)=(3,1)`
valid for this curve **requires** `c3 > 2001/50+4e >= 40.02`.
It also independently proves that the naive arithmetic Chern inequality
`c1^2 <= A*c2` fails for all A>0.

This does **not** disprove the corrected formula (10) with unrestricted c3,
or prove a new general genus-three inequality. It is fully closed as
**ordinary mathematics using proved published geometric inputs**;
the geometric input is **not** end-to-end kernel-formalized in Lean.

## Files

- `parshin_iteration_xli.tex`: complete proof, target normalization and citations.
- `parshin_iteration_xli.pdf`: compiled 4-page research note.
- `verify_xli.py`: exact rational verifier requiring only Python >=3.9.
- `verification.log`: exact verification output.
- `SHA256SUMS`: integrity hashes.

## Reproduce

```bash
python3 verify_xli.py
pdflatex -halt-on-error -interaction=nonstopmode parshin_iteration_xli.tex
pdflatex -halt-on-error -interaction=nonstopmode parshin_iteration_xli.tex
```

## Source boundaries

* Bost--Mestre--Moret-Bailly (1990), Astérisque 183, pp. 69--105:
  https://numdam.org/item/AST_1990__183__69_0.pdf
* Parshin (1990), Math. USSR Sbornik 66, formulas (9)--(10):
  https://doi.org/10.1070/SM1990V066N01ABEH001171
* Jorgenson--Kramer (2014), section 7.1:
  https://doi.org/10.5802/afst.1420

No GitHub commit, fresh Lean build or new general-Parshin proof is asserted.
