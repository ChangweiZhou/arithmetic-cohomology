# Actual original arithmetic-surface adjunction on the complex fibre

`GlobalIso.lean` constructs the requested endpoint

```
omegaAdjKaehlerIso C σ hSmooth :
  complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C) ≅
    (complexFibreMap C.toProjectiveFlatRelativeCurve σ).kaehler
```

The only data are the original LCI projective arithmetic surface, its complex
embedding and generic-fibre smoothness. No comparison isomorphism,
nondegeneracy, covering or transition equality is assumed.

The actual point atlas gives scheme-wide covering, using proved properness,
Jacobson closed points and actual field-valued scheme points. Coordinate
section-ring differential bases are identified with literal Kähler sheaf
frame coordinates. The original normalized adjunction transition equals
the Kähler transition as an algebraic section on every common arithmetic
affine/principal neighborhood. Genuine neighborhoods around every scheme
point and sheaf separation extend this identity to arbitrary open overlaps.
The two actual frame cocycles therefore agree, and their existing genuine
line-frame representations construct mutually inverse module-sheaf maps.

This is an arithmetic-surface endpoint. The elementary algebraically closed
point-cover helper is only an internal ingredient. It makes no arbitrary-base
adjunction assertion. The differential-first/quotient-first normalization and
Euler sign of the preceding atlas packet are retained.

General arithmetic-surface Mumford/DRR canonical determinant maps, integral
S6 descent/discriminant corrections and the same-map metric comparisons remain
separate obligations. The sheaf isomorphism does not settle them.
