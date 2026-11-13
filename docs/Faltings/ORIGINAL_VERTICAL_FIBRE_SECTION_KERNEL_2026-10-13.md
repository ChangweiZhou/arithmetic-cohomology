# Original finite-place fibre section quotient

This tranche targets the geometric kernel comparison needed before the vertical Riemann–Roch increment in `rr_of_three_local_insertion_rules_global`.

## Checked maps

`ArithCoh.Faltings.Calculus.affineClosedPullback_appTop_kernel` derives the section-map kernel of an actual affine closed pullback from the ring-pushout universal property.

For the original finite-flat `E : RelEffCartierDivisor p` and a height-one prime of the number field's ring of integers:

- `originalVerticalFibreSection_kernel` identifies the kernel of the literal fibre immersion's `appTop` with the extension of the actual base residue-point immersion's kernel.
- `originalVerticalFibreSectionQuotientEquiv` identifies that quotient of the original sections with the actual fibre's sections.
- `originalVerticalFibreSectionQuotientEquiv_mk` computes the comparison on every section as the original fibre restriction.

No desired kernel equality is an input. The two producer modules passed bounded Lean checks; the accompanying ordinary audit reports the axioms of six declarations.

## Atomic import integration

The existing `RelEffCartierDivisor` record, instance attributes and affine instance move byte-for-byte from `DRR/Divisor/Insertion` to the previously checked `RelativeCartierCore`. The old facade preserves its imports and all unmoved declarations. It is included atomically to avoid duplicate names, but that broad facade was not compiled. The narrow receiver dependencies match the checked source bytes.

## Remaining RR obligations

This is the genuine affine global-section quotient. The original surface-stalk localization, local lengths and residue weights, and the cohomological arithmetic Euler-characteristic increment remain to be attached; `hVertical` is not yet discharged. The horizontal same-insertion Green norm comparison, canonical-area identification, actual infinite increment and divisor presentation remain separate.

Historical normalized-Green, closed-kernel and mean-zero-inverse proofs are accepted source-bound results. Their missing retained artifact closure is a current integration/validation issue. The written global point-line metric/gluing candidates and the final canonical-area/same-map attachment must not be inferred from those historical checks.
