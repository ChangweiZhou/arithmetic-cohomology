# Original ideal pullback and native stalk comparison

Source base: Faltings `6f975fc5997edbe8b0d43306c29d0d05cac147a7`.

## Checked result

`IdealSheafStalkComap.lean` proves:

- `idealSheaf_comap_germ_on_affineSource`: the germ of the actual pulled-back ideal sheaf is the image of its target germ under the original stalk map. The source is affine, the morphism is affine, and the target can be nonaffine.
- `closedImmersion_stalkKernel_germ_at_equal_point`: the native closed-immersion stalk kernel equals the germ ideal on any actual affine neighborhood, transported along the proved point equality.
- `closedImmersion_comap_germ_eq_stalkKernel_image`: combining these identifies the pulled-back ideal germ with the image of the original closed-immersion stalk kernel. No kernel-comparison equation is supplied as a hypothesis.

The producer and ordinary three-declaration axiom audit passed under Lean 4.28.0 and the pinned Mathlib source. All reports use only `propext`, `Classical.choice`, and `Quot.sound`. The six-source closure used four exact retained project families; no broad build or facade modification was needed. Full source, invocation, artifact and terminal evidence is retained locally.

## Riemann–Roch connection and remaining work

This is the actual map law isolated by A1 in `OriginalHorizontalVerticalStalkComapCriterion`: specialize the affine source to the genuine finite horizontal Cartier scheme, the map to its original immersion, and the ideal to the original vertical fibre kernel. Its explicit original-curve receiver attachment is still to be checked.

Reuse the existing `ForwardVerticalStalkQuotientComparison` and `ForwardVerticalFibreStalkArtinian` producers to turn that equality into the original surface-quotient/fibre-stalk comparison and finite local length. Their current broad consumer closures remain unvalidated; this note does not certify them. The existing residue-field/cardinality and determinant exact-sequence infrastructure should likewise be reused.

The arithmetic `hVertical` Euler-characteristic increment still needs its original cohomology/determinant-degree and intersection attachment. Local finite length alone does not supply that increment. Horizontal same-`arithmeticInsertion` Green norm compatibility, the infinite increment and divisor decomposition remain separate RR obligations.
