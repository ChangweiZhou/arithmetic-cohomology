# Original meeting-point residue fields and degree

The actual horizontal/vertical local-intersection path now has a checked residue-field input as well as the previously checked original quotient and finite module length.

## Checked original maps

`OriginalFinitePlaceResidueFields.lean` moves nine existing declarations without changing their bodies. It constructs the genuine intrinsic residue-field equivalence at a number-field prime with `O_K/v`, and retains the residue map and algebra induced by the original arithmetic morphism `C.f`.

`OriginalHorizontalVerticalResidueFields.lean` proves:

- `originalHorizontalVerticalMeeting_sections_finite`: global sections of the actual finite fibre are a finite ring, through its original finite top-section map.
- `originalHorizontalVerticalMeeting_stalk_finite`: its native affine stalk is finite, using the existing Artinian localization-surjectivity argument.
- `originalHorizontalVertical_surfaceResidue_finite`: the surface residue field at the same original meeting point is finite, using the literal immersion residue-field map.
- `originalHorizontalVertical_surfaceResidue_card_pow_finrank`: its cardinality is `#(O_K/v)` raised to the true extension degree for the algebra induced by `C.f`.

No residue-degree-one assumption, chosen field map, finite-residue hypothesis, or alternative quotient is introduced. Empty fibres and bad/nonreduced special fibres are allowed by the original finite-flat divisor data.

## Check evidence

Actual session85957, 2026-10-14, completed05:31:46 UTC. Both producers passed unchanged in9.794s and8.166s; the ordinary five-report audit passed in12.865s. All reports use only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

Sources: core SHA256 `62d051381dfd35b42dd6abed2364bc228d13f100268d34792d79a15a30b431a3`; receiver `2581a0aa004a6d2fd2e5ccfdec0d727e2ec09e2043751330d8ef13a7697f3f56`; audit `80a30b9c7a7c04fa229b4225554be2f30101974c7620c5aa47b1f2a07d48dc8f`.
Receipt SHA256 `4b603af5a2f616c3966951325affc872d9263ab3de500593be9139ef2ab00b10`. The selected closure has eleven sources, eight retained predecessor families, and no project rebuild beyond the two named producers.

The two ordinary compatibility facades preserve every prior import and all unmoved text. They import the module core and have no ordinary-core/public-import header mismatch; the broad facades themselves were not compiled.

## Direct RR consumer and remaining proof

The immediate existing consumer is `originalHorizontalVertical_finiteContribution`, which uses the original local module length and `log #kappa(x)`. Its finite-residue input is definitionally the same stalk/maximal-ideal quotient proved finite here. The true residue degree is preserved when comparing the point weight with the base-prime weight. The finite-sum consumer's narrow receiving extraction is still separate.

This is a horizontal finite-flat divisor E intersecting the actual vertical fibre. It does not supply the arithmetic Euler-characteristic increment for an arbitrary vertical prime component c. The terminal target `rr_of_three_local_insertion_rules_global` still needs

`chi(d+c) - chi(d) = I.pair c (2 • d+c-omega)/2`.

The remaining original geometric join is the component sequence `0 → L → L(c) → i_*(L(c)|c) → 0`, its arithmetic chi comparison with `log #kappa(v) * (dim H0 - dim H1)` on that component, and finite-field curve RR/adjunction. Existing `SheafLambdaExact.sheafLambdaClass_exact` retains both H0 and H1 and provides generic determinant-class exactness; its actual component/arithmetic-degree attachment remains. A vertical component cannot be substituted into the finite-flat `RelEffCartierDivisor C.f` type.

Horizontal same-`arithmeticInsertion` Green norm, the infinite increment, and genuine divisor decomposition remain separate inputs. The theorem's existing paper reference is Faltings's *Calculus on arithmetic surfaces*, Theorem3, pp.405–406; see the [official article record](https://annals.math.princeton.edu/1984/119-2/p04).
