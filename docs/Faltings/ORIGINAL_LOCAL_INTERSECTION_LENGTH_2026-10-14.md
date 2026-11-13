# Finite length of the original horizontal/vertical intersection quotient

Source base: Faltings `0c5b45728f3c3e8f883360acda5628a63200d476`.

## Checked original local length

`OriginalHorizontalVerticalLocalLength.lean` proves
`originalHorizontalVertical_localLength_finite` for the original projective-flat arithmetic curve `C`, its actual finite-flat horizontal Cartier divisor `E`, a nonzero finite prime `v`, and every point `z` of the genuine meeting fibre.

The conclusion is that the existing `originalHorizontalVertical_localIntersectionLength C E v z` is not infinity. Its carrier is unchanged: `Module.length` of the quotient by the two original immersion-stalk ideals, as a module over the original surface stalk. There is no supplied kernel comparison, Artinianity, zero-dimensionality, finite-length conclusion or ambient surface-Noetherianity premise.

The proof reuses the already checked original quotient-to-meeting-stalk equivalence. The two existing Artinian producers derive that the actual fibre stalk is Artinian from genuine finiteness of `E` over the base. Restriction of scalars along the actual surjective quotient map gives an Artinian module. The quotient is cyclic; official Hopkins–Levitzki supplies its Noetherianity, so the original module length is finite. No new generic length or intersection model is introduced.

The producer and ordinary three-declaration axiom audit passed under Lean 4.28.0 and pinned Mathlib. All reports contain only `propext`, `Classical.choice`, and `Quot.sound`. The 20-source closure uses 18 accepted project families. Detailed invocation/source/artifact records remain local.

## Atomic reuse

The two original Artinian declarations and the literal localIntersectionLength definition move unchanged into the narrow core. `ForwardHorizontalVerticalLocalIdeals` and `ForwardVerticalFibreStalkArtinian` retain all old imports and unmoved declarations. These two ordinary compatibility facades are included atomically and remain uncompiled; their new imports target the checked module-header core.

This closes the local A1 chain: original surface-to-horizontal ideal germ equality, genuine meeting-fibre quotient comparison, then finite original local length. It does not determine a numerical multiplicity or replace a residue degree by one.

## Remaining original RR joins

The next existing consumers are the residue-weighted arithmetic intersection constructions. They still need the actual residue-field algebra/finiteness transport at these meeting points and attachment of this ideal quotient to the original geometric intersection pairing. Local length is not the vertical-component arithmetic Euler characteristic.

The `hVertical` hypothesis of `rr_of_three_local_insertion_rules_global` still requires the original vertical-component cohomology/determinant-degree and adjunction comparison, retaining H1 and component multiplicities. A horizontal finite-flat Cartier divisor is not a vertical component. The same-arithmeticInsertion Green norm needed for `hHorizontal`, the genuine infinite increment and arbitrary-divisor decomposition remain separate obligations. No further helper gate is implied by this publication.
