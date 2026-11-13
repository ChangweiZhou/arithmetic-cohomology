# Original surface quotient and meeting-fibre stalk

Source base: Faltings `2e5aff40a570f2001c6c075e4b2340764f68afed`.

## Checked original-map result

`OriginalHorizontalVerticalSurfaceQuotient.lean` proves
`originalHorizontalVertical_surfaceQuotientEquivFibreStalk_actual` for the original arithmetic curve `C`, its actual finite-flat horizontal Cartier divisor `E`, a nonzero finite prime `v`, and a point `z` of the genuine meeting fibre. It identifies the original surface-stalk quotient by the sum of the horizontal and vertical ideals with that meeting-fibre stalk.

`originalHorizontalVertical_surfaceQuotientEquivFibreStalk_actual_mk` identifies the equivalence on every surface germ with the composite of the literal `E.ι.stalkMap` and meeting-fibre `stalkMap`. No kernel comparison, arbitrary quotient model, Artinianity or length conclusion is supplied as a premise. The previously checked original meeting-stalk kernel theorem supplies the exact geometric comparison needed by the existing quotient construction.

The producer and ordinary three-declaration axiom audit passed under Lean 4.28.0 and pinned Mathlib. All reports contain only `propext`, `Classical.choice`, and `Quot.sound`. The 19-source closure retains 17 accepted project families. Detailed source, invocation and artifact evidence stays local.

## Reuse and compatibility

Six existing declarations move from `ForwardVerticalStalkQuotientComparison` and `ForwardVerticalFibreStalkArtinian` into the narrow core. The sole proof normalization replaces a failed RingEquiv coercion rewrite with the same typed ring-hom equality under `Ideal.map`. Mathematical statements and quotient maps are unchanged.

Both ordinary compatibility facades retain every old import and all unmoved declaration bodies. They are included atomically and remain uncompiled in this bounded check. The checked producer uses module/public-import headers; the two ordinary facades import it with ordinary imports. No known invalid module-header edge is deferred.

## Exact remaining RR obligations

The next existing consumer is `originalHorizontalVertical_localLength_finite_of_fibreKernel`, whose comparison premise is now produced. Its target is the original `originalHorizontalVertical_localIntersectionLength`, namely the length of the same surface quotient as a module over the original surface stalk. The genuine meeting-fibre Artinian and length consumers still need their focused validation and attachment; no numerical intersection value has been proved by this packet.

This concerns a horizontal Cartier divisor intersected with the actual vertical fibre. It does not replace a vertical component by a finite-flat horizontal divisor. The actual vertical-component arithmetic Euler-characteristic increment `hVertical` in `rr_of_three_local_insertion_rules_global` still needs its cohomology/determinant-degree, residue-weighted intersection and adjunction comparison. The horizontal same-arithmeticInsertion Green norm, infinite increment and divisor decomposition also remain separate original RR obligations.
