# Original Cartier ideal point frames

This checkpoint advances the independent point-fibre geometry needed for Faltings's Theorem 1(iii), *Calculus on arithmetic surfaces* (1984), printed pp. 396–397.

## Actual geometric producer

`complexFibreOriginalPointFrame_exists` retains the original arithmetic curve, its complex base change, the original complex pole `p` and evaluation point `q`, and the literal kernel ideal sheaf of `p`. From the original smooth-relative-dimension-one hypothesis, it produces a principal refinement of any prescribed affine neighborhood of `q`, a regular equation for that ideal, and scalar coordinates on the actual sheaf-pullback fibre at `q`.

No local parameter, fibre basis or coordinate compatibility premise is supplied. The construction works both at the pole and away from it. At the pole, the constructed fibre frame has a nonzero generator; the ideal fibre is not replaced by evaluation of its equation, whose scalar value vanishes there.

The four producer sources are:

- `CartierGeometricPointFrame`: literal regular equations supply the actual ideal-sheaf restriction isomorphism and point-pullback frame.
- `SectionCartierGeometricPointFrame`: the original smooth section produces the equation and frame at its point.
- `SectionCartierGeometricPointAt`: the same original ideal is framed at an arbitrary complex point inside the prescribed affine chart.
- `ComplexFibreOriginalPointFrame`: the construction is specialized to the original arithmetic curve's complex fibre and actual complex rational points.

The [acceptance receipt](../verification/faltings-original-cartier-point-frames-20261012/receipt.json) binds all four producers and two direct audits to exact source hashes. Eight recursive reports contain only `propext`, `Classical.choice`, and `Quot.sound`. The complete 39-source project closure is byte-identical to the parent branch except for these six new files. Six missing prerequisite artifacts were recovered by small exact-source checks; no mathematical assumption was added during that recovery.

## Next indispensable proof

The literal equation-change coefficient must now be attached to these original fibre frames. Common-refinement compatibility and the positive smooth Green coefficient must then produce a choice-independent intrinsic norm. These remain open, as do the original insertion coherence and theta descent. This checkpoint supplies no insertion isometry, arithmetic RR equality, Noether theorem or arithmetic divisor-zeta theorem.

The paper's insertion-defined determinant metric remains the Faltings RR route. Its later comparison to a spectral/Quillen metric is an additional DRR/Jorgenson problem. See the [full-paper gap tree](FALTINGS_END_TO_END_GAP_TREE_2026-10-12.md) and the [preceding original section/evaluation checkpoint](FALTINGS_ORIGINAL_SECTION_FRAMES_2026-10-12.md).
