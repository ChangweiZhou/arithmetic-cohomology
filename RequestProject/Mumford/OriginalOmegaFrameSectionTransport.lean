module

public import RequestProject.Mumford.OriginalOmegaFrameSquareCoherence
public import RequestProject.Mumford.OriginalFrameSectionTransportCore
public import RequestProject.DRR.Divisor.AffineChartSections

/-!
# Actual frame-induced chart-section isomorphism and its product coefficient

The original one-line frame comparison is not merely a relation between
transition functions: the true sheaf isomorphisms
`lineFrameIso U A hU` and `lineFrameIso U B hU` construct an
honest isomorphism of chart MODULE SHEAVES on the same original curve.

Here we evaluate that isomorphism on actual global/local sections and
derive its exact coordinate formula using
`lineFrameMap_coordinates` and `lineTransition_apply`.
At every chart i, the map is multiplication by the forced original
frame gauge u_i, not by an arbitrary scalar.

The final theorem proves the same normalized coordinate identity for
a PAIR of actual chart sections.  The output is transformed by u_i²,
exactly matching the proven omega-squared cocycle. This is the
local-coordinate multiplication square that the global divisor norm
comparison must realize. The complete global norm and Mumford-13
isomorphisms are not asserted.

Source-only. NO Lean/Lake compilation or axiom audit.
-/

/-! Original declarations are re-exported from `OriginalFrameSectionTransportCore`. -/
