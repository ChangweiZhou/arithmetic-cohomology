module

public import RequestProject.RelativeCanonical.LineRepresentation
public import RequestProject.RelativeCanonical.TensorLocalFrames
public import RequestProject.DRR.Divisor.PullbackChartCore

/-!
# Pullback of chart line bundles

A chart line bundle `chartModule U g` on `X` is glued from copies of `𝒪` on a cover `U` along a
cocycle `g`. For an arbitrary morphism `f : Y ⟶ X` we identify its pullback with the chart line
bundle of the pulled-back cocycle on the pulled-back cover:

`f^* chartModule U g ≅ chartModule (f⁻¹ U) (f^♯ g)`  (`pullbackChartIso`).

* `chartUnitFrame g i`: the chart section with `i`-th coordinate `1`, the frame on `U i`.
  `chartUnitFrame_compat`: `g_ij • e_i = e_j` on `U i ⊓ U j`.
* `chartModule_hom_ext`: two maps out of a chart module agreeing on the frames are equal.
* `pullbackCocycle f g`: the cocycle `f^♯ g_ij` on `f⁻¹ U`.
* Both directions of the isomorphism are built with the existing gluing map `chartMap`:
  - `pullbackChartInv` sends frames to the unit images `η(e_i)` of the frames;
  - `pullbackChartHom` is adjoint to the map `chartModule U g ⟶ f_* chartModule (f⁻¹ U) (f^♯ g)`
    sending frames to frames.
  Both composites are identities because they fix the frames.

The isomorphism is canonical. No local frame of the pullback is chosen, and no hypothesis on `f` is
needed.
-/

/-! All original pullback-chart declarations are re-exported from `PullbackChartCore`. -/
