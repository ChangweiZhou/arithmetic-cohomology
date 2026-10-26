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

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Geom ArithCoh.RelativeCanonical

namespace ArithCoh.DRR.Divisor

section Frames

variable {X : Scheme.{0}} {ι : Type} {U : ι → X.Opens} (g : ChartCocycle U)

/-- The glued map sends the chart frame to the prescribed section. -/
@[simp] lemma chartMap_app_chartUnitFrame (hU : (⨆ i, U i) = ⊤) (F : X.Modules)
    (t : ∀ i, Γ(F, U i))
    (ht : ∀ i j, g.transition i j • moduleRes F inf_le_left (t i) = moduleRes F inf_le_right (t j))
    (i : ι) : (chartMap U g F hU t ht).app (U i) (chartUnitFrame g i) = t i :=
  chartMap_app_frame U g F hU t ht i

end Frames


section Pullback

variable {X Y : Scheme.{0}} (f : Y ⟶ X) {ι : Type} {U : ι → X.Opens} (g : ChartCocycle U)

set_option quotPrecheck false in
local notation "η" f => (Scheme.Modules.pullbackPushforwardAdjunction f).unit

@[simp] lemma pullbackCocycle_transition (i j : ι) :
    (pullbackCocycle f g).transition i j = f.app (U i ⊓ U j) (g.transition i j) := rfl

variable (hU : (⨆ i, U i) = ⊤)

end Pullback

end ArithCoh.DRR.Divisor
