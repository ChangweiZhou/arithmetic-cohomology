module

public import RequestProject.Theta.SpinRefine.UnionLine

/-!
# Item 2, atlas step: refining the atlas does not change `log det(4Δ)`

`refArea A`, `refMetric H`: the area density and line metric of `c.toLineAtlas` read on the
disc refinement (`a ↦` the parent's weight). **`paperLogDet_refine`**: for *any* partitions
`P₁` of `c.toLineAtlas` and `P₂` of `(R.restrictCocycle c).toLineAtlas`,
`log det(4Δ)` and the structure constant agree. Proof: both line data are sub-atlas data
(definitionally: `restrict_inl`, `restrict_inr`) of the union line atlas carrying `unionArea A`,
`unionMetric H`; apply `spectralInvariants_of_common_atlas`.
-/

@[expose] public noncomputable section

open Set Topology
open scoped ContDiff
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.AtlasPort.AtlasIndependence

namespace ArithCoh.Theta.SpinRefine.DiscRefinement

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M] {S : FiniteHolAtlas M}
  (R : DiscRefinement S) (c : LineCocycle S)

theorem inl_cover : ∀ p : M, ∃ k,
    p ∈ (complexFibreLineFrameChart (R.unionCocycle c).toLineAtlas (Sum.inl k)).source := S.cover

theorem inr_cover : ∀ p : M, ∃ k,
    p ∈ (complexFibreLineFrameChart (R.unionCocycle c).toLineAtlas (Sum.inr k)).source :=
  R.atlas.cover

theorem restrict_inl :
    restrictAtlas (R.unionCocycle c).toLineAtlas Sum.inl (R.inl_cover c) = c.toLineAtlas := rfl

theorem restrict_inr :
    restrictAtlas (R.unionCocycle c).toLineAtlas Sum.inr (R.inr_cover c) =
      (R.restrictCocycle c).toLineAtlas := rfl

omit [CompactSpace M] [T2Space M] in
theorem transition_rev {α : Type} {φ : α → OpenPartialHomeomorph M ℂ} {x y : α} {z : ℂ}
    (hz : z ∈ (transition φ x y).source) : transition φ x y z ∈ (transition φ y x).source :=
  ⟨(φ y).map_source hz.2, by
    have h2 : (φ x).symm z ∈ (φ y).source := hz.2
    have h1 : z ∈ (φ x).target := hz.1
    change (φ y).symm (φ y ((φ x).symm z)) ∈ (φ x).source
    rw [(φ y).left_inv h2]; exact (φ x).map_target h1⟩

variable {c}

/-- The area density on the union atlas. -/
def unionArea (A : ComplexFibreSmoothAreaDensity c.toLineAtlas) :
    ComplexFibreSmoothAreaDensity (R.unionCocycle c).toLineAtlas where
  weight x := A.weight (R.upar x)
  smooth x := (A.smooth (R.upar x)).mono (R.utarget_subset x)
  positive x z hz := A.positive _ z (R.utarget_subset x hz)
  transition x y z hz := by
    have h := A.transition (R.upar x) (R.upar y) z (R.usub x y hz)
    have e : ⇑((complexFibreLineFrameChart (R.unionCocycle c).toLineAtlas x).symm.trans
        (complexFibreLineFrameChart (R.unionCocycle c).toLineAtlas y)) =
        ⇑((complexFibreLineFrameChart c.toLineAtlas (R.upar x)).symm.trans
        (complexFibreLineFrameChart c.toLineAtlas (R.upar y))) := R.utransition_coe x y
    rw [e]; exact h

/-- The line metric on the union atlas. -/
def unionMetric (H : ComplexFibreSmoothLineCoefficientMetric c.toLineAtlas) :
    ComplexFibreSmoothLineCoefficientMetric (R.unionCocycle c).toLineAtlas where
  weight x := H.weight (R.upar x)
  smooth x := (H.smooth (R.upar x)).mono (R.utarget_subset x)
  positive x z hz := H.positive _ z (R.utarget_subset x hz)
  transition x y z hz := by
    have h := H.transition (R.upar x) (R.upar y) z (R.usub x y hz)
    have e : ⇑((complexFibreLineFrameChart (R.unionCocycle c).toLineAtlas x).symm.trans
        (complexFibreLineFrameChart (R.unionCocycle c).toLineAtlas y)) =
        ⇑((complexFibreLineFrameChart c.toLineAtlas (R.upar x)).symm.trans
        (complexFibreLineFrameChart c.toLineAtlas (R.upar y))) := R.utransition_coe x y
    have hcoeff : complexFibreLineFrameCoefficient (R.unionCocycle c).toLineAtlas y x
        (((complexFibreLineFrameChart (R.unionCocycle c).toLineAtlas x).symm.trans
          (complexFibreLineFrameChart (R.unionCocycle c).toLineAtlas y)) z) =
        complexFibreLineFrameCoefficient c.toLineAtlas (R.upar y) (R.upar x)
        (((complexFibreLineFrameChart c.toLineAtlas (R.upar x)).symm.trans
          (complexFibreLineFrameChart c.toLineAtlas (R.upar y))) z) := by
      change R.ucoeff c y x (transition R.uchart x y z) = c.coeff _ _ (transition S.chart _ _ z)
      rw [R.ucoeff_of_mem c (transition_rev hz), congrFun (R.utransition_coe x y) z]
    rw [hcoeff, e]; exact h

/-- The area density read on the refinement. -/
def refArea (A : ComplexFibreSmoothAreaDensity c.toLineAtlas) :
    ComplexFibreSmoothAreaDensity (R.restrictCocycle c).toLineAtlas :=
  restrictArea (R.unionCocycle c).toLineAtlas Sum.inr (R.inr_cover c) (R.unionArea A)

/-- The line metric read on the refinement. -/
def refMetric (H : ComplexFibreSmoothLineCoefficientMetric c.toLineAtlas) :
    ComplexFibreSmoothLineCoefficientMetric (R.restrictCocycle c).toLineAtlas :=
  restrictMetric (R.unionCocycle c).toLineAtlas Sum.inr (R.inr_cover c) (R.unionMetric H)

theorem refArea_weight (A : ComplexFibreSmoothAreaDensity c.toLineAtlas) (a : R.ι) (z : ℂ) :
    (R.refArea A).weight a z = A.weight (R.parent a) z := rfl

theorem refMetric_weight (H : ComplexFibreSmoothLineCoefficientMetric c.toLineAtlas) (a : R.ι)
    (z : ℂ) : (R.refMetric H).weight a z = H.weight (R.parent a) z := rfl

/-- A partition of the union atlas. -/
def unionPartition : ComplexFibreFiniteFramePartition (R.unionCocycle c).toLineAtlas :=
  let Q := scalarFramePartition R.uchart R.unionAtlas.cover R.uholo
  ⟨Q.frames, Q.cover, Q.weight, Q.smooth, Q.nonneg, Q.sum_one, Q.support⟩

/-- **Atlas and partition independence along the refinement.** -/
theorem paperLogDet_refine (A : ComplexFibreSmoothAreaDensity c.toLineAtlas)
    (H : ComplexFibreSmoothLineCoefficientMetric c.toLineAtlas)
    (P₁ : ComplexFibreFiniteFramePartition c.toLineAtlas)
    (P₂ : ComplexFibreFiniteFramePartition (R.restrictCocycle c).toLineAtlas) :
    PaperJ.paperLogDet c.toLineAtlas P₁ A H =
        PaperJ.paperLogDet (R.restrictCocycle c).toLineAtlas P₂ (R.refArea A) (R.refMetric H) ∧
      PaperJ.paperStructureConst c.toLineAtlas P₁ A H =
        PaperJ.paperStructureConst (R.restrictCocycle c).toLineAtlas P₂ (R.refArea A)
          (R.refMetric H) := by
  let C : CommonAtlasData (𝔛 := (R.unionCocycle c).toLineAtlas) Sum.inl Sum.inr (R.inl_cover c)
      (R.inr_cover c) A H (R.refArea A) (R.refMetric H) :=
    { partition := R.unionPartition
      area := R.unionArea A
      metric := R.unionMetric H
      area₁ := fun _ _ _ => rfl
      metric₁ := fun _ _ _ => rfl
      area₂ := fun _ _ _ => rfl
      metric₂ := fun _ _ _ => rfl }
  have h := spectralInvariants_of_common_atlas (𝔛 := (R.unionCocycle c).toLineAtlas)
    (e₁ := Sum.inl) (e₂ := Sum.inr) (hc₁ := R.inl_cover c) (hc₂ := R.inr_cover c) P₁ P₂ C
  exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩

end ArithCoh.Theta.SpinRefine.DiscRefinement
