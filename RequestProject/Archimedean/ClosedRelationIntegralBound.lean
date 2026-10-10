module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Topology.Algebra.Module.LinearMapPiProd
public import Mathlib.Analysis.Normed.Group.Submodule

/-! Fresh reconstruction of a cancellation-preserving closed-relation bound.
A norm estimate on an actual linear relation extends to its closure. The
norm of the first component integral is bounded by the norm of the second
component integral, so cancellation inside the latter is retained.
No integral norm estimate is assumed. Fresh Lean validation is required. -/

@[expose] public noncomputable section

open Set MeasureTheory Filter

namespace ArithCoh.Archimedean

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

local instance closedRelationInputReal : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ ℂ X
local instance closedRelationOutputReal : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ ℂ Y

/-- The same norm bound holds on the genuine closure of a linear relation. -/
theorem closedRelation_norm_le (S : Submodule ℂ (X × Y)) (C : ℝ)
    (hS : ∀ p ∈ S, ‖p.1‖ ≤ C * ‖p.2‖) (p : S.topologicalClosure) :
    ‖p.val.1‖ ≤ C * ‖p.val.2‖ := by
  have hc : IsClosed {q : X × Y | ‖q.1‖ ≤ C * ‖q.2‖} :=
    isClosed_le continuous_fst.norm (continuous_const.mul continuous_snd.norm)
  exact (closure_minimal hS hc) p.property

variable (S : Submodule ℂ (X × Y))

local instance closedRelationReal : NormedSpace ℝ S.topologicalClosure :=
  NormedSpace.restrictScalars ℝ ℂ S.topologicalClosure

/-- Actual component integrability produces integrability in the closed
relation, using the inherited product norm. -/
theorem closedRelation_integrable {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (g : Z → S.topologicalClosure)
    (hgm : AEStronglyMeasurable g μ)
    (hX : Integrable (fun z => (g z).val.1) μ)
    (hY : Integrable (fun z => (g z).val.2) μ) : Integrable g μ := by
  apply (hX.norm.add hY.norm).mono' hgm
  exact Eventually.of_forall fun z => by
    change max ‖(g z).val.1‖ ‖(g z).val.2‖ ≤ ‖(g z).val.1‖ + ‖(g z).val.2‖
    exact max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))

/-- Integrating actual closed-relation columns preserves the norm bound on
the two literal component integrals, without discarding their cancellation. -/
theorem closedRelation_integral_norm_le [CompleteSpace X] [CompleteSpace Y]
    (C : ℝ) (hS : ∀ p ∈ S, ‖p.1‖ ≤ C * ‖p.2‖)
    {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (g : Z → S.topologicalClosure)
    (hgm : AEStronglyMeasurable g μ)
    (hX : Integrable (fun z => (g z).val.1) μ)
    (hY : Integrable (fun z => (g z).val.2) μ) :
    ‖∫ z, (g z).val.1 ∂μ‖ ≤ C * ‖∫ z, (g z).val.2 ∂μ‖ := by
  have hg : Integrable g μ := closedRelation_integrable S μ g hgm hX hY
  let F : S.topologicalClosure →L[ℂ] X :=
    (ContinuousLinearMap.fst ℂ X Y).comp S.topologicalClosure.subtypeL
  let D : S.topologicalClosure →L[ℂ] Y :=
    (ContinuousLinearMap.snd ℂ X Y).comp S.topologicalClosure.subtypeL
  have hF : (∫ z, (g z).val.1 ∂μ) = F (∫ z, g z ∂μ) :=
    F.integral_comp_comm hg
  have hD : (∫ z, (g z).val.2 ∂μ) = D (∫ z, g z ∂μ) :=
    D.integral_comp_comm hg
  rw [hF, hD]
  exact closedRelation_norm_le S C hS (∫ z, g z ∂μ)

end ArithCoh.Archimedean
