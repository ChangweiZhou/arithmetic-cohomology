module

public import RequestProject.Jorgenson.Gluing.ExteriorTransferTrace

/-!
# The exterior transfer, part 8: `γ_eq` (T5/T6)

**`transfer_γ_eq`**: with the matched radii `r₁ = ρ₂`, `r₂ = |τ|/ρ₁`, the capped traces of the
transferred section are the fibre traces under `U = (capFibreIso p 1)⁻¹`,
`p = transferPhase τ`.
-/

@[expose] public noncomputable section

open scoped ContDiff Topology Manifold Real
open Set Filter
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Gluing.ExteriorIso ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.KreinAtlas.Realify
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.CappedSplit
open ArithCoh.Jorgenson.Gluing.CappedHS ArithCoh.Jorgenson.Gluing.CapDtN

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.ExteriorTransfer

section Gamma

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) {τ : Parameter} (S : FiniteHolAtlas X) (P : SpinAtlas S)
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (Pt : ComplexFibreFiniteFramePartition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts))
  (Pc : ComplexFibreFiniteFramePartition (spinLineAtlas P))
  {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4) (L : ℝ)

/-- **The exterior transfer with the concrete cutoffs.** -/
abbrev extE :=
  transferLin B S P e₁ e₂ he₁ he₂ hcharts (firstCut τ h₁ h₁₂ h₂) (secondCut τ h₁ h₁₂ h₂) A Pt Pc L

/-- The trace isometry `U = (capFibreIso p 1)⁻¹`. -/
abbrev extU (τ : Parameter) : TwoCircleTraceSpace ≃ₗᵢ[ℝ] TwoCircleTraceSpace :=
  (capFibreIso (norm_transferPhase τ) norm_one_phase).symm

set_option maxHeartbeats 1000000 in
/-- **`γ_eq`**: the traces of `E f` are those of `f` under `U`. -/
theorem transfer_γ_eq
    (k₁ : Real.sqrt 2 * capRadius L < ρ₂) (k₁' : ρ₂ < 1 / 4)
    (k₂ : Real.sqrt 2 * capRadius L < ‖τ.value‖ / ρ₁) (k₂' : ‖τ.value‖ / ρ₁ < 1 / 4)
    (f : FibSec B τ S P e₁ e₂ he₁ he₂ hcharts A Pt) :
    (matchedCapForm B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc).γ
        (gReal Pc (extE B S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L f)) =
      extU τ ((nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).γ
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f)) := by
  rw [extU]
  apply (capFibreIso (norm_transferPhase τ) norm_one_phase).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change realifyIso (modeRelabel nsReflect (norm_transferPhase τ))
        (neckTraceReal (matchedCapCut B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂').T.c₂ Pc _ _
          (gReal Pc (extE B S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L f))) =
      neckTraceReal (nsCut B τ S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂).c₁ Pt _ _
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f)
    rw [gReal_apply, graphReal_apply, neckTraceReal_ofSmooth, neckTraceReal_ofSmooth,
      realifyIso_apply, down_up]
    congr 1
    ext n
    rw [modeRelabel_apply, traceSmooth_apply, traceSmooth_apply, nsReflect_apply]
    exact (traceCoord_second B S P e₁ e₂ he₁ he₂ hcharts _ _ A h₁ h₁₂ h₂ L k₁ k₁' k₂ k₂' n).symm
  · change realifyIso (modeRelabel (Equiv.refl ℤ) norm_one_phase)
        (neckTraceReal (matchedCapCut B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂').T.c₁ Pc _ _
          (gReal Pc (extE B S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L f))) =
      neckTraceReal (nsCut B τ S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂).c₂ Pt _ _
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f)
    rw [gReal_apply, graphReal_apply, neckTraceReal_ofSmooth, neckTraceReal_ofSmooth,
      realifyIso_apply, down_up]
    congr 1
    ext n
    rw [modeRelabel_apply, traceSmooth_apply, traceSmooth_apply, Equiv.refl_apply, one_mul]
    exact traceCoord_first B S P e₁ e₂ he₁ he₂ hcharts _ _ A h₁ h₁₂ h₂ L k₁ k₁' k₂ k₂' n

end Gamma

end ArithCoh.Jorgenson.Gluing.ExteriorTransfer
