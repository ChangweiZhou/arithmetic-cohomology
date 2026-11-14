module

public import RequestProject.Jorgenson.Gluing.ExteriorIsoAbstract
public import RequestProject.Jorgenson.Gluing.CappedSplitMatched
public import RequestProject.Jorgenson.Gluing.CollarDtNDensityMod

/-!
# The exterior isometry, part 2: `X°_fib ≅ X°_cap` from a smooth exterior transfer (T5/T6)

Specialization of `ExteriorIsoAbstract` to the outside piece `nsOutside` of the flat-neck NS
fibre (two-circle cut `ρ₁ < ρ₂`) and the outside piece `matchedCapOutside` of the matched capped
base (cut radii `r₁`, `r₂`).

* `ExteriorTransfer E U`: a real-linear map `E` from smooth sections of the fibre spin line to
  smooth sections of the base spin line (the transfer of a section through
  `exteriorInclusion`, cut off inside the two caps) such that, for every smooth fibre section `f`,
  - the **outside energies agree** (`q_eq`): total ∂̄-energy of `E f` minus its two cap-disk
    energies `∫_{|z|<rᵢ} H|∂̄F|²` = total ∂̄-energy of `f` minus its neck-annulus energy
    `∫_{ρ₁<|z|≤ρ₂} H|∂̄F|²`;
  - the **outside masses agree** (`m_eq`), likewise;
  - the **traces correspond by `U`** (`γ_eq`);
  - the outside graph of the image is **dense** (`dense`).
* **`ExteriorTransfer.kerIso`** : `KerIso (nsOutside …) (matchedCapOutside …)` — the exterior
  isometry `IX` of `hδ_nsFibres_matched_local`.
* **`ExteriorTransfer.R_outside`**: `nsOutside.R μ = U⁻¹ (matchedCapOutside.R μ) U` and
  **`ExteriorTransfer.R_identity`**: with the capped density statements,
  `conjL U⁻¹ (R_cap μ − N_cap μ) = R_fib μ − 2π N_ann μ` (the `hX` of the T6 comparison).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Topology Manifold
open Set Filter MeasureTheory Metric
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.Gluing.KerForm
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.CappedHS
open ArithCoh.Jorgenson.Gluing.CappedSplit ArithCoh.Jorgenson.Gluing.Convergence
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.ExteriorIso

section Reduce

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (Pt : ComplexFibreFiniteFramePartition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts))
  (Pc : ComplexFibreFiniteFramePartition (spinLineAtlas P))
  {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)
  (L : ℝ) {r₁ r₂ : ℝ}
  (k₁ : Real.sqrt 2 * capRadius L < r₁) (k₁' : r₁ < 1 / 4)
  (k₂ : Real.sqrt 2 * capRadius L < r₂) (k₂' : r₂ < 1 / 4)

/-- Smooth sections of the flat-neck fibre spin line. -/
abbrev FibSec :=
  ComplexFibreLineEnergySection (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
    (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
    (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)

/-- Smooth sections of the matched capped base spin line. -/
abbrev CapSec :=
  ComplexFibreLineEnergySection (spinLineAtlas P) Pc
    (matchedCappedSpinArea B S hcharts A e₁ e₂ he₁ he₂ P L)
    (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L)

/-- **Exterior transfer data** (abstract form): `OutsideTransfer` for the NS fibre and the
matched capped base, parametrized by the fibre's smooth sections: `g₁ = graphReal`,
`g₂ = gReal ∘ E`. -/
abbrev ExteriorTransferData
    (E : FibSec B τ S P e₁ e₂ he₁ he₂ hcharts A Pt →ₗ[ℝ] CapSec B S P e₁ e₂ he₁ he₂ hcharts A Pc L)
    (U : TwoCircleTraceSpace ≃ₗᵢ[ℝ] TwoCircleTraceSpace) : Prop :=
  OutsideTransfer (nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂) (nsAnn τ h₁ h₁₂ h₂)
    (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂)
    (annRestr_q_le B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂)
    (annRestr_m_le B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂)
    (matchedCapForm B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc)
    (restrKerForm (matchedCapRestrData B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc))
    (capCutRestr (matchedCapCut B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂') Pc
      (continuous_matchedWq L) (matchedWq_nonneg L) (continuous_matchedWm L) (matchedWm_nonneg L)
      (pos_of_matched L k₁) (pos_of_matched L k₂))
    (restrKerForm_q_le (matchedCapRestrData B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc))
    (restrKerForm_m_le (matchedCapRestrData B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc))
    (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt) (gReal Pc ∘ₗ E) U

variable {B τ S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L k₁ k₁' k₂ k₂'}

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The exterior isometry `IX : X°_fib ≅ X°_cap`** from exterior transfer data. -/
def ExteriorTransferData.kerIso
    {E : FibSec B τ S P e₁ e₂ he₁ he₂ hcharts A Pt →ₗ[ℝ] CapSec B S P e₁ e₂ he₁ he₂ hcharts A Pc L}
    {U : TwoCircleTraceSpace ≃ₗᵢ[ℝ] TwoCircleTraceSpace}
    (hT : ExteriorTransferData B τ S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L k₁ k₁' k₂ k₂'
      E U) :
    KerIso (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂)
      (matchedCapOutside B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc) :=
  OutsideTransfer.kerIso hT

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The outside DtN families agree**: `R_fib°(μ) = U⁻¹ R_cap°(μ) U`. -/
theorem ExteriorTransferData.R_outside
    {E : FibSec B τ S P e₁ e₂ he₁ he₂ hcharts A Pt →ₗ[ℝ] CapSec B S P e₁ e₂ he₁ he₂ hcharts A Pc L}
    {U : TwoCircleTraceSpace ≃ₗᵢ[ℝ] TwoCircleTraceSpace}
    (hT : ExteriorTransferData B τ S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L k₁ k₁' k₂ k₂'
      E U) (μ : ℝ) :
    conjL U.symm ((matchedCapOutside B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc).R μ) =
      (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R μ :=
  ((OutsideTransfer.traceIso hT).symm.R_eq_conjL μ).symm

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The `R`-identity of the exterior isometry** (the `hX` of the T6 comparison): with the two
density statements of the capped base,
`conjL U⁻¹ (R_cap(μ) − N_cap(μ)) = R_fib(μ) − 2π N_ann(μ)` for every `μ > 0`. -/
theorem ExteriorTransferData.R_identity
    {E : FibSec B τ S P e₁ e₂ he₁ he₂ hcharts A Pt →ₗ[ℝ] CapSec B S P e₁ e₂ he₁ he₂ hcharts A Pc L}
    {U : TwoCircleTraceSpace ≃ₗᵢ[ℝ] TwoCircleTraceSpace}
    (hT : ExteriorTransferData B τ S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L k₁ k₁' k₂ k₂'
      E U)
    (hDa : ModelDense (matchedCapRestrData B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc))
    (hDo : OutsideDense (matchedCapRestrData B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc))
    {μ : ℝ} (hμ : 0 < μ) :
    conjL U.symm ((matchedCapForm B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc).R μ -
        (matchedCapPair B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc).R μ) =
      (nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R μ -
        (2 * π) • annulusDtNOp (1 / 2) μ (Real.log (ρ₂ / ρ₁)) := by
  have hcap := (matchedCapSplitting B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc hDa
    hDo).R_eq hμ
  rw [KerClosedForm.ofClosedForm_R] at hcap
  have hfib := nsTwoCircle_R_eq_add_annulus'' B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ hμ
  rw [hcap, add_sub_cancel_right, hT.R_outside]
  change _ = (plumbingSpinTwoCircleClosedForm B τ S P e₁ e₂ he₁ he₂ hcharts ρ₁ ρ₂ h₁ h₁₂ h₂ Pt
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)).R μ - _
  rw [hfib, add_sub_cancel_right]

end Reduce

end ArithCoh.Jorgenson.Gluing.ExteriorIso
