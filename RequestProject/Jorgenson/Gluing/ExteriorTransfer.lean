module

public import RequestProject.Jorgenson.Gluing.ExteriorTransferDense

/-!
# The exterior transfer, part 15: `ExteriorSmoothTransfer`, `IX` and `hX` (T5/T6)

With the matched cut radii `r₁ = ρ₂` (first marked chart) and `r₂ = |τ|/ρ₁` (second marked
chart) — the images of the two fibre cut circles `|z| = ρ₂`, `|z| = ρ₁` under the plumbing
identification `z = u`, `z = τ/w`:

* **`exteriorSmoothTransfer`**: `ExteriorSmoothTransfer … (extE …) (extU τ)`, with the explicit
  transfer `extE` (`transferLin` with the concrete cutoffs) and
  `extU τ = (capFibreIso (transferPhase τ) 1)⁻¹`;
* **`extIX`**: the exterior isometry `KerIso (nsOutside …) (matchedCapOutside …)`;
* **`ext_R_outside`**: `conjL U (R°_cap(μ)) = R°_fib(μ)` for every `μ`;
* **`ext_hX`**: the T6 identity `conjL U (R_cap(μ) − N_cap(μ)) = R_fib(μ) − 2π N_ann(μ)` for
  all `μ > 0` (given the capped density statements `hDa`, `hDo`), and
  **`ext_hX_eventually`**: eventually near any `λ > 0`.
-/

@[expose] public noncomputable section

open scoped ContDiff Topology Manifold Real
open Set Filter MeasureTheory Metric
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Gluing.ExteriorIso ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.KerForm ArithCoh.Jorgenson.Gluing.CollarDtN
open ArithCoh.Jorgenson.Gluing.CappedSplit ArithCoh.Jorgenson.Gluing.CappedHS
open ArithCoh.Jorgenson.Gluing.CapDtN ArithCoh.Jorgenson.Gluing.Convergence

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.ExteriorTransfer

section Main

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) {τ : Parameter} (S : FiniteHolAtlas X) (P : SpinAtlas S)
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (Pt : ComplexFibreFiniteFramePartition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts))
  (Pc : ComplexFibreFiniteFramePartition (spinLineAtlas P))
  {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4) (L : ℝ)
  (k₁ : Real.sqrt 2 * capRadius L < ρ₂) (k₂ : Real.sqrt 2 * capRadius L < ‖τ.value‖ / ρ₁)

include h₁ h₁₂ h₂ in
/-- The second matched radius is below `¼`. -/
theorem second_radius_lt : ‖τ.value‖ / ρ₁ < 1 / 4 := (second_radii τ h₁ h₁₂ h₂).2.2.2

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The outside restrictions of all smooth capped sections are dense. -/
theorem capOut_denseRange :
    DenseRange (fun g : CapSec B S P e₁ e₂ he₁ he₂ hcharts A Pc L =>
      restrOutRestr (matchedCapRestrData B S hcharts A e₁ e₂ he₁ he₂ P L k₁ h₂ k₂
        (second_radius_lt h₁ h₁₂ h₂) Pc) (gReal Pc g)) :=
  denseRange_outRestr_comp _ _ _ _ _ (gReal_denseRange Pc)

/-- The reverse transfer of a capped section, as a fibre energy section. -/
abbrev revSec (g : CapSec B S P e₁ e₂ he₁ he₂ hcharts A Pc L) :
    FibSec B τ S P e₁ e₂ he₁ he₂ hcharts A Pt :=
  (complexFibreLineEnergySectionEquiv _ _ _ _).symm
    (revSection B S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂
      (complexFibreLineEnergySectionEquiv _ _ _ _ g))

set_option maxHeartbeats 1000000 in
theorem vanishOff_rev (g : CapSec B S P e₁ e₂ he₁ he₂ hcharts A Pc L) :
    VanishOff (matchedCapCut B S hcharts A e₁ e₂ he₁ he₂ P L k₁ h₂ k₂
      (second_radius_lt h₁ h₁₂ h₂)) Pc
      (extE B S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L
        (revSec B S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L g) - g) := by
  intro i z hz h1 h2
  have hev := transfer_rev_ev B S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂
    (complexFibreLineEnergySectionEquiv _ _ _ _ g) i hz h1 h2
  filter_upwards [hev] with w hw
  rw [map_sub, equiv_transferLin, LinearEquiv.apply_symm_apply, CollarDtN.coeff_sub', hw,
    sub_self]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem restr_rev_eq (g : CapSec B S P e₁ e₂ he₁ he₂ hcharts A Pc L) :
    restrOutRestr (matchedCapRestrData B S hcharts A e₁ e₂ he₁ he₂ P L k₁ h₂ k₂
        (second_radius_lt h₁ h₁₂ h₂) Pc)
      (gReal Pc (extE B S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L
        (revSec B S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L g))) =
    restrOutRestr (matchedCapRestrData B S hcharts A e₁ e₂ he₁ he₂ P L k₁ h₂ k₂
        (second_radius_lt h₁ h₁₂ h₂) Pc) (gReal Pc g) := by
  have h0 : restrOutRestr (matchedCapRestrData B S hcharts A e₁ e₂ he₁ he₂ P L k₁ h₂ k₂
      (second_radius_lt h₁ h₁₂ h₂) Pc)
      (gReal Pc (extE B S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L
        (revSec B S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L g) - g)) = 0 :=
    restrOutRestr_eq_zero_of_vanishOff (continuous_matchedWq L) (matchedWq_nonneg L)
      (continuous_matchedWm L) (matchedWm_nonneg L) (pos_of_matched L k₁) (pos_of_matched L k₂)
      (vanishOff_rev B S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L k₁ k₂ g)
  have hlin := map_sub ((restrOutRestr (matchedCapRestrData B S hcharts A e₁ e₂ he₁ he₂ P L k₁ h₂
      k₂ (second_radius_lt h₁ h₁₂ h₂) Pc)).toLinearMap ∘ₗ gReal Pc)
    (extE B S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L
      (revSec B S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L g)) g
  exact sub_eq_zero.mp (hlin.symm.trans h0)

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **`dense`**: the outside restrictions of the transferred sections are dense. -/
theorem transfer_dense :
    DenseRange (fun f => restrOutRestr
      (matchedCapRestrData B S hcharts A e₁ e₂ he₁ he₂ P L k₁ h₂ k₂
        (second_radius_lt h₁ h₁₂ h₂) Pc)
      (gReal Pc (extE B S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L f))) := by
  refine Dense.mono ?_ (capOut_denseRange B S P e₁ e₂ he₁ he₂ hcharts A Pc h₁ h₁₂ h₂ L k₁ k₂)
  rintro _ ⟨g, rfl⟩
  exact ⟨revSec B S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L g,
    restr_rev_eq B S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L k₁ k₂ g⟩

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The smooth exterior transfer data** of the flat-neck NS fibre and the matched capped base,
with the matched cut radii `ρ₂`, `|τ|/ρ₁`. -/
theorem exteriorSmoothTransfer :
    ExteriorSmoothTransfer B τ S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L k₁ h₂ k₂
      (second_radius_lt h₁ h₁₂ h₂)
      (extE B S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L) (extU τ) where
  q_eq f := transfer_q_eq B S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L k₁ k₂ f
  m_eq f := transfer_m_eq B S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L k₁ k₂ f
  γ_eq f := transfer_γ_eq B S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L k₁ h₂ k₂
    (second_radius_lt h₁ h₁₂ h₂) f
  dense := transfer_dense B S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L k₁ k₂

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The exterior isometry `IX : X°_fib ≅ X°_cap`.** -/
def extIX :
    KerIso (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂)
      (matchedCapOutside B S hcharts A e₁ e₂ he₁ he₂ P L k₁ h₂ k₂ (second_radius_lt h₁ h₁₂ h₂) Pc) :=
  (exteriorSmoothTransfer B S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L k₁ k₂).kerIso

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The outside DtN families agree**, for every `μ`. -/
theorem ext_R_outside (μ : ℝ) :
    conjL (capFibreIso (norm_transferPhase τ) norm_one_phase)
        ((matchedCapOutside B S hcharts A e₁ e₂ he₁ he₂ P L k₁ h₂ k₂
          (second_radius_lt h₁ h₁₂ h₂) Pc).R μ) =
      (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R μ :=
  ExteriorSmoothTransfer.R_outside_capFibreIso (norm_transferPhase τ) norm_one_phase
    (exteriorSmoothTransfer B S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L k₁ k₂) μ

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **`hX`**: the T6 identity, for every `μ > 0`. -/
theorem ext_hX
    (hDa : ModelDense (matchedCapRestrData B S hcharts A e₁ e₂ he₁ he₂ P L k₁ h₂ k₂
      (second_radius_lt h₁ h₁₂ h₂) Pc))
    (hDo : OutsideDense (matchedCapRestrData B S hcharts A e₁ e₂ he₁ he₂ P L k₁ h₂ k₂
      (second_radius_lt h₁ h₁₂ h₂) Pc))
    {μ : ℝ} (hμ : 0 < μ) :
    conjL (capFibreIso (norm_transferPhase τ) norm_one_phase)
        ((matchedCapForm B S hcharts A e₁ e₂ he₁ he₂ P L k₁ h₂ k₂
            (second_radius_lt h₁ h₁₂ h₂) Pc).R μ -
          (matchedCapPair B S hcharts A e₁ e₂ he₁ he₂ P L k₁ h₂ k₂
            (second_radius_lt h₁ h₁₂ h₂) Pc).R μ) =
      (nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R μ -
        (2 * π) • annulusDtNOp (1 / 2) μ (Real.log (ρ₂ / ρ₁)) :=
  ExteriorSmoothTransfer.R_identity_capFibreIso (norm_transferPhase τ) norm_one_phase
    (exteriorSmoothTransfer B S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L k₁ k₂) hDa hDo hμ

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **`hX` eventually near `λ > 0`.** -/
theorem ext_hX_eventually
    (hDa : ModelDense (matchedCapRestrData B S hcharts A e₁ e₂ he₁ he₂ P L k₁ h₂ k₂
      (second_radius_lt h₁ h₁₂ h₂) Pc))
    (hDo : OutsideDense (matchedCapRestrData B S hcharts A e₁ e₂ he₁ he₂ P L k₁ h₂ k₂
      (second_radius_lt h₁ h₁₂ h₂) Pc))
    {l₀ : ℝ} (hl : 0 < l₀) :
    ∀ᶠ μ in 𝓝 l₀,
      conjL (capFibreIso (norm_transferPhase τ) norm_one_phase)
          ((matchedCapForm B S hcharts A e₁ e₂ he₁ he₂ P L k₁ h₂ k₂
              (second_radius_lt h₁ h₁₂ h₂) Pc).R μ -
            (matchedCapPair B S hcharts A e₁ e₂ he₁ he₂ P L k₁ h₂ k₂
              (second_radius_lt h₁ h₁₂ h₂) Pc).R μ) =
        (nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R μ -
          (2 * π) • annulusDtNOp (1 / 2) μ (Real.log (ρ₂ / ρ₁)) := by
  filter_upwards [lt_mem_nhds hl] with μ hμ
  exact ext_hX B S P e₁ e₂ he₁ he₂ hcharts A Pt Pc h₁ h₁₂ h₂ L k₁ k₂ hDa hDo hμ

end Main

end ArithCoh.Jorgenson.Gluing.ExteriorTransfer
