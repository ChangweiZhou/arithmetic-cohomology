module

public import RequestProject.Jorgenson.Gluing.ExteriorGapAbstract
public import RequestProject.Jorgenson.Gluing.ExteriorTransfer
public import RequestProject.Jorgenson.Gluing.UniformGapIMSFibre
public import RequestProject.Jorgenson.Gluing.CappedDensitySplit

/-!
# The fibre exterior gap from the capped gap (T6, (i), R2 discharged modulo the capped gap)

`fibreForm_uniformGap_of_exterior` needs a uniform exterior gap
`δ ‖ι χ_out u‖² ≤ q(χ_out u)` for the IMS exterior piece `χ_out = (nsCutoffs τ).χo` of the
flat-neck NS fibre. Here it is derived from a gap of the matched capped bases, through the committed
exterior isometry `extIX` (`ExteriorTransfer`):

* `midR₁ τ < midR₂ τ`: cut radii in the **middle** of the collar
  (`log midRᵢ = (3s₁ + 2s₄)/5, (2s₁ + 3s₄)/5`, `s₁ = log 4|τ|`, `s₄ = log ¼`), where the IMS cutoff
  `b ≡ 1` (`nsB_eventually_one`), so `χ_out u` vanishes on the closed annulus
  `midR₁ ≤ |z| ≤ midR₂`;
* **`annRestr_χo_eq_zero`**: the annulus part of `χ_out u` (NS splitting at the middle radii) is
  `0` for every `u` of the completed graph;
* **`fibreExteriorGap_of_cappedGap`**: if the matched capped base form at **one** cap length `L`
  with `√2 capRadius L < midR₂ τ`, `√2 capRadius L < |τ|/midR₁ τ` has a gap `δ`, then the exterior
  gap `δ ‖ι χ_out u‖² ≤ q(χ_out u)` holds for the fibre form with any trace map
  (transplant `ExteriorGap.KerClosedSplitting.gap_of_transplant` through `extIX` at the middle radii);
* **`fibreForm_uniformGap_of_cappedGap`**: if the matched capped bases have a gap `δ > 0`
  **uniform in the cap length** (`CappedUniformGap`), the fibre forms satisfy
  `UniformFormBounds … (min (1/16) δ / 2) 1 Γ` for all small `τ`, with one `Γ`.

Only the `L`-uniform capped gap remains (`ExteriorGapCapped`).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real Manifold ContDiff Topology
open Set Filter
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.ExteriorGap

open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.Convergence
open ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.Gluing.KerForm
open ArithCoh.Jorgenson.Gluing.UniformGap ArithCoh.Jorgenson.Gluing.DirichletConcrete
open ArithCoh.Jorgenson.Gluing.CappedSplit ArithCoh.Jorgenson.Gluing.ExteriorTransfer
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Gluing.NeckTrace

/-! ### The form and the mass do not depend on the trace map -/

section Indep

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}
  (P : ComplexFibreFiniteFramePartition 𝔛) (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
  {B₁ B₂ : Type*} [NormedAddCommGroup B₁] [InnerProductSpace ℝ B₁] [CompleteSpace B₁]
  [NormedAddCommGroup B₂] [InnerProductSpace ℝ B₂] [CompleteSpace B₂]
  (γ₁ : Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H) →L[ℝ] B₁) (h₁ : Function.Surjective γ₁)
  (γ₂ : Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H) →L[ℝ] B₂) (h₂ : Function.Surjective γ₂)

theorem atlasClosedForm_q_indep :
    (atlasClosedForm 𝔛 P A H γ₁ h₁).q = (atlasClosedForm 𝔛 P A H γ₂ h₂).q := rfl

theorem atlasClosedForm_ι_indep :
    (atlasClosedForm 𝔛 P A H γ₁ h₁).ι = (atlasClosedForm 𝔛 P A H γ₂ h₂).ι := rfl

/-- A gap does not depend on the trace map. -/
theorem atlasClosedForm_gap_indep {δ : ℝ}
    (h : ∀ v, δ * ‖(atlasClosedForm 𝔛 P A H γ₁ h₁).ι v‖ ^ 2 ≤ (atlasClosedForm 𝔛 P A H γ₁ h₁).q v v)
    (v) : δ * ‖(atlasClosedForm 𝔛 P A H γ₂ h₂).ι v‖ ^ 2 ≤ (atlasClosedForm 𝔛 P A H γ₂ h₂).q v v := by
  rw [← atlasClosedForm_q_indep P A H γ₁ h₁ γ₂ h₂, ← atlasClosedForm_ι_indep P A H γ₁ h₁ γ₂ h₂]
  exact h v

end Indep

/-! ### The middle radii -/

/-- The first middle radius, `log midR₁ = (3 s₁ + 2 s₄)/5`. -/
def midR₁ (τ : Parameter) : ℝ := Real.exp ((3 * nsS₁ τ + 2 * nsS₄) / 5)

/-- The second middle radius, `log midR₂ = (2 s₁ + 3 s₄)/5`. -/
def midR₂ (τ : Parameter) : ℝ := Real.exp ((2 * nsS₁ τ + 3 * nsS₄) / 5)

theorem midR₁_pos (τ : Parameter) : 0 < midR₁ τ := Real.exp_pos _

theorem exp_nsS₁ (τ : Parameter) : Real.exp (nsS₁ τ) = 4 * ‖τ.value‖ := by
  have ht : 0 < ‖τ.value‖ := norm_pos_iff.mpr τ.nonzero
  rw [nsS₁, Real.exp_log (by positivity)]

theorem exp_nsS₄ : Real.exp nsS₄ = 1 / 4 := by
  rw [nsS₄, Real.exp_log (by norm_num)]

theorem midR_h₁ (τ : Parameter) : 4 * ‖τ.value‖ < midR₁ τ := by
  have := nsS₁_lt τ
  rw [← exp_nsS₁, midR₁]
  exact Real.exp_lt_exp.2 (by linarith)

theorem midR_h₁₂ (τ : Parameter) : midR₁ τ < midR₂ τ := by
  have := nsS₁_lt τ
  exact Real.exp_lt_exp.2 (by linarith)

theorem midR_h₂ (τ : Parameter) : midR₂ τ < 1 / 4 := by
  have := nsS₁_lt τ
  rw [← exp_nsS₄, midR₂]
  exact Real.exp_lt_exp.2 (by linarith)

/-- **The IMS cutoff `b` is `≡ 1` near the closed middle annulus.** -/
theorem nsB_eventually_one (τ : Parameter) {z : ℂ}
    (hz : z ∈ closedAnnRegion (midR₁ τ) (midR₂ τ)) :
    (logCutB (nsS₁ τ) nsS₄ : ℂ → ℝ) =ᶠ[𝓝 z] fun _ => 1 := by
  have hlt := nsS₁_lt τ
  set s₁ := nsS₁ τ
  set s₄ := nsS₄
  set d := (s₄ - s₁) / 3 with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  have hz0 : 0 < ‖z‖ := (midR₁_pos τ).trans_le hz.1
  have hz1 : (3 * s₁ + 2 * s₄) / 5 ≤ Real.log ‖z‖ := by
    rw [Real.le_log_iff_exp_le hz0]; exact hz.1
  have hz2 : Real.log ‖z‖ ≤ (2 * s₁ + 3 * s₄) / 5 := by
    rw [Real.log_le_iff_le_exp hz0]; exact hz.2
  have hc : ContinuousAt (fun w : ℂ => Real.log ‖w‖) z :=
    (Real.continuousAt_log hz0.ne').comp continuous_norm.continuousAt
  have hmem : Real.log ‖z‖ ∈ Ioo (s₁ + d) (s₄ - d) := ⟨by rw [hd]; linarith, by rw [hd]; linarith⟩
  filter_upwards [hc.preimage_mem_nhds (Ioo_mem_nhds hmem.1 hmem.2)] with w hw
  obtain ⟨hw1, hw2⟩ := hw
  have e1 : 1 ≤ (Real.log ‖w‖ - s₁) / ((s₄ - s₁) / 3) := by
    rw [← hd, le_div_iff₀ hd0]; linarith
  have e2 : 1 ≤ (s₄ - Real.log ‖w‖) / ((s₄ - s₁) / 3) := by
    rw [← hd, le_div_iff₀ hd0]; linarith
  have hφ : logPhi s₁ s₄ w = 1 := by
    rw [logPhi, logProfile, Real.smoothTransition.one_of_one_le e1,
      Real.smoothTransition.one_of_one_le e2, one_mul]
  rw [logCutB, hφ, mul_one, Real.cos_pi_div_two, sub_zero]

/-! ### The exterior piece vanishes on the middle annulus -/

section Fibre

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (A : AtlasMetric (baseMetricChart (X := X)))
variable (Pt : ComplexFibreFiniteFramePartition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts))

set_option maxHeartbeats 1000000 in
/-- The IMS exterior section `(1 − b) f` and its `∂̄` vanish on the closed middle annulus. -/
theorem imsOs_vanish (f : ComplexFibreLineEnergySection
      (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
      (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A))
    (z : ℂ) (hz : z ∈ closedAnnRegion (midR₁ τ) (midR₂ τ)) :
    complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _
        ((nsCutoffs B τ S P e₁ e₂ he₁ he₂ hcharts A).imsOs Pt
          (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) f)) (Sum.inr ()) z = 0 ∧
    complexFibreOriginalLineDbarCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _
        ((nsCutoffs B τ S P e₁ e₂ he₁ he₂ hcharts A).imsOs Pt
          (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) f)) (Sum.inr ()) z = 0 := by
  have hev := nsB_eventually_one τ hz
  have hb1 : logCutB (nsS₁ τ) nsS₄ z = 1 := hev.self_of_nhds
  have hcol : z ∈ collarSet τ := by
    refine ⟨(midR_h₁ τ).le.trans hz.1, hz.2.trans ((midR_h₂ τ).le)⟩
  have htar := collarSet_sub_target B τ S P e₁ e₂ he₁ he₂ hcharts hcol
  rw [IMSCutoffs.equiv_imsOs]
  refine ⟨?_, ?_⟩
  · rw [coeff_sub', coeff_cutSec_self]
    change _ - ((logCutB (nsS₁ τ) nsS₄ z : ℝ) : ℂ) * _ = 0
    rw [hb1]; simp
  · rw [dbarCoeff_sub', dbarCoeff_cutSec_self _ _ _ _ htar hev, sub_self]

set_option maxHeartbeats 2000000 in
/-- **The annulus part of `χ_out u` at the middle radii is zero**, for every `u`. -/
theorem annRestr_χo_eq_zero (u : Realify (complexFibreIntegratedGlobalGraph
      (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
      (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A))) :
    annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (midR_h₁ τ) (midR_h₁₂ τ) (midR_h₂ τ)
      ((nsCutoffs B τ S P e₁ e₂ he₁ he₂ hcharts A).χo Pt
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) u) = 0 := by
  refine (IMSCutoffs.realify_denseRange Pt (A := flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
    (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)).induction_on u
    (isClosed_eq ((annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (midR_h₁ τ) (midR_h₁₂ τ)
      (midR_h₂ τ)).continuous.comp ((nsCutoffs B τ S P e₁ e₂ he₁ he₂ hcharts A).χo Pt
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)).continuous) continuous_const)
    fun f => ?_
  rw [IMSCutoffs.χo_up]
  exact annRestr_eq_zero_of_vanish B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (midR_h₁ τ) (midR_h₁₂ τ)
    (midR_h₂ τ) _ (imsOs_vanish B τ S P e₁ e₂ he₁ he₂ hcharts A Pt f)

end Fibre

/-! ### The transplant -/

/-- There is a cap length `L ≥ L₀` matched to the middle radii. -/
theorem exists_matched_L (τ : Parameter) (L₀ : ℝ) :
    ∃ L : ℝ, L₀ ≤ L ∧ Real.sqrt 2 * capRadius L < midR₂ τ ∧
      Real.sqrt 2 * capRadius L < ‖τ.value‖ / midR₁ τ := by
  have ht : 0 < ‖τ.value‖ := norm_pos_iff.mpr τ.nonzero
  set c := min (midR₂ τ) (‖τ.value‖ / midR₁ τ)
  have hc : 0 < c := lt_min ((midR₁_pos τ).trans (midR_h₁₂ τ)) (div_pos ht (midR₁_pos τ))
  have hlim : Tendsto (fun L : ℝ => Real.sqrt 2 * capRadius L) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℝ => Real.exp (-L / 2)) atTop (𝓝 0) := by
      have : Tendsto (fun L : ℝ => -L / 2) atTop atBot := by
        have h2 : Tendsto (fun L : ℝ => -(L / 2)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (by norm_num))
        simpa only [neg_div] using h2
      exact Real.tendsto_exp_atBot.comp this
    have := (h1.div_const 4).const_mul (Real.sqrt 2)
    simpa [capRadius] using this
  obtain ⟨L, hL, hL₀⟩ := ((hlim.eventually (gt_mem_nhds hc)).and (eventually_ge_atTop L₀)).exists
  exact ⟨L, hL₀, hL.trans_le (min_le_left _ _), hL.trans_le (min_le_right _ _)⟩

section Transplant

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (Pt : ComplexFibreFiniteFramePartition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts))
  (Pc : ComplexFibreFiniteFramePartition (spinLineAtlas P))
  {Bd : Type*} [NormedAddCommGroup Bd] [InnerProductSpace ℝ Bd] [CompleteSpace Bd]
  (γ : Realify (complexFibreIntegratedGlobalGraph (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
    Pt (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
    (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)) →L[ℝ] Bd)
  (hγ : Function.Surjective γ)

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The fibre exterior gap from a gap of one matched capped base.** -/
theorem fibreExteriorGap_of_cappedGap {δ : ℝ} (L : ℝ)
    (k₁ : Real.sqrt 2 * capRadius L < midR₂ τ)
    (k₂ : Real.sqrt 2 * capRadius L < ‖τ.value‖ / midR₁ τ)
    (hcap : ∀ v, δ * ‖(matchedCapForm B S hcharts A e₁ e₂ he₁ he₂ P L k₁ (midR_h₂ τ) k₂
        (second_radius_lt (midR_h₁ τ) (midR_h₁₂ τ) (midR_h₂ τ)) Pc).ι v‖ ^ 2 ≤
      (matchedCapForm B S hcharts A e₁ e₂ he₁ he₂ P L k₁ (midR_h₂ τ) k₂
        (second_radius_lt (midR_h₁ τ) (midR_h₁₂ τ) (midR_h₂ τ)) Pc).q v v)
    (u) :
    δ * ‖(atlasClosedForm _ Pt (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) γ hγ).ι
        ((nsCutoffs B τ S P e₁ e₂ he₁ he₂ hcharts A).χo Pt
          (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) u)‖ ^ 2 ≤
      (atlasClosedForm _ Pt (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) γ hγ).q
        ((nsCutoffs B τ S P e₁ e₂ he₁ he₂ hcharts A).χo Pt
          (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) u)
        ((nsCutoffs B τ S P e₁ e₂ he₁ he₂ hcharts A).χo Pt
          (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) u) := by
  set N := nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (midR_h₁ τ) (midR_h₁₂ τ) (midR_h₂ τ)
  set C := matchedCapForm B S hcharts A e₁ e₂ he₁ he₂ P L k₁ (midR_h₂ τ) k₂
    (second_radius_lt (midR_h₁ τ) (midR_h₁₂ τ) (midR_h₂ τ)) Pc
  set w := (nsCutoffs B τ S P e₁ e₂ he₁ he₂ hcharts A).χo Pt
    (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) u
  have X := nsKerSplitting B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (midR_h₁ τ) (midR_h₁₂ τ) (midR_h₂ τ)
  have hgapC : ∀ v, δ * (KerClosedForm.ofClosedForm C).m v v ≤ (KerClosedForm.ofClosedForm C).q v v :=
    fun v => by
      rw [KerClosedForm.ofClosedForm_m_apply, real_inner_self_eq_norm_sq]
      exact hcap v
  have h := KerClosedSplitting.gap_of_transplant
    (nsKerSplitting B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (midR_h₁ τ) (midR_h₁₂ τ) (midR_h₂ τ))
    (matchedCapSplitting' B S hcharts A e₁ e₂ he₁ he₂ P L k₁ (midR_h₂ τ) k₂
      (second_radius_lt (midR_h₁ τ) (midR_h₁₂ τ) (midR_h₂ τ)) Pc)
    (extIX B S P e₁ e₂ he₁ he₂ hcharts A Pt Pc (midR_h₁ τ) (midR_h₁₂ τ) (midR_h₂ τ) L k₁ k₂)
    hgapC (u := w) (annRestr_χo_eq_zero B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)
  rw [KerClosedForm.ofClosedForm_m_apply, real_inner_self_eq_norm_sq] at h
  have hq : N.q = (atlasClosedForm _ Pt (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) γ hγ).q :=
    atlasClosedForm_q_indep _ _ _ _ _ _ _
  have hι : N.ι = (atlasClosedForm _ Pt (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) γ hγ).ι :=
    atlasClosedForm_ι_indep _ _ _ _ _ _ _
  rw [← hq, ← hι]
  exact h

end Transplant

/-! ### The uniform fibre gap from an `L`-uniform capped gap -/

section Uniform

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (P : SpinAtlas S) (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (Pc : ComplexFibreFiniteFramePartition (spinLineAtlas P))

/-- **The `L`-uniform gap of the matched capped bases**: one `δ` for every cap length `L ≥ L₀`
and every admissible pair of cut radii (the form and the mass do not depend on the radii,
`atlasClosedForm_gap_indep`). -/
def CappedUniformGap (δ L₀ : ℝ) : Prop :=
  ∀ (L : ℝ), L₀ ≤ L → ∀ (r₁ r₂ : ℝ) (k₁ : Real.sqrt 2 * capRadius L < r₁) (k₁' : r₁ < 1 / 4)
    (k₂ : Real.sqrt 2 * capRadius L < r₂) (k₂' : r₂ < 1 / 4) (v),
    δ * ‖(matchedCapForm B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc).ι v‖ ^ 2 ≤
      (matchedCapForm B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc).q v v

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The uniform fibre gap from the `L`-uniform capped gap.** For `δ > 0` with
`CappedUniformGap δ L₀`, there are `Γ` and `ρ > 0` such that every flat-neck NS fibre form with
`8|τ| ≤ ρ₁`, `|τ| < ρ` satisfies `UniformFormBounds … (min (1/16) δ / 2) 1 Γ`. -/
theorem fibreForm_uniformGap_of_cappedGap {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (h₁₂ : ρ₁ < ρ₂)
    (h₂ : ρ₂ < 1 / 4) {δ : ℝ} (hδ : 0 < δ)
    {L₀ : ℝ} (hcap : CappedUniformGap B S hcharts A P e₁ e₂ he₁ he₂ Pc δ L₀) :
    ∃ Γ ρ : ℝ, 0 < ρ ∧ ∀ (τ : Parameter) (h₁ : 4 * ‖τ.value‖ < ρ₁), 8 * ‖τ.value‖ ≤ ρ₁ →
      ‖τ.value‖ < ρ →
      UniformFormBounds (fibreForm B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂)
        (min (1 / 16) δ / 2) 1 Γ := by
  obtain ⟨Γ, ρ, hρ, H⟩ := fibreForm_uniformGap_of_exterior B S hcharts A P e₁ e₂ he₁ he₂ hρ₁ h₁₂ h₂ hδ
  refine ⟨Γ, ρ, hρ, fun τ h₁ h8 hτ => H τ h₁ h8 hτ fun u => ?_⟩
  obtain ⟨L, hL, k₁, k₂⟩ := exists_matched_L τ L₀
  exact fibreExteriorGap_of_cappedGap B τ S P e₁ e₂ he₁ he₂ hcharts A _ Pc _ _ L k₁ k₂
    (hcap L hL _ _ k₁ (midR_h₂ τ) k₂ (second_radius_lt (midR_h₁ τ) (midR_h₁₂ τ) (midR_h₂ τ))) u

end Uniform

end ArithCoh.Jorgenson.Gluing.ExteriorGap
