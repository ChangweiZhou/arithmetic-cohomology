module

public import RequestProject.Jorgenson.Gluing.UniformGapIMSGraph
public import RequestProject.Jorgenson.Gluing.UniformGapIMSCutoff
public import RequestProject.Jorgenson.Gluing.UniformGapFibre

/-!
# The IMS localization of the flat-neck NS fibre (T6, (i), R1 assembled)

On the neck chart of the flat-neck NS fibre, with `s₁ = log(4|τ|)`, `s₄ = log ¼` (the collar
`{4|τ| ≤ |z| ≤ ¼}` = `collarSet τ`, flat metric `|dz|²/|z|²`, length `ℓ = log(1/(16|τ|))`):

* `nsCutoffs τ`: the `IMSCutoffs` `a = sin(πφ/2)`, `b = 1 − cos(πφ/2)` (`φ` the logarithmic
  plateau of `UniformGapIMSCutoff`), region `R = collarSet τ`, error
  `ε(τ) = logCutEps s₁ s₄ = 18π² M² / ℓ²` (`logCutEps_eq`);
* `χ_out = (nsCutoffs τ).χo`, `χ_neck = (nsCutoffs τ).χn` on the completed graph;
* **`nsChiN_mem_closure_neckSet`**: `χ_neck u ∈ closure neckSet` for every `u`;
* **`fibreIMS_holds`**: `FibreIMS … δ ε(τ)` for every `δ` with an exterior gap
  `δ‖ι χ_out u‖² ≤ q(χ_out u)` (R2, the remaining input);
* **`nsLogCutEps_le`**: `ε(τ) ≤ η` as soon as `|τ| < e^{-L}/16`, `L² ≥ 18π²M²/η`
  (so `ε_m → 0` along any `τ_m → 0`);
* **`fibreForm_uniformGap_of_exterior`**: with a uniform exterior gap `δe > 0`, for all small `τ`
  the fibre forms satisfy `UniformFormBounds … (min (1/16) δe / 2) 1 Γ` with one `Γ`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real Manifold ContDiff Topology Distributions
open Set Filter
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.UniformGap

open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.Convergence
open ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Gluing.NeckTrace

/-! ### The collar parameters -/

/-- `s₁ = log (4|τ|)`. -/
def nsS₁ (τ : Parameter) : ℝ := Real.log (4 * ‖τ.value‖)

/-- `s₄ = log ¼`. -/
def nsS₄ : ℝ := Real.log (1 / 4)

theorem nsS₄_neg : nsS₄ < 0 := Real.log_neg (by norm_num) (by norm_num)

theorem nsS₁_lt (τ : Parameter) : nsS₁ τ < nsS₄ := by
  have ht : 0 < ‖τ.value‖ := norm_pos_iff.mpr τ.nonzero
  have := τ.small
  exact Real.log_lt_log (by positivity) (by linarith)

theorem logAnn_ns (τ : Parameter) : logAnn (nsS₁ τ) nsS₄ = collarSet τ := by
  have ht : 0 < ‖τ.value‖ := norm_pos_iff.mpr τ.nonzero
  ext z
  simp only [logAnn, nsS₁, nsS₄, collarSet, mem_setOf_eq,
    Real.exp_log (by positivity : (0 : ℝ) < 4 * ‖τ.value‖),
    Real.exp_log (by norm_num : (0 : ℝ) < 1 / 4)]

/-- The IMS error of the fibre cutoffs. -/
def nsEps (τ : Parameter) : ℝ := logCutEps (nsS₁ τ) nsS₄

theorem logCutEps_eq (s₁ s₄ : ℝ) (h : s₁ < s₄) :
    logCutEps s₁ s₄ = 18 * π ^ 2 * tBound ^ 2 / (s₄ - s₁) ^ 2 := by
  have : s₄ - s₁ ≠ 0 := by linarith
  unfold logCutEps; field_simp; ring

theorem logCutEps_le {s₁ s₄ L : ℝ} (hL : 0 < L) (hs : L ≤ s₄ - s₁) :
    logCutEps s₁ s₄ ≤ 18 * π ^ 2 * tBound ^ 2 / L ^ 2 := by
  rw [logCutEps_eq s₁ s₄ (by linarith)]
  gcongr

/-- **`ε(τ) → 0`**: for every `η > 0` there is `ρ > 0` with `ε(τ) ≤ η` whenever `|τ| < ρ`. -/
theorem nsLogCutEps_le {η : ℝ} (hη : 0 < η) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ τ : Parameter, ‖τ.value‖ < ρ → nsEps τ ≤ η := by
  set c := 18 * π ^ 2 * tBound ^ 2
  have hc : 0 ≤ c := by positivity
  set L := Real.sqrt (c / η) + 1
  have hL : 0 < L := by positivity
  refine ⟨Real.exp (-L) / 16, by positivity, fun τ hτ => ?_⟩
  have ht : 0 < ‖τ.value‖ := norm_pos_iff.mpr τ.nonzero
  have hs : L ≤ nsS₄ - nsS₁ τ := by
    have h16 : 16 * ‖τ.value‖ < Real.exp (-L) := by linarith
    have hlog : Real.log (16 * ‖τ.value‖) < -L := by
      rw [Real.log_lt_iff_lt_exp (by positivity)]; exact h16
    have e : nsS₄ - nsS₁ τ = -Real.log (16 * ‖τ.value‖) := by
      unfold nsS₄ nsS₁
      rw [← Real.log_div (by norm_num) (by positivity), ← Real.log_inv]
      congr 1; field_simp; ring
    rw [e]; linarith
  refine (logCutEps_le hL hs).trans ?_
  rw [div_le_iff₀ (by positivity)]
  have h1 : Real.sqrt (c / η) ^ 2 = c / η := Real.sq_sqrt (by positivity)
  have h2 : c ≤ η * Real.sqrt (c / η) ^ 2 := by rw [h1]; field_simp; rfl
  have h3 : Real.sqrt (c / η) ^ 2 ≤ L ^ 2 := by
    have := Real.sqrt_nonneg (c / η)
    nlinarith
  nlinarith

namespace IMSCutoffs

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}
  (P : ComplexFibreFiniteFramePartition 𝔛) {A : ComplexFibreSmoothAreaDensity 𝔛}
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛) {j : 𝔛.ι} {ε : ℝ} (C : IMSCutoffs A j ε)

/-- If `a f` lies in `T` for every smooth `f`, then `χ_neck u ∈ closure T` for every `u`. -/
theorem χn_mem_closure (T : Set (Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H)))
    (hT : ∀ f, Realify.up (complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H (C.imsNs P H f)) ∈ T)
    (u : Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H)) : C.χn P H u ∈ closure T := by
  refine (realify_denseRange P (A := A) H).induction_on u
    (isClosed_closure.preimage (C.χn P H).continuous) fun f => ?_
  rw [C.χn_up]
  exact subset_closure (hT f)

end IMSCutoffs

section Fibre

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (A : AtlasMetric (baseMetricChart (X := X)))

theorem collarSet_sub_target :
    collarSet τ ⊆ (complexFibreLineFrameChart
      (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) (Sum.inr ())).target :=
  fun _ hz => collar_mem_target B τ S P e₁ e₂ he₁ he₂ hcharts hz.1 hz.2

theorem tsupport_nsA_sub :
    tsupport (logCutA (nsS₁ τ) nsS₄) ⊆ collarSet τ :=
  (tsupport_logCutA_subset (nsS₁_lt τ) nsS₄_neg).trans (logAnn_ns τ).le

theorem tsupport_nsB_sub :
    tsupport (logCutB (nsS₁ τ) nsS₄) ⊆ collarSet τ :=
  (tsupport_logCutB_subset (nsS₁_lt τ) nsS₄_neg).trans (logAnn_ns τ).le

/-- **The IMS cutoffs of the flat-neck NS fibre.** -/
def nsCutoffs : IMSCutoffs (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A) (Sum.inr ())
    (nsEps τ) where
  a := chartCutoff (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) (Sum.inr ())
    (logCutA (nsS₁ τ) nsS₄) (contDiff_logCutA (nsS₁_lt τ) nsS₄_neg)
    (hasCompactSupport_logCutA (nsS₁_lt τ) nsS₄_neg)
    ((tsupport_nsA_sub τ).trans (collarSet_sub_target B τ S P e₁ e₂ he₁ he₂ hcharts))
  b := chartCutoff (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) (Sum.inr ())
    (logCutB (nsS₁ τ) nsS₄) (contDiff_logCutB (nsS₁_lt τ) nsS₄_neg)
    (hasCompactSupport_logCutB (nsS₁_lt τ) nsS₄_neg)
    ((tsupport_nsB_sub τ).trans (collarSet_sub_target B τ S P e₁ e₂ he₁ he₂ hcharts))
  R := collarSet τ
  compact := by rw [← logAnn_ns]; exact isCompact_logAnn
  sub := collarSet_sub_target B τ S P e₁ e₂ he₁ he₂ hcharts
  a_sub := tsupport_nsA_sub τ
  b_sub := tsupport_nsB_sub τ
  sum := logCut_sum _ _
  ε_nonneg := logCutEps_nonneg _ _
  bound := fun w hw => by
    have ht : 0 < ‖τ.value‖ := norm_pos_iff.mpr τ.nonzero
    have hw0 : w ≠ 0 := by
      intro h; have := hw.1; rw [h, norm_zero] at this; linarith
    rw [flatFibreSpinArea_collar B τ S P e₁ e₂ he₁ he₂ hcharts A hw.1 hw.2]
    exact logCut_bound (nsS₁_lt τ) hw0

variable (Pt : ComplexFibreFiniteFramePartition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts))

/-- The coefficients of `a f` vanish off the neck chart and off the collar. -/
theorem nsImsNs_mem_neckSet
    (f : ComplexFibreLineEnergySection (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
      (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)) :
    Realify.up (complexFibreIntegratedGlobalGraphOfSmooth _ Pt _ _
      ((nsCutoffs B τ S P e₁ e₂ he₁ he₂ hcharts A).imsNs Pt
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) f)) ∈
      neckSet B τ S P e₁ e₂ he₁ he₂ hcharts A Pt := by
  have hs := (nsCutoffs B τ S P e₁ e₂ he₁ he₂ hcharts A).imsNs_supp Pt
    (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) f
  have hself : regionPull (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) (Sum.inr ())
      (tsupport (nsCutoffs B τ S P e₁ e₂ he₁ he₂ hcharts A).a) (Sum.inr ()) ⊆ collarSet τ := by
    rw [regionPull_self (nsCutoffs B τ S P e₁ e₂ he₁ he₂ hcharts A).a.tsupport_subset]
    exact tsupport_nsA_sub τ
  refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
  · intro i z _ hsrc
    exact (hs i z fun hm => hsrc hm.1.2).2
  · intro z hz
    exact (hs _ z fun hm => hz (hself hm)).2
  · intro i z _ hsrc
    exact (hs i z fun hm => hsrc hm.1.2).1
  · intro z hz
    exact (hs _ z fun hm => hz (hself hm)).1

/-- **The neck piece lies in the closure of the collar-supported sections.** -/
theorem nsChiN_mem_closure_neckSet
    (u : Realify (complexFibreIntegratedGlobalGraph
      (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
      (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A))) :
    (nsCutoffs B τ S P e₁ e₂ he₁ he₂ hcharts A).χn Pt
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) u ∈
      closure (neckSet B τ S P e₁ e₂ he₁ he₂ hcharts A Pt) :=
  (nsCutoffs B τ S P e₁ e₂ he₁ he₂ hcharts A).χn_mem_closure Pt _ _
    (nsImsNs_mem_neckSet B τ S P e₁ e₂ he₁ he₂ hcharts A Pt) u

variable {Bd : Type*} [NormedAddCommGroup Bd] [InnerProductSpace ℝ Bd] [CompleteSpace Bd]
  (γ : Realify (complexFibreIntegratedGlobalGraph (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
    Pt (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
    (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)) →L[ℝ] Bd)
  (hγ : Function.Surjective γ)

/-- **R1 delivered: the fibre IMS data**, with error `ε(τ) = nsEps τ`, for every exterior gap
`δ` of `χ_out` (R2). -/
theorem fibreIMS_holds {δ : ℝ}
    (hext : ∀ u, δ * ‖(atlasClosedForm _ Pt (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) γ hγ).ι
        ((nsCutoffs B τ S P e₁ e₂ he₁ he₂ hcharts A).χo Pt
          (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) u)‖ ^ 2 ≤
      (atlasClosedForm _ Pt (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) γ hγ).q
        ((nsCutoffs B τ S P e₁ e₂ he₁ he₂ hcharts A).χo Pt
          (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) u)
        ((nsCutoffs B τ S P e₁ e₂ he₁ he₂ hcharts A).χo Pt
          (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) u)) :
    FibreIMS B τ S P e₁ e₂ he₁ he₂ hcharts A Pt γ hγ δ (nsEps τ) :=
  ⟨⟨_, _, (nsCutoffs B τ S P e₁ e₂ he₁ he₂ hcharts A).imsGraph_mass Pt _ γ hγ,
    (nsCutoffs B τ S P e₁ e₂ he₁ he₂ hcharts A).imsGraph_energy Pt _ γ hγ,
    nsChiN_mem_closure_neckSet B τ S P e₁ e₂ he₁ he₂ hcharts A Pt, hext⟩⟩

end Fibre

/-! ### The uniform fibre gap -/

section Assembly

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (P : SpinAtlas S) (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)

set_option maxHeartbeats 2000000 in
/-- **The uniform gap of the fibre forms from a uniform exterior gap.** For a uniform exterior gap
`δe > 0` of `χ_out` (R2), there are `Γ` and `ρ > 0` such that every fibre form with
`8|τ| ≤ ρ₁`, `|τ| < ρ` satisfies `UniformFormBounds … (min (1/16) δe / 2) 1 Γ`. -/
theorem fibreForm_uniformGap_of_exterior {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (h₁₂ : ρ₁ < ρ₂)
    (h₂ : ρ₂ < 1 / 4) {δe : ℝ} (hδe : 0 < δe) :
    ∃ Γ ρ : ℝ, 0 < ρ ∧ ∀ (τ : Parameter) (h₁ : 4 * ‖τ.value‖ < ρ₁), 8 * ‖τ.value‖ ≤ ρ₁ →
      ‖τ.value‖ < ρ →
      (∀ u, δe * ‖(atlasClosedForm _ (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts)
          (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
          (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
          (fibreForm B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂).γ
          (fibreForm B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂).surj).ι
          ((nsCutoffs B τ S P e₁ e₂ he₁ he₂ hcharts A).χo
            (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts)
            (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) u)‖ ^ 2 ≤
        (atlasClosedForm _ (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts)
          (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
          (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
          (fibreForm B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂).γ
          (fibreForm B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂).surj).q
          ((nsCutoffs B τ S P e₁ e₂ he₁ he₂ hcharts A).χo
            (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts)
            (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) u)
          ((nsCutoffs B τ S P e₁ e₂ he₁ he₂ hcharts A).χo
            (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts)
            (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) u)) →
      UniformFormBounds (fibreForm B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂)
        (min (1 / 16) δe / 2) 1 Γ := by
  have hm : 0 < min (1 / 16 : ℝ) δe := lt_min (by norm_num) hδe
  obtain ⟨Γ, hΓ⟩ := fibreForm_uniformFormBounds B S hcharts A P e₁ e₂ he₁ he₂ hρ₁ h₁₂ h₂ δe
    (min (1 / 16) δe / 2)
  obtain ⟨ρ, hρ, hε⟩ := nsLogCutEps_le (half_pos hm)
  refine ⟨Γ, ρ, hρ, fun τ h₁ h8 hτρ hext => ?_⟩
  have h := hΓ τ h₁ h8 le_rfl (hε τ hτρ)
    (fibreIMS_holds B τ S P e₁ e₂ he₁ he₂ hcharts A _ _ _ hext)
  have e : min (1 / 16 : ℝ) δe - min (1 / 16) δe / 2 = min (1 / 16) δe / 2 := by ring
  rwa [e] at h

end Assembly

end ArithCoh.Jorgenson.Gluing.UniformGap
