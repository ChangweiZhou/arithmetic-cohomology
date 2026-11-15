import RequestProject.FaltingsTalk.DiskChartSmooth

/-! # Faltings talk §3, M4b: the smooth test function `g_μ(x,·) − τ(z)` for the rotation step

For an embedded disk `z = ψ` at `x`, `0 < r` and `λ > 0`, let `τ = rotProfile r λ` (radial,
subharmonic, `τ = c − log|z|` near `0` with `c = log r − λC`, `τ = 0` for `|z| ≥ r`). Then
  `f = u_x − τ ∘ z`, with value `log‖dz‖_A(x) − c` at `x`,
is a globally smooth real function on `X_σ` (`diskTestScalar`): near `x` it is
`log|dslope(z ∘ z_x⁻¹)| + R_A(x,·) − c`. Off `x`, `LF_A f = −1/V − LF_A(τ ∘ z) ≥ −1/V`
(`diskTest_laplacian_sign`), by the off-pole germ equation and `faltingsLaplacian_rotProfile`.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter Metric
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.RelativeCanonical
open ArithCoh.Faltings.RiemannRochConstruction
open scoped Topology ContDiff Manifold

namespace ArithCoh.FaltingsTalk

variable {K : Type} [Field K] [NumberField K]
  {C : LCIProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve)}

local notation "C0" => C.toProjectiveFlatRelativeCurve
local notation "Pt" => ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

local instance diskGreenTestTopology : TopologicalSpace Pt := complexRationalPointTopology C0 σ
local instance diskGreenTestT2 : T2Space Pt := complexRationalPoint_t2Space C0 σ

/-- `τ ∘ z` on `X_σ`, extended by `0` off the disk. -/
def diskTau {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) (r lam : ℝ) (q : Pt) : ℝ := by
  classical
  exact if q ∈ ψ.chart.source then rotProfile r lam (ψ.chart q) else 0

/-- The constant `c = log r − λ C` of `τ = c − log|z|` near the centre. -/
def diskTauConst (r lam : ℝ) : ℝ := Real.log r - lam * rotRampC

open Classical in
/-- The test function `u_x − τ ∘ z`, with its smooth value at `x`. -/
def diskTestFun (P : ComplexFibreFiniteFramePartition C0 σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C0 σ hSmooth O) (hConnected : PreconnectedSpace Pt)
    {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) (r lam : ℝ) (q : Pt) : ℂ :=
  if q = x then ((diskLogNorm P A hConnected ψ - diskTauConst r lam : ℝ) : ℂ) else
    complexFibreNormalizedLogPotential C0 σ hSmooth P A hConnected x q - (diskTau ψ r lam q : ℂ)

theorem disk_chart_ne_zero {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) {q : Pt}
    (hq : q ∈ ψ.chart.source) (hqx : q ≠ x) : ψ.chart q ≠ 0 := fun h =>
  hqx (ψ.chart.injOn hq ψ.mem_source (h.trans ψ.center.symm))

/-- `τ ∘ z` vanishes off the compact `z⁻¹(|z| ≤ r)`. -/
theorem diskTau_eventually_zero {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) {r lam : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hlam : 0 < lam) {p : Pt} (hp : p ∉ ψ.chart.source) :
    ∀ᶠ q in 𝓝 p, diskTau ψ r lam q = 0 ∧ q ≠ x := by
  set Kc := ψ.chart.symm '' closedBall (0 : ℂ) r
  have hsub : closedBall (0 : ℂ) r ⊆ ψ.chart.target := by
    rw [ψ.target_eq]; exact closedBall_subset_ball hr1
  have hK : IsClosed Kc :=
    ((isCompact_closedBall 0 r).image_of_continuousOn
      (ψ.chart.continuousOn_symm.mono hsub)).isClosed
  have hpK : p ∉ Kc := fun ⟨u, hu, he⟩ => hp (he ▸ ψ.chart.map_target (hsub hu))
  filter_upwards [hK.isOpen_compl.mem_nhds hpK] with q hq
  refine ⟨?_, fun h => hq ⟨0, mem_closedBall_self hr0.le, by rw [h, ← ψ.center,
    ψ.chart.left_inv ψ.mem_source]⟩⟩
  unfold diskTau
  split_ifs with hqs
  · refine rotProfile_eq_zero hr0 hlam (le_of_lt (not_le.mp fun h => hq ⟨ψ.chart q, ?_, ?_⟩))
    · exact mem_closedBall_zero_iff.mpr h
    · exact ψ.chart.left_inv hqs
  · rfl

theorem rotProfileC_contDiffAt {r lam : ℝ} {w : ℂ} (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ (fun v : ℂ => (rotProfile r lam v : ℂ)) w := by
  have hn : ContDiffAt ℝ ∞ (fun v : ℂ => ‖v‖) w := contDiffAt_norm ℝ hw
  have hl : ContDiffAt ℝ ∞ (fun v : ℂ => Real.log ‖v‖) w :=
    (Real.contDiffAt_log.mpr (norm_ne_zero_iff.mpr hw)).comp w hn
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp w
    ((rotPhi_contDiff lam).contDiffAt.comp w (contDiffAt_const.sub hl))

section Smooth

theorem regularPart_eq_re (P : ComplexFibreFiniteFramePartition C0 σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C0 σ hSmooth O) (hConnected : PreconnectedSpace Pt)
    (q : Pt) (y : Pt) :
    (complexFibreLogRegularPart C0 σ hSmooth P A hConnected q).val y =
      (((complexFibreLogRegularPart C0 σ hSmooth P A hConnected q).val y).re : ℂ) :=
  (Complex.conj_eq_iff_re.mp (complexFibreLogRegularPart_star C0 σ hSmooth P A hConnected q y)).symm

/-- Near the centre, the test function is `log|dslope k a ∘ z_x| + R_A(x,·) − c`. -/
theorem diskTestFun_near_center (P : ComplexFibreFiniteFramePartition C0 σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C0 σ hSmooth O) (hConnected : PreconnectedSpace Pt)
    {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) {r lam : ℝ}
    (hr0 : 0 < r) (hlam : 0 < lam) :
    diskTestFun P A hConnected ψ r lam =ᶠ[𝓝 x] fun q =>
      (Real.log ‖dslope ((arakelovOmegaChart C σ hSmooth x).symm.trans ψ.chart)
          (arakelovOmegaChart C σ hSmooth x x) (arakelovOmegaChart C σ hSmooth x q)‖ : ℂ) +
        (complexFibreLogRegularPart C0 σ hSmooth P A hConnected x).val q -
          (diskTauConst r lam : ℂ) := by
  classical
  set φ := arakelovOmegaChart C σ hSmooth x
  set k : ℂ → ℂ := ⇑(φ.symm.trans ψ.chart)
  set a := φ x
  set R := complexFibreLogRegularPart C0 σ hSmooth P A hConnected x
  have hpx : x ∈ φ.source := frameChart_mem_source (hSmooth := hSmooth) x
  have hu := (φ.continuousAt hpx).eventually
    (complexFibreNormalizedLogPotential_add_log_eventuallyEq C0 σ hSmooth P A hConnected x)
  have hψ0 : ∀ᶠ q in 𝓝 x, ‖ψ.chart q‖ ≤ r * Real.exp (-lam) := by
    have h := (ψ.chart.continuousAt ψ.mem_source).eventually
      (closedBall_mem_nhds (ψ.chart x) (by positivity : (0 : ℝ) < r * Real.exp (-lam)))
    filter_upwards [h] with q hq
    rwa [ψ.center, dist_zero_right] at hq
  have hka : k a = 0 := by
    change ψ.chart (φ.symm (φ x)) = 0
    rw [φ.left_inv hpx, ψ.center]
  filter_upwards [hu, hψ0, φ.open_source.mem_nhds hpx, ψ.chart.open_source.mem_nhds ψ.mem_source]
    with q hq hqn hqφ hqψ
  by_cases hqx : q = x
  · subst hqx
    have hds : dslope k a (φ q) = diskDeriv ψ := dslope_same k a
    simp only [diskTestFun, if_pos rfl]
    rw [hds, regularPart_eq_re P A hConnected q q, diskLogNorm]
    push_cast
    ring
  · have hne := disk_chart_ne_zero ψ hqψ hqx
    simp only [diskTestFun, if_neg hqx, diskTau, if_pos hqψ,
      rotProfile_near_zero hr0 hlam hne hqn]
    rw [φ.left_inv hqφ] at hq
    have hkq : k (φ q) = ψ.chart q := by
      change ψ.chart (φ.symm (φ q)) = _; rw [φ.left_inv hqφ]
    have hsl := sub_smul_dslope k a (φ q)
    rw [hka, sub_zero, hkq, smul_eq_mul] at hsl
    have hn1 : φ q - a ≠ 0 := fun h => hne (by rw [← hsl, h, zero_mul])
    have hn2 : dslope k a (φ q) ≠ 0 := fun h => hne (by rw [← hsl, h, mul_zero])
    have hlog : Real.log ‖ψ.chart q‖ = Real.log ‖φ q - a‖ + Real.log ‖dslope k a (φ q)‖ := by
      rw [← hsl, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hn1) (norm_ne_zero_iff.mpr hn2)]
    have hu' : complexFibreNormalizedLogPotential C0 σ hSmooth P A hConnected x q =
        R.val q - (Real.log ‖φ q - a‖ : ℂ) := by
      have hpole : complexFibreCutoffLogChartPole C0 σ hSmooth x = a := rfl
      rw [← hq]; simp [chartLogNormAt, chartLogNorm, hpole]
    rw [hu', hlog, diskTauConst]
    push_cast
    ring

/-- **The test function is globally smooth.** -/
theorem diskTestFun_contMDiff (P : ComplexFibreFiniteFramePartition C0 σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C0 σ hSmooth O) (hConnected : PreconnectedSpace Pt)
    {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) {r lam : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hlam : 0 < lam) :
    letI := complexFibreChartedSpace C0 σ hSmooth
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (diskTestFun P A hConnected ψ r lam) := by
  classical
  letI := complexFibreChartedSpace C0 σ hSmooth
  intro p
  by_cases hpx : p = x
  · subst hpx
    set φ := arakelovOmegaChart C σ hSmooth p
    set k : ℂ → ℂ := ⇑(φ.symm.trans ψ.chart)
    have hk : AnalyticAt ℂ k (φ p) := ψ.holo_from _ _ (diskTransition_mem ψ)
    have hS : {z | AnalyticAt ℂ k z} ∈ 𝓝 (φ p) := hk.eventually_analyticAt
    have hd : DifferentiableOn ℂ (dslope k (φ p)) {z | AnalyticAt ℂ k z} :=
      (Complex.differentiableOn_dslope hS).mpr fun z hz => hz.differentiableAt.differentiableWithinAt
    have han : ContDiffAt ℝ ∞ (dslope k (φ p)) (φ p) :=
      ((hd.analyticAt hS).contDiffAt (n := ∞)).restrict_scalars ℝ
    have hne : dslope k (φ p) (φ p) ≠ 0 := by rw [dslope_same]; exact diskDeriv_ne_zero ψ
    have hh : ContDiffAt ℝ ∞ (fun z => (Real.log ‖dslope k (φ p) z‖ : ℂ) -
        (diskTauConst r lam : ℂ)) (φ p) :=
      (Complex.ofRealCLM.contDiff.contDiffAt.comp (φ p) ((Real.contDiffAt_log.mpr
        (norm_ne_zero_iff.mpr hne)).comp (φ p) ((contDiffAt_norm ℝ hne).comp (φ p) han))).sub
          contDiffAt_const
    have h1 := contMDiffAt_comp_globalChart (hSmooth := hSmooth)
      (fun q => (Real.log ‖dslope k (φ p) (φ q)‖ : ℂ) - (diskTauConst r lam : ℂ)) _ hh
      (Eventually.of_forall fun q => rfl)
    refine ((h1.add ((complexFibreLogRegularPart C0 σ hSmooth P A hConnected p).property
      p)).congr_of_eventuallyEq ?_)
    filter_upwards [diskTestFun_near_center P A hConnected ψ hr0 hlam] with q hq
    rw [hq]; simp only [Pi.add_apply]; ring
  · have hu := complexFibreNormalizedLogPotential_contMDiffAt_of_ne C0 σ hSmooth P A hConnected
      x p hpx
    by_cases hps : p ∈ ψ.chart.source
    · have h2 := contMDiffAt_comp_disk ψ (fun q => (rotProfile r lam (ψ.chart q) : ℂ))
        (fun w => (rotProfile r lam w : ℂ)) hps
        (rotProfileC_contDiffAt (disk_chart_ne_zero ψ hps hpx)) (Eventually.of_forall fun _ => rfl)
      refine (hu.sub h2).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hpx, ψ.chart.open_source.mem_nhds hps]
        with q hqx hqs
      have hqx' : q ≠ x := hqx
      simp only [diskTestFun, if_neg hqx', diskTau, if_pos hqs, Pi.sub_apply]
    · refine hu.congr_of_eventuallyEq ?_
      filter_upwards [diskTau_eventually_zero ψ hr0 hr1 hlam hps] with q hq
      simp only [diskTestFun, if_neg hq.2, hq.1, Complex.ofReal_zero, sub_zero]

/-- The test function as an element of the repo's smooth scalars. -/
def diskTestScalar (P : ComplexFibreFiniteFramePartition C0 σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C0 σ hSmooth O) (hConnected : PreconnectedSpace Pt)
    {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) {r lam : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hlam : 0 < lam) : complexFibreSmoothScalarSubmodule C0 σ hSmooth :=
  ⟨diskTestFun P A hConnected ψ r lam, diskTestFun_contMDiff P A hConnected ψ hr0 hr1 hlam⟩

theorem diskTestFun_im (P : ComplexFibreFiniteFramePartition C0 σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C0 σ hSmooth O) (hConnected : PreconnectedSpace Pt)
    {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) (r lam : ℝ) (q : Pt) :
    (diskTestFun P A hConnected ψ r lam q).im = 0 := by
  classical
  unfold diskTestFun
  split_ifs
  · exact Complex.ofReal_im _
  · rw [Complex.sub_im, complexFibreNormalizedLogPotential_im, Complex.ofReal_im, sub_zero]

end Smooth

end ArithCoh.FaltingsTalk
