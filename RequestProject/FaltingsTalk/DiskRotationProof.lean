import RequestProject.FaltingsTalk.DiskGreenSign
import RequestProject.FaltingsTalk.DirichletEnergy
import RequestProject.FaltingsTalk.DiskBergmanProof

/-! # Faltings talk §3, M4b: proof of `DiskGreenRotationBound`

For the test function `f = g_x − τ ∘ z` (`DiskGreenTest`), with `τ = c − log|z|` near `x`:
* the weak Green identity gives `∫ g_x LF f dμ_A = f(x) − ⟨f⟩`;
* Dirichlet positivity gives `Re ∫ f LF f dμ_A ≥ 0`;
* `LF f + 1/V ≥ 0` and `τ ≥ 0` give `Re ∫ τ LF f dμ_A ≥ −∫ τ dμ`.
With `f = g_x − τ` a.e., `⟨f⟩ = −∫τ dμ` and `f(x) = log‖dz‖ − c`, this is
  `c − log‖dz‖(x) ≤ 2 ∫ τ dμ ≤ 2 ∫_{|z|<r} log(r/|z|) dμ`.
Here `c = log r − λC`, and `λ → 0` gives the rotation bound. No symmetry of `g`, Riesz formula
or singular energy is used: the arc measure is replaced by the smooth `Δτ/2π ≥ 0`.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter Metric
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.RelativeCanonical
open ArithCoh.Faltings.RiemannRochConstruction
open scoped Topology ENNReal

namespace ArithCoh.FaltingsTalk

variable {K : Type} [Field K] [NumberField K]
  {C : LCIProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve)}

local notation "C0" => C.toProjectiveFlatRelativeCurve
local notation "Pt" => ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

local instance diskRotTopology : TopologicalSpace Pt := complexRationalPointTopology C0 σ
local instance diskRotT2 : T2Space Pt := complexRationalPoint_t2Space C0 σ
local instance diskRotMeasurable : MeasurableSpace Pt := borel Pt
local instance diskRotBorel : BorelSpace Pt := ⟨rfl⟩

theorem diskTau_le_weight {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) {r lam : ℝ}
    (hr0 : 0 < r) (hlam : 0 < lam) {q : Pt} (hqx : q ≠ x) :
    ENNReal.ofReal (diskTau ψ r lam q) ≤ diskLogWeight ψ r q := by
  classical
  unfold diskTau diskLogWeight
  by_cases hqs : q ∈ ψ.chart.source
  · rw [if_pos hqs]
    by_cases hr : ‖ψ.chart q‖ < r
    · rw [indicator_of_mem (show q ∈ ψ.chart.source ∩ {q | ‖ψ.chart q‖ < r} from ⟨hqs, hr⟩)]
      exact ENNReal.ofReal_le_ofReal (rotProfile_le hr0 hlam (disk_chart_ne_zero ψ hqs hqx) hr)
    · rw [rotProfile_eq_zero hr0 hlam (not_lt.mp hr), ENNReal.ofReal_zero]; exact zero_le _
  · rw [if_neg hqs, ENNReal.ofReal_zero]; exact zero_le _

/-- The rotation bound with the constant `c = log r − λC`. -/
theorem diskRotation_lam (P : ComplexFibreFiniteFramePartition C0 σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C0 σ hSmooth O) (hConnected : PreconnectedSpace Pt)
    {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) {r lam : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hlam : 0 < lam) :
    ENNReal.ofReal (diskTauConst r lam - diskLogNorm P A hConnected ψ) ≤
      2 * diskLogIntegral P A ψ r := by
  classical
  set μ := complexFibreGlobalAreaMeasure C0 σ hSmooth O P A
  haveI := complexFibreGlobalAreaMeasure_isFiniteMeasure C0 σ hSmooth O P A
  set V := μ.real univ
  have hV : 0 < V := complexFibreGlobalAreaMeasure_real_univ_pos C0 σ hSmooth O P A x
  set F := diskTestScalar P A hConnected ψ hr0 hr1 hlam
  set L := (complexFibreSmoothScalarFaltingsLaplacian C0 σ hSmooth A F).val
  set u := complexFibreNormalizedLogPotential C0 σ hSmooth P A hConnected x
  set τ : Pt → ℝ := diskTau ψ r lam
  set v : ℂ := ((V⁻¹ : ℝ) : ℂ)
  have hτ0 : ∀ q, 0 ≤ τ q := fun q => by
    simp only [τ, diskTau]; split_ifs
    · exact rotProfile_nonneg hlam _
    · exact le_rfl
  have hae : ∀ᵐ q ∂μ, q ≠ x :=
    ae_iff.mpr (by simpa using globalAreaMeasure_singleton P A x)
  have hfu : ∀ᵐ q ∂μ, F.val q = u q - (τ q : ℂ) := by
    filter_upwards [hae] with q hq
    change diskTestFun P A hConnected ψ r lam q = _
    simp only [diskTestFun, if_neg hq]; rfl
  have hcF : Continuous F.val := complexFibreSmoothScalar_continuous C0 σ hSmooth F
  have hcL : Continuous L := complexFibreSmoothScalar_continuous C0 σ hSmooth _
  have hFi : Integrable F.val μ := complexFibreGlobalAreaMeasure_integrable C0 σ hSmooth O P A _ hcF
  have hui : Integrable u μ := complexFibreNormalizedLogPotential_integrable C0 σ hSmooth P A hConnected x
  have hτi : Integrable (fun q => (τ q : ℂ)) μ :=
    (hui.sub hFi).congr (by filter_upwards [hfu] with q hq; simp only [Pi.sub_apply]; rw [hq]; ring)
  have hτr : Integrable τ μ := by
    have := hτi.re; simpa using this
  obtain ⟨huLi, hW⟩ := complexFibreNormalizedLogPotential_faltings_weak_identity C0 σ hSmooth P A
    hConnected x F
  have hFLi : Integrable (fun q => F.val q * L q) μ :=
    complexFibreGlobalAreaMeasure_integrable C0 σ hSmooth O P A _ (hcF.mul hcL)
  have hτLi : Integrable (fun q => (τ q : ℂ) * L q) μ :=
    (huLi.sub hFLi).congr (by filter_upwards [hfu] with q hq; simp only [Pi.sub_apply]; rw [hq]; ring)
  have hτLvi : Integrable (fun q => (τ q : ℂ) * (L q + v)) μ := by
    simpa only [mul_add] using hτLi.add (hτi.mul_const v)
  -- Dirichlet positivity
  have hD := dirichletEnergy_nonneg C0 σ hSmooth P A F (diskTestFun_im P A hConnected ψ r lam)
  unfold dirichletEnergy at hD
  have hsplit : ∫ q, F.val q * L q ∂μ = ∫ q, u q * L q ∂μ - ∫ q, (τ q : ℂ) * L q ∂μ := by
    rw [← integral_sub huLi hτLi]
    refine integral_congr_ae ?_
    filter_upwards [hfu] with q hq
    rw [hq]; ring
  have hτL : ∫ q, (τ q : ℂ) * L q ∂μ = ∫ q, (τ q : ℂ) * (L q + v) ∂μ - v * ∫ q, (τ q : ℂ) ∂μ := by
    rw [← integral_const_mul, ← integral_sub hτLvi (hτi.const_mul v)]
    congr 1; funext q; ring
  have hpos : 0 ≤ (∫ q, (τ q : ℂ) * (L q + v) ∂μ).re := by
    rw [← RCLike.re_to_complex, ← integral_re hτLvi]
    refine integral_nonneg fun q => ?_
    obtain ⟨him, hre⟩ := diskTest_laplacian_sign P A hConnected ψ hr0 hr1 hlam q
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    exact mul_nonneg (hτ0 q) hre
  have hτint : ∫ q, (τ q : ℂ) ∂μ = ((∫ q, τ q ∂μ : ℝ) : ℂ) := integral_ofReal
  have hFint : ∫ q, F.val q ∂μ = -((∫ q, τ q ∂μ : ℝ) : ℂ) := by
    rw [integral_congr_ae hfu, integral_sub hui hτi,
      complexFibreNormalizedLogPotential_integral, hτint, zero_sub]
  have hFx : F.val x = ((diskLogNorm P A hConnected ψ - diskTauConst r lam : ℝ) : ℂ) := by
    change diskTestFun P A hConnected ψ r lam x = _
    simp [diskTestFun]
  rw [hsplit, hW, hτL, hFint, hFx, hτint] at hD
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
    Complex.neg_im, mul_zero, sub_zero, v] at hD
  have hkey : diskTauConst r lam - diskLogNorm P A hConnected ψ ≤ 2 * (V⁻¹ * ∫ q, τ q ∂μ) := by
    nlinarith [hpos]
  -- compare with the logarithmic weight
  have hτnn : 0 ≤ᵐ[μ] τ := Eventually.of_forall hτ0
  have hlint : ENNReal.ofReal (∫ q, τ q ∂μ) ≤ ∫⁻ q, diskLogWeight ψ r q ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hτr hτnn]
    refine lintegral_mono_ae ?_
    filter_upwards [hae] with q hq
    exact diskTau_le_weight ψ hr0 hlam hq
  unfold diskLogIntegral
  refine (ENNReal.ofReal_le_ofReal hkey).trans ?_
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul (inv_nonneg.mpr hV.le),
    ENNReal.ofReal_ofNat]
  gcongr

/-- **`DiskGreenRotationBound` holds for every smooth positive area density `A`** (talk §3,
rotation-averaging step). -/
theorem diskGreenRotationBound (P : ComplexFibreFiniteFramePartition C0 σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C0 σ hSmooth O) (hConnected : PreconnectedSpace Pt) :
    DiskGreenRotationBound P A hConnected := by
  intro x ψ r hr0 hr1
  have hc : Continuous fun lam : ℝ =>
      ENNReal.ofReal (diskTauConst r lam - diskLogNorm P A hConnected ψ) :=
    ENNReal.continuous_ofReal.comp (by unfold diskTauConst; fun_prop)
  have hlim := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simp only [diskTauConst, zero_mul, sub_zero] at hlim
  exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun lam hlam =>
    diskRotation_lam P A hConnected ψ hr0 hr1 hlam)

/-- **The embedded-disk bound, unconditional**:
`log ‖dz‖_Ar(x) ≥ ½ log(g/(g+2)) + (1/g) log(2/(g+2))`. -/
theorem embeddedDisk_logNorm_ge' (P : ComplexFibreFiniteFramePartition C0 σ hSmooth O)
    (hbpf : ComplexFibreHolomorphicOneFormsBasePointFree C0 σ hSmooth)
    (hConnected : PreconnectedSpace Pt) {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) :
    diskBoundConst (complexFibreAnalyticGenus C0 σ hSmooth : ℝ) ≤
      diskLogNorm P (canonDensity hbpf) hConnected ψ :=
  embeddedDisk_logNorm_ge P hbpf hConnected (diskGreenRotationBound P _ hConnected)
    (diskBergmanBound P hbpf) ψ

/-- **The talk's inequality, unconditional**: `log ‖dz‖_Ar(x) > −2(1 + log g)/g`. -/
theorem embeddedDisk_logNorm_gt_talk' (P : ComplexFibreFiniteFramePartition C0 σ hSmooth O)
    (hbpf : ComplexFibreHolomorphicOneFormsBasePointFree C0 σ hSmooth)
    (hConnected : PreconnectedSpace Pt) {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) :
    -2 * (1 + Real.log (complexFibreAnalyticGenus C0 σ hSmooth : ℝ)) /
        (complexFibreAnalyticGenus C0 σ hSmooth : ℝ) <
      diskLogNorm P (canonDensity hbpf) hConnected ψ :=
  embeddedDisk_logNorm_gt_talk P hbpf hConnected (diskGreenRotationBound P _ hConnected)
    (diskBergmanBound P hbpf) ψ

end ArithCoh.FaltingsTalk
