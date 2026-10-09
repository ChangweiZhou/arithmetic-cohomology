module

public import RequestProject.Archimedean.ChartWeightedDbarAdjoint
public import RequestProject.Archimedean.ChartMetricEnergy

/-!
# Compactness from the actual weighted chart adjoint

The coefficient identity is differentiated on the original test functions.
Compact positivity and continuity supply all constants in the resulting
estimate. The final compactness statement concerns chart tests with a fixed
compact support; it does not identify any global weak adjoint domain.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory Set
open scoped Distributions ContDiff Topology

namespace ArithCoh.Archimedean

variable {Ω : Opens ℂ}

/-- The literal complementary Wirtinger expression for an unbundled coefficient. -/
def localDpartial (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (fderiv ℝ F z 1 - Complex.I * fderiv ℝ F z Complex.I)

theorem localDpartial_mul {F G : ℂ → ℂ} {z : ℂ}
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    localDpartial (fun w => F w * G w) z =
      localDpartial F z * G z + F z * localDpartial G z := by
  unfold localDpartial
  rw [fderiv_fun_mul hF hG]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem continuousOn_localDpartial {F : ℂ → ℂ} (hF : ContDiffOn ℝ ∞ F Ω) :
    ContinuousOn (localDpartial F) Ω := by
  have hd : ContinuousOn (fderiv ℝ F) Ω := by
    intro z hz
    exact ((hF.contDiffAt (Ω.isOpen.mem_nhds hz)).fderiv_right
      (m := ∞) (by simp)).continuousAt.continuousWithinAt
  exact continuousOn_const.mul ((hd.clm_apply continuousOn_const).sub
    (continuousOn_const.mul (hd.clm_apply continuousOn_const)))

theorem chartDpartial_support (f : 𝓓(Ω, ℂ)) :
    tsupport (chartDpartial Ω f) ⊆ tsupport f := by
  change tsupport ((fun D : ℂ →L[ℝ] ℂ =>
    (2 : ℂ)⁻¹ * (D 1 - Complex.I * D Complex.I)) ∘ fderiv ℝ f) ⊆ tsupport f
  exact (tsupport_comp_subset (by simp) (fderiv ℝ f)).trans (tsupport_fderiv_subset ℝ)

theorem chartMulRealCoefficient_support (H : ℂ → ℝ)
    (hH : ContDiffOn ℝ ∞ H Ω) (f : 𝓓(Ω, ℂ)) :
    tsupport (chartMulRealCoefficient H hH f) ⊆ tsupport f :=
  tsupport_mul_subset_left

theorem chartWeightedDbarAdjoint_support (A H : ℂ → ℝ)
    (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (f : 𝓓(Ω, ℂ)) :
    tsupport (chartWeightedDbarAdjoint A H hA hH hApos hHpos f) ⊆ tsupport f := by
  apply tsupport_mul_subset_left.trans
  change tsupport (-(chartDpartial Ω (chartMulRealCoefficient H hH f)) : ℂ → ℂ) ⊆ _
  rw [tsupport_neg]
  exact (chartDpartial_support _).trans (chartMulRealCoefficient_support H hH f)

/-- The product rule and the actual inverse weight isolate the principal term. -/
theorem chartWeightedDbarAdjoint_principal_identity (A H : ℂ → ℝ)
    (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (f : 𝓓(Ω, ℂ)) {z : ℂ} (hz : z ∈ Ω) :
    (H z : ℂ) * chartDpartial Ω f z =
      -((A z * H z : ℝ) : ℂ) * chartWeightedDbarAdjoint A H hA hH hApos hHpos f z +
        -(f z * localDpartial (fun w => (H w : ℂ)) z) := by
  have hHc := Complex.ofRealCLM.contDiff.comp_contDiffOn hH
  have hp : chartDpartial Ω (chartMulRealCoefficient H hH f) z =
      chartDpartial Ω f z * (H z : ℂ) +
        f z * localDpartial (fun w => (H w : ℂ)) z := by
    change localDpartial (fun w => f w * (H w : ℂ)) z = _
    exact localDpartial_mul (f.contDiff.differentiable (by simp) z)
      ((hHc.contDiffAt (Ω.isOpen.mem_nhds hz)).differentiableAt (by simp))
  have hn : ((A z * H z : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos (hApos z hz) (hHpos z hz)).ne'
  rw [chartWeightedDbarAdjoint_apply, Complex.ofReal_inv, hp]
  field_simp [hn]
  <;> ring

/-- A coefficient-level estimate, with no elliptic estimate among its hypotheses. -/
theorem chartWeightedDbarAdjoint_energy_of_bounds (A H : ℂ → ℝ)
    (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (f : 𝓓(Ω, ℂ)) {c C D : ℝ} (hc : 0 < c)
    (hb : ∀ z ∈ tsupport f, c ≤ H z ∧ A z * H z ≤ C ∧
      ‖localDpartial (fun w => (H w : ℂ)) z‖ ≤ D) :
    c ^ 2 * (∫ z, ‖chartDpartial Ω f z‖ ^ 2) ≤
      2 * C ^ 2 * ‖chartTestL2 (chartWeightedDbarAdjoint A H hA hH hApos hHpos f)‖ ^ 2 +
        2 * D ^ 2 * ‖chartTestL2 f‖ ^ 2 := by
  let g := chartWeightedDbarAdjoint A H hA hH hApos hHpos f
  have hp : ∀ z, c ^ 2 * ‖chartDpartial Ω f z‖ ^ 2 ≤
      (2 * C ^ 2) * ‖g z‖ ^ 2 + (2 * D ^ 2) * ‖f z‖ ^ 2 := by
    intro z
    by_cases hz : z ∈ tsupport f
    · have hΩ := f.tsupport_subset hz
      have hi := norm_sq_add_le
        (-((A z * H z : ℝ) : ℂ) * g z)
        (-(f z * localDpartial (fun w => (H w : ℂ)) z))
      rw [← chartWeightedDbarAdjoint_principal_identity A H hA hH hApos hHpos f hΩ] at hi
      simp only [norm_mul, norm_neg, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (hHpos z hΩ).le,
        Real.norm_of_nonneg (mul_pos (hApos z hΩ) (hHpos z hΩ)).le] at hi
      have h1 := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hc.le (hb z hz).1 2) (sq_nonneg ‖chartDpartial Ω f z‖)
      have h2 := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (mul_pos (hApos z hΩ) (hHpos z hΩ)).le (hb z hz).2.1 2)
        (sq_nonneg ‖g z‖)
      have h3 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hb z hz).2.2 2) (sq_nonneg ‖f z‖)
      nlinarith only [hi, h1, h2, h3]
    · have hf : f z = 0 := image_eq_zero_of_notMem_tsupport hz
      have hd : chartDpartial Ω f z = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hs => hz (chartDpartial_support f hs))
      have hg : g z = 0 := image_eq_zero_of_notMem_tsupport
        (fun hs => hz (chartWeightedDbarAdjoint_support A H hA hH hApos hHpos f hs))
      simp only [hf, hd, hg, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, le_refl]
  have hd := integrable_test_norm_sq (chartDpartial Ω f)
  have hg := integrable_test_norm_sq g
  have hf := integrable_test_norm_sq f
  have hi := integral_mono (hd.const_mul (c ^ 2))
    ((hg.const_mul (2 * C ^ 2)).add (hf.const_mul (2 * D ^ 2))) hp
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul,
    integral_add (hg.const_mul (2 * C ^ 2)) (hf.const_mul (2 * D ^ 2)),
    integral_const_mul, integral_const_mul,
    ← chartTestL2_norm_sq g, ← chartTestL2_norm_sq f] at hi
  exact hi

/-- Compact positivity and derivative bounds produce constants controlling the
actual partial-energy by the two actual weighted graph norms. -/
theorem exists_chartWeightedDbarAdjoint_energy_bound (A H : ℂ → ℝ)
    (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    {T : Set ℂ} (hT : IsCompact T) (hsub : T ⊆ Ω) :
    ∃ c > 0, ∃ K ≥ 0, ∃ L ≥ 0, ∀ f : 𝓓(Ω, ℂ), tsupport f ⊆ T →
      c * ‖chartTestL2 f‖ ^ 2 ≤ chartWeightedNormSq H f ∧
      (∫ z, ‖chartDpartial Ω f z‖ ^ 2) ≤
        K * chartWeightedNormSq H f + L * chartWeightedNormSq (fun z => A z * H z)
          (chartWeightedDbarAdjoint A H hA hH hApos hHpos f) := by
  obtain ⟨c, hc, C₀, _, hbH⟩ :=
    exists_positive_chart_weight_bounds hH.continuousOn hHpos hT hsub
  obtain ⟨a, ha, C, _, hbAH⟩ := exists_positive_chart_weight_bounds
    (hA.continuousOn.mul hH.continuousOn) (fun z hz => mul_pos (hApos z hz) (hHpos z hz)) hT hsub
  obtain ⟨D, hbD⟩ := hT.exists_bound_of_continuousOn
    ((continuousOn_localDpartial (Complex.ofRealCLM.contDiff.comp_contDiffOn hH)).mono hsub)
  refine ⟨c, hc, 2 * D ^ 2 / (c ^ 2 * c), by positivity,
    2 * C ^ 2 / (c ^ 2 * a), by positivity, ?_⟩
  intro f hf
  let g := chartWeightedDbarAdjoint A H hA hH hApos hHpos f
  have hfn := (chartWeightedNormSq_bounds hH.continuousOn f
    (fun z hz => hbH z (hf hz))).1
  have hgn := (chartWeightedNormSq_bounds (hA.continuousOn.mul hH.continuousOn) g
    (fun z hz => hbAH z (hf (chartWeightedDbarAdjoint_support A H hA hH hApos hHpos f hz)))).1
  refine ⟨hfn, ?_⟩
  have hfb : ‖chartTestL2 f‖ ^ 2 ≤ chartWeightedNormSq H f / c :=
    (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hfn)
  have hgb : ‖chartTestL2 g‖ ^ 2 ≤ chartWeightedNormSq (fun z => A z * H z) g / a :=
    (le_div_iff₀ ha).mpr (by simpa only [mul_comm] using hgn)
  have he := chartWeightedDbarAdjoint_energy_of_bounds A H hA hH hApos hHpos f hc
    (fun z hz => ⟨(hbH z (hf hz)).1, (hbAH z (hf hz)).2, hbD z (hf hz)⟩)
  calc
    (∫ z, ‖chartDpartial Ω f z‖ ^ 2) ≤
        (2 * C ^ 2 * ‖chartTestL2 g‖ ^ 2 + 2 * D ^ 2 * ‖chartTestL2 f‖ ^ 2) / c ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hc)).mpr (by simpa only [mul_comm] using he)
    _ ≤ (2 * C ^ 2 * (chartWeightedNormSq (fun z => A z * H z) g / a) +
        2 * D ^ 2 * (chartWeightedNormSq H f / c)) / c ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg c)
      exact add_le_add (mul_le_mul_of_nonneg_left hgb (by positivity))
        (mul_le_mul_of_nonneg_left hfb (by positivity))
    _ = _ := by dsimp [g]; field_simp [hc.ne', ha.ne'] <;> ring

/-- Weighted norm bounds for the literal adjoint give the accepted Rellich
compactness conclusion on the original fixed-support test family. -/
theorem isCompact_closure_chartTestL2_of_weightedAdjoint (A H : ℂ → ℝ)
    (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    {T : Set ℂ} (hT : IsCompact T) (hsub : T ⊆ Ω)
    (S : Set (𝓓(Ω, ℂ))) {M B : ℝ}
    (hsupport : ∀ f ∈ S, tsupport f ⊆ T)
    (hnorm : ∀ f ∈ S, chartWeightedNormSq H f ≤ M)
    (hadjoint : ∀ f ∈ S, chartWeightedNormSq (fun z => A z * H z)
      (chartWeightedDbarAdjoint A H hA hH hApos hHpos f) ≤ B) :
    IsCompact (closure (chartTestL2 '' S)) := by
  obtain ⟨c, hc, K, hK, L, hL, hbound⟩ :=
    exists_chartWeightedDbarAdjoint_energy_bound A H hA hH hApos hHpos hT hsub
  obtain ⟨R, hR⟩ := hT.isBounded.subset_closedBall (0 : ℂ)
  let N : ℝ := max (M / c) 0 + 1
  let E : ℝ := max (K * M + L * B) 0 + 1
  have hN : 1 ≤ N := by dsimp [N]; linarith [le_max_right (M / c) 0]
  have hE : 1 ≤ E := by dsimp [E]; linarith [le_max_right (K * M + L * B) 0]
  apply isCompact_closure_chartTestL2_of_dpartial S (R := R) (M := N) (B := E) (by linarith)
  · intro f hf
    have hsq : ‖chartTestL2 f‖ ^ 2 ≤ M / c :=
      (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using
        ((hbound f (hsupport f hf)).1.trans (hnorm f hf)))
    have hMN : M / c ≤ N := by dsimp [N]; linarith [le_max_left (M / c) 0]
    nlinarith only [hsq, hMN, hN, sq_nonneg (‖chartTestL2 f‖ - 1)]
  · intro f hf
    exact (hsupport f hf).trans hR
  · intro f hf
    have he := ((hbound f (hsupport f hf)).2).trans (add_le_add
      (mul_le_mul_of_nonneg_left (hnorm f hf) hK)
      (mul_le_mul_of_nonneg_left (hadjoint f hf) hL))
    have hME : K * M + L * B ≤ E := by dsimp [E]; linarith [le_max_left (K * M + L * B) 0]
    nlinarith only [he, hME, hE, sq_nonneg (E - 1)]

end ArithCoh.Archimedean
