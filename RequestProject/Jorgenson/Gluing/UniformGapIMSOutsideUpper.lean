module

public import RequestProject.Jorgenson.Gluing.OutsideHSUpper

/-!
# R3: the outside DtN upper bounds with `τ`-independent constants (T6)

`nsOutside_R_upper_fst/snd` (`OutsideHSUpper`) produce `∃ M R` *after* fixing `τ`. Their constants
are the sup of `|β'|` for the test bump `β = testBump x₀ R` and `R = min(…)`, built from the radii
`ρ₁ < ρ₂` and the collar radii `r₁ < ρ₁`, `ρ₂ < r₂` only. Here:

* `nsOutside_R_upper_fst_of_bound`, `nsOutside_R_upper_snd_of_bound`: the same bounds for
  **any** `M` bounding `|β'|` (proof of `OutsideHSUpper`, with `R`, `M` as parameters);
* **`nsOutside_R_upper_fst_uniform`**, **`nsOutside_R_upper_snd_uniform`**: `∃ M R, 0 < R ∧`
  the bound holds **for every `τ`** with `4|τ| < r₁` (resp. `4|τ| < ρ₁`), every partition `Pt`,
  every `μ > 0`, `n`, `r` — the uniform `D_out`.
-/

@[expose] public noncomputable section
open scoped InnerProductSpace Real ContDiff Topology
open Set Filter MeasureTheory Metric
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.KerForm ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.HilbertSchmidt

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CollarDtN

open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open scoped Manifold

section NSUpperUniform

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (A : AtlasMetric (baseMetricChart (X := X)))
variable (Pt : ComplexFibreFiniteFramePartition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts))
variable {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)
variable {r₁ r₂ : ℝ} (k₁ : 4 * ‖τ.value‖ < r₁) (k₁₁ : r₁ < ρ₁) (k₂₂ : ρ₂ < r₂) (k₂ : r₂ < 1 / 4)

include k₁ k₁₁ in
set_option maxHeartbeats 8000000 in
/-- **Upper bound at circle 1 with an explicit bump constant** (`M`, `R` depend on `ρ₁, ρ₂, r₁`
only, not on `τ`). -/
theorem nsOutside_R_upper_fst_of_bound (R : ℝ)
    (hRdef : R = min (Real.log (ρ₁ / r₁)) (Real.log (ρ₂ / ρ₁))) (hR : 0 < R) (M : ℝ)
    (hM : ∀ x ∈ Icc (0 : ℝ) (Real.log (ρ₁ / r₁)),
      ‖deriv (testBump (Real.log (ρ₁ / r₁)) R hR) x‖ ≤ M) :
    ∀ μ : ℝ, 0 < μ → ∀ (n : ℤ) (r : Bool),
      ⟪(nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R μ (twoVec (0, n, r)),
          twoVec (0, n, r)⟫_ℝ ≤
        π / 2 * ((collarKappa ((n : ℝ) + 1 / 2) μ - ((n : ℝ) + 1 / 2)) +
          Real.log (ρ₁ / r₁) * M ^ 2 * Real.exp (-(collarKappa ((n : ℝ) + 1 / 2) μ * R / 2))) /
          traceWeight ((n : ℝ) + 1 / 2) := by
  have hr₁ : 0 < r₁ := by have := norm_nonneg τ.value; linarith
  have hρ₁ : 0 < ρ₁ := hr₁.trans k₁₁
  have hρ₂ : 0 < ρ₂ := hρ₁.trans h₁₂
  have hx₀ : 0 < Real.log (ρ₁ / r₁) := annLength_pos τ k₁ k₁₁ (h₁₂.trans h₂)
  have hL₂ : 0 < Real.log (ρ₂ / ρ₁) := annLength_pos τ h₁ h₁₂ h₂
  have eq₁ : Real.log ρ₁ - Real.log r₁ = Real.log (ρ₁ / r₁) :=
    (Real.log_div hρ₁.ne' hr₁.ne').symm
  have eq₂ : Real.log ρ₂ - Real.log r₁ = Real.log (ρ₁ / r₁) + Real.log (ρ₂ / ρ₁) := by
    rw [Real.log_div hρ₁.ne' hr₁.ne', Real.log_div hρ₂.ne' hρ₁.ne']; ring
  have eL : Real.log (ρ₂ / r₁) = Real.log (ρ₁ / r₁) + Real.log (ρ₂ / ρ₁) := by
    rw [Real.log_div hρ₂.ne' hr₁.ne', ← eq₂]
  have hR1 : R ≤ Real.log (ρ₁ / r₁) := by rw [hRdef]; exact min_le_left _ _
  have hR2 : R ≤ Real.log (ρ₂ / ρ₁) := by rw [hRdef]; exact min_le_right _ _
  have hβ := contDiff_testBump (x₀ := Real.log (ρ₁ / r₁)) hR
  intro μ hμ n r
  have hwpos := traceWeight_pos ((n : ℝ) + 1 / 2)
  have hκ := collarKappa_pos ((n : ℝ) + 1 / 2) hμ
  have hκ2 := collarKappa_sq ((n : ℝ) + 1 / 2) hμ.le
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℤ → ℝ → ℂ, ψ = fun _ => testProf (idxScalar r / (Real.sqrt (traceWeight ((n : ℝ) + 1 / 2)) : ℂ))
      (testBump (Real.log (ρ₁ / r₁)) R hR) (collarKappa ((n : ℝ) + 1 / 2) μ) (Real.log (ρ₁ / r₁)) := ⟨_, rfl⟩
  have hψs : ∀ m, ContDiff ℝ ∞ (ψ m) := fun m => by rw [hψ]; exact contDiff_testProf _ hβ _ _
  have hδ : (0 : ℝ) < R / 4 := by positivity
  have hψ0 : ∀ m, ∀ t, t ∉ Ioo (R / 4) (Real.log (ρ₂ / r₁) - R / 4) → ψ m t = 0 := by
    intro m t ht
    rw [hψ]
    refine testProf_eq_zero _ (testBump_zero hR ?_)
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
    rcases ht with ht | ht
    · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  have hc : ψ n (Real.log ρ₁ - Real.log r₁) = (idxScalar r / (Real.sqrt (traceWeight ((n : ℝ) + 1 / 2)) : ℂ)) := by
    rw [hψ, eq₁]; exact testProf_center _ (testBump_center hR)
  have hz : ψ n (Real.log ρ₂ - Real.log r₁) = 0 := by
    rw [hψ, eq₂]
    refine testProf_eq_zero _ (testBump_zero hR ?_)
    rw [add_sub_cancel_left, abs_of_pos hL₂]; linarith
  have hγ := nsTrace_test₁ B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ k₁ k₁₁ n r ψ hδ hψs hψ0
    hc hz
  have hle := (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).inner_R_le hμ
    (twoVec (0, n, r)) (w := nsOutRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
      (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt
        (annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ (k₁₁.trans h₁₂) h₂ {n} ψ hδ
          hψs hψ0))) hγ
  rw [nsOutside_qt_supp₁ B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ k₁ k₁₁ _
    (annDensitySection_supp B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ (k₁₁.trans h₁₂) h₂ {n} ψ hδ
      hψs hψ0) μ,
    collar_qt_annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ (k₁₁.trans h₁₂) h₂ k₁ k₁₁
      (h₁₂.trans h₂) hμ.le n ψ hδ hψs hψ0 (d := 0) (by ring)] at hle
  have hg : ∀ t ∈ Icc 0 (Real.log (ρ₁ / r₁)),
      HasDerivAt (fun x => ψ n (x + 0)) (deriv (ψ n) (t + 0)) t := by
    simp only [add_zero]; exact fun t _ => ((hψs n).differentiable (by simp) t).hasDerivAt
  have hg' : ContinuousOn (fun x => deriv (ψ n) (x + 0)) (Icc 0 (Real.log (ρ₁ / r₁))) := by
    simp only [add_zero]; exact ((hψs n).continuous_deriv (by simp)).continuousOn
  rw [modeEnergy_eq_const_right hx₀.le hκ2 hg hg'] at hle
  simp only [add_zero] at hle
  have v1 : ψ n (Real.log (ρ₁ / r₁)) = (idxScalar r / (Real.sqrt (traceWeight ((n : ℝ) + 1 / 2)) : ℂ)) := by
    rw [hψ]; exact testProf_center _ (testBump_center hR)
  have v0 : ψ n 0 = 0 := by
    rw [hψ]
    exact testProf_eq_zero _ (testBump_zero hR (by rw [zero_sub, abs_neg, abs_of_pos hx₀]; linarith))
  rw [v1, v0, norm_zero, norm_cc_sq r _ hwpos] at hle
  have hI : ∫ t in (0 : ℝ)..Real.log (ρ₁ / r₁), ‖deriv (ψ n) t - (collarKappa ((n : ℝ) + 1 / 2) μ : ℂ) * ψ n t‖ ^ 2 ≤
      Real.log (ρ₁ / r₁) * (1 / traceWeight ((n : ℝ) + 1 / 2) *
        (M ^ 2 * Real.exp (-(collarKappa ((n : ℝ) + 1 / 2) μ * R / 2)))) := by
    have hcont : Continuous fun t => ‖deriv (ψ n) t - (collarKappa ((n : ℝ) + 1 / 2) μ : ℂ) * ψ n t‖ ^ 2 :=
      (((hψs n).continuous_deriv (by simp)).sub (continuous_const.mul (hψs n).continuous)).norm.pow 2
    refine (intervalIntegral.integral_mono_on (g := fun _ => 1 / traceWeight ((n : ℝ) + 1 / 2) *
        (M ^ 2 * Real.exp (-(collarKappa ((n : ℝ) + 1 / 2) μ * R / 2)))) hx₀.le
      (hcont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
      fun t ht => ?_).trans (le_of_eq ?_)
    · rw [hψ]
      simp only
      rw [norm_sq_testProf_diff _ hβ, norm_cc_sq r _ hwpos]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      by_cases htc : t ≤ Real.log (ρ₁ / r₁) - R / 4
      · have h1 : deriv (testBump (Real.log (ρ₁ / r₁)) R hR) t ^ 2 ≤ M ^ 2 := by
          have := hM t ht
          rw [Real.norm_eq_abs] at this
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
        have h2 : Real.exp (2 * collarKappa ((n : ℝ) + 1 / 2) μ * (t - Real.log (ρ₁ / r₁))) ≤
            Real.exp (-(collarKappa ((n : ℝ) + 1 / 2) μ * R / 2)) := Real.exp_le_exp.mpr (by nlinarith)
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      · have : deriv (testBump (Real.log (ρ₁ / r₁)) R hR) t = 0 :=
          deriv_testBump_eq_zero hR (by rw [abs_lt]; constructor <;> linarith [ht.2])
        rw [this]
        have : 0 ≤ M ^ 2 * Real.exp (-(collarKappa ((n : ℝ) + 1 / 2) μ * R / 2)) := by positivity
        simpa using this
    · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  refine hle.trans ?_
  have hπ := Real.pi_pos
  calc 2 * π * (1 / 4 * ((collarKappa ((n : ℝ) + 1 / 2) μ - ((n : ℝ) + 1 / 2)) * (1 / traceWeight ((n : ℝ) + 1 / 2) - 0 ^ 2)) +
        1 / 4 * ∫ t in (0 : ℝ)..Real.log (ρ₁ / r₁), ‖deriv (ψ n) t - (collarKappa ((n : ℝ) + 1 / 2) μ : ℂ) * ψ n t‖ ^ 2)
      ≤ 2 * π * (1 / 4 * ((collarKappa ((n : ℝ) + 1 / 2) μ - ((n : ℝ) + 1 / 2)) *
          (1 / traceWeight ((n : ℝ) + 1 / 2) - 0 ^ 2)) +
        1 / 4 * (Real.log (ρ₁ / r₁) * (1 / traceWeight ((n : ℝ) + 1 / 2) *
          (M ^ 2 * Real.exp (-(collarKappa ((n : ℝ) + 1 / 2) μ * R / 2)))))) := by gcongr
    _ = _ := by field_simp; ring

include k₂₂ k₂ in
set_option maxHeartbeats 8000000 in
/-- **Upper bound at circle 2 with an explicit bump constant** (`M`, `R` depend on `ρ₁, ρ₂, r₂`
only, not on `τ`). -/
theorem nsOutside_R_upper_snd_of_bound (R : ℝ)
    (hRdef : R = min (Real.log (ρ₂ / ((ρ₁ + ρ₂) / 2))) (Real.log (r₂ / ρ₂))) (hR : 0 < R) (M : ℝ)
    (hM : ∀ x ∈ Icc (Real.log (ρ₂ / ((ρ₁ + ρ₂) / 2)))
        (Real.log (ρ₂ / ((ρ₁ + ρ₂) / 2)) + Real.log (r₂ / ρ₂)),
      ‖deriv (testBump (Real.log (ρ₂ / ((ρ₁ + ρ₂) / 2))) R hR) x‖ ≤ M) :
    ∀ μ : ℝ, 0 < μ → ∀ (n : ℤ) (r : Bool),
      ⟪(nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R μ (twoVec (1, n, r)),
          twoVec (1, n, r)⟫_ℝ ≤
        π / 2 * ((collarKappa ((n : ℝ) + 1 / 2) μ + ((n : ℝ) + 1 / 2)) +
          Real.log (r₂ / ρ₂) * M ^ 2 * Real.exp (-(collarKappa ((n : ℝ) + 1 / 2) μ * R / 2))) /
          traceWeight ((n : ℝ) + 1 / 2) := by
  have hρ₁ : 0 < ρ₁ := by have := norm_nonneg τ.value; linarith
  have hρ₂ : 0 < ρ₂ := hρ₁.trans h₁₂
  have hr₂ : 0 < r₂ := hρ₂.trans k₂₂
  set a := (ρ₁ + ρ₂) / 2 with ha
  have ka : 4 * ‖τ.value‖ < a := by rw [ha]; linarith
  have hρa : ρ₁ < a := by rw [ha]; linarith
  have haρ : a < ρ₂ := by rw [ha]; linarith
  have kab : a < r₂ := haρ.trans k₂₂
  have hapos : 0 < a := hρ₁.trans hρa
  have hx₀ : 0 < Real.log (ρ₂ / a) := Real.log_pos ((one_lt_div hapos).mpr haρ)
  have hℓ : 0 < Real.log (r₂ / ρ₂) := annLength_pos τ (h₁.trans h₁₂) k₂₂ k₂
  have eq₁ : Real.log ρ₁ - Real.log a < 0 := by
    have := Real.log_lt_log hρ₁ hρa; linarith
  have eq₂ : Real.log ρ₂ - Real.log a = Real.log (ρ₂ / a) :=
    (Real.log_div hρ₂.ne' hapos.ne').symm
  have eL : Real.log (r₂ / a) = Real.log (ρ₂ / a) + Real.log (r₂ / ρ₂) := by
    rw [Real.log_div hr₂.ne' hapos.ne', Real.log_div hρ₂.ne' hapos.ne',
      Real.log_div hr₂.ne' hρ₂.ne']; ring
  have hR1 : R ≤ Real.log (ρ₂ / a) := by rw [hRdef]; exact min_le_left _ _
  have hR2 : R ≤ Real.log (r₂ / ρ₂) := by rw [hRdef]; exact min_le_right _ _
  have hβ := contDiff_testBump (x₀ := Real.log (ρ₂ / a)) hR
  intro μ hμ n r
  have hwpos := traceWeight_pos ((n : ℝ) + 1 / 2)
  have hκ := collarKappa_pos ((n : ℝ) + 1 / 2) hμ
  have hκ2 := collarKappa_sq ((n : ℝ) + 1 / 2) hμ.le
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℤ → ℝ → ℂ, ψ = fun _ => testProf (idxScalar r / (Real.sqrt (traceWeight ((n : ℝ) + 1 / 2)) : ℂ))
      (testBump (Real.log (ρ₂ / a)) R hR) (-collarKappa ((n : ℝ) + 1 / 2) μ) (Real.log (ρ₂ / a)) := ⟨_, rfl⟩
  have hψs : ∀ m, ContDiff ℝ ∞ (ψ m) := fun m => by rw [hψ]; exact contDiff_testProf _ hβ _ _
  have hδ : (0 : ℝ) < R / 4 := by positivity
  have hψ0 : ∀ m, ∀ t, t ∉ Ioo (R / 4) (Real.log (r₂ / a) - R / 4) → ψ m t = 0 := by
    intro m t ht
    rw [hψ]
    refine testProf_eq_zero _ (testBump_zero hR ?_)
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
    rcases ht with ht | ht
    · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  have hz : ψ n (Real.log ρ₁ - Real.log a) = 0 := by
    rw [hψ]
    refine testProf_eq_zero _ (testBump_zero hR ?_)
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  have hc : ψ n (Real.log ρ₂ - Real.log a) = (idxScalar r / (Real.sqrt (traceWeight ((n : ℝ) + 1 / 2)) : ℂ)) := by
    rw [hψ, eq₂]; exact testProf_center _ (testBump_center hR)
  have hγ := nsTrace_test₂ B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ k₂ ka kab n r ψ hδ hψs
    hψ0 hz hc
  have hle := (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).inner_R_le hμ
    (twoVec (1, n, r)) (w := nsOutRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
      (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt
        (annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab k₂ {n} ψ hδ hψs hψ0))) hγ
  rw [nsOutside_qt_supp₂ B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ k₂₂ k₂ hρa.le _
    (annDensitySection_supp B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab k₂ {n} ψ hδ hψs hψ0) μ,
    collar_qt_annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab k₂ (h₁.trans h₁₂) k₂₂
      k₂ hμ.le n ψ hδ hψs hψ0 (d := Real.log (ρ₂ / a)) eq₂.symm] at hle
  have hg : ∀ t ∈ Icc 0 (Real.log (r₂ / ρ₂)),
      HasDerivAt (fun x => ψ n (x + Real.log (ρ₂ / a))) (deriv (ψ n) (t + Real.log (ρ₂ / a))) t :=
    fun t _ => (((hψs n).differentiable (by simp) _).hasDerivAt).comp_add_const t _
  have hg' : ContinuousOn (fun x => deriv (ψ n) (x + Real.log (ρ₂ / a)))
      (Icc 0 (Real.log (r₂ / ρ₂))) :=
    (((hψs n).continuous_deriv (by simp)).comp (continuous_add_right _)).continuousOn
  rw [modeEnergy_eq_const_left hℓ.le hκ2 hg hg'] at hle
  have v1 : ψ n (0 + Real.log (ρ₂ / a)) = (idxScalar r / (Real.sqrt (traceWeight ((n : ℝ) + 1 / 2)) : ℂ)) := by
    rw [zero_add, hψ]; exact testProf_center _ (testBump_center hR)
  have v0 : ψ n (Real.log (r₂ / ρ₂) + Real.log (ρ₂ / a)) = 0 := by
    rw [hψ]
    exact testProf_eq_zero _ (testBump_zero hR (by rw [add_sub_cancel_right, abs_of_pos hℓ]; linarith))
  rw [v1, v0, norm_zero, norm_cc_sq r _ hwpos] at hle
  have hI : ∫ t in (0 : ℝ)..Real.log (r₂ / ρ₂), ‖deriv (ψ n) (t + Real.log (ρ₂ / a)) +
        (collarKappa ((n : ℝ) + 1 / 2) μ : ℂ) * ψ n (t + Real.log (ρ₂ / a))‖ ^ 2 ≤
      Real.log (r₂ / ρ₂) * (1 / traceWeight ((n : ℝ) + 1 / 2) *
        (M ^ 2 * Real.exp (-(collarKappa ((n : ℝ) + 1 / 2) μ * R / 2)))) := by
    have hcont : Continuous fun t => ‖deriv (ψ n) (t + Real.log (ρ₂ / a)) +
        (collarKappa ((n : ℝ) + 1 / 2) μ : ℂ) * ψ n (t + Real.log (ρ₂ / a))‖ ^ 2 :=
      ((((hψs n).continuous_deriv (by simp)).comp (continuous_add_right _)).add
        (continuous_const.mul ((hψs n).continuous.comp (continuous_add_right _)))).norm.pow 2
    refine (intervalIntegral.integral_mono_on (g := fun _ => 1 / traceWeight ((n : ℝ) + 1 / 2) *
        (M ^ 2 * Real.exp (-(collarKappa ((n : ℝ) + 1 / 2) μ * R / 2)))) hℓ.le
      (hcont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
      fun t ht => ?_).trans (le_of_eq ?_)
    · rw [hψ]
      simp only
      have e : deriv (testProf (idxScalar r / (Real.sqrt (traceWeight ((n : ℝ) + 1 / 2)) : ℂ)) (testBump (Real.log (ρ₂ / a)) R hR) (-collarKappa ((n : ℝ) + 1 / 2) μ) (Real.log (ρ₂ / a)))
            (t + Real.log (ρ₂ / a)) + (collarKappa ((n : ℝ) + 1 / 2) μ : ℂ) * testProf (idxScalar r / (Real.sqrt (traceWeight ((n : ℝ) + 1 / 2)) : ℂ)) (testBump (Real.log (ρ₂ / a)) R hR)
              (-collarKappa ((n : ℝ) + 1 / 2) μ) (Real.log (ρ₂ / a)) (t + Real.log (ρ₂ / a)) =
          deriv (testProf (idxScalar r / (Real.sqrt (traceWeight ((n : ℝ) + 1 / 2)) : ℂ)) (testBump (Real.log (ρ₂ / a)) R hR) (-collarKappa ((n : ℝ) + 1 / 2) μ) (Real.log (ρ₂ / a)))
            (t + Real.log (ρ₂ / a)) - ((-collarKappa ((n : ℝ) + 1 / 2) μ : ℝ) : ℂ) * testProf (idxScalar r / (Real.sqrt (traceWeight ((n : ℝ) + 1 / 2)) : ℂ))
              (testBump (Real.log (ρ₂ / a)) R hR) (-collarKappa ((n : ℝ) + 1 / 2) μ) (Real.log (ρ₂ / a))
                (t + Real.log (ρ₂ / a)) := by push_cast; ring
      rw [e, norm_sq_testProf_diff _ hβ, norm_cc_sq r _ hwpos, add_sub_cancel_right]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      by_cases htc : R / 4 ≤ t
      · have h1 : deriv (testBump (Real.log (ρ₂ / a)) R hR) (t + Real.log (ρ₂ / a)) ^ 2 ≤
            M ^ 2 := by
          have := hM (t + Real.log (ρ₂ / a)) ⟨by linarith [ht.1], by linarith [ht.2]⟩
          rw [Real.norm_eq_abs] at this
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
        have h2 : Real.exp (2 * -collarKappa ((n : ℝ) + 1 / 2) μ * t) ≤ Real.exp (-(collarKappa ((n : ℝ) + 1 / 2) μ * R / 2)) :=
          Real.exp_le_exp.mpr (by nlinarith)
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      · have : deriv (testBump (Real.log (ρ₂ / a)) R hR) (t + Real.log (ρ₂ / a)) = 0 :=
          deriv_testBump_eq_zero hR (by
            rw [add_sub_cancel_right, abs_lt]; constructor <;> linarith [ht.1])
        rw [this]
        have : 0 ≤ M ^ 2 * Real.exp (-(collarKappa ((n : ℝ) + 1 / 2) μ * R / 2)) := by positivity
        simpa using this
    · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  refine hle.trans ?_
  have hπ := Real.pi_pos
  calc 2 * π * (1 / 4 * ((collarKappa ((n : ℝ) + 1 / 2) μ + ((n : ℝ) + 1 / 2)) * (1 / traceWeight ((n : ℝ) + 1 / 2) - 0 ^ 2)) +
        1 / 4 * ∫ t in (0 : ℝ)..Real.log (r₂ / ρ₂), ‖deriv (ψ n) (t + Real.log (ρ₂ / a)) +
          (collarKappa ((n : ℝ) + 1 / 2) μ : ℂ) * ψ n (t + Real.log (ρ₂ / a))‖ ^ 2)
      ≤ 2 * π * (1 / 4 * ((collarKappa ((n : ℝ) + 1 / 2) μ + ((n : ℝ) + 1 / 2)) *
          (1 / traceWeight ((n : ℝ) + 1 / 2) - 0 ^ 2)) +
        1 / 4 * (Real.log (r₂ / ρ₂) * (1 / traceWeight ((n : ℝ) + 1 / 2) *
          (M ^ 2 * Real.exp (-(collarKappa ((n : ℝ) + 1 / 2) μ * R / 2)))))) := by gcongr
    _ = _ := by field_simp; ring


/-- **R3, circle 1: the uniform outside bound.** One `M`, `R` for **all** `τ` with `4|τ| < r₁`. -/
theorem nsOutside_R_upper_fst_uniform (hr₁ : 0 < r₁) (k₁₁ : r₁ < ρ₁) (h₁₂ : ρ₁ < ρ₂)
    (h₂ : ρ₂ < 1 / 4) :
    ∃ M R : ℝ, 0 < R ∧ ∀ (τ : Parameter)
      (Pt : ComplexFibreFiniteFramePartition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts))
      (h₁ : 4 * ‖τ.value‖ < ρ₁), 4 * ‖τ.value‖ < r₁ →
      ∀ μ : ℝ, 0 < μ → ∀ (n : ℤ) (r : Bool),
      ⟪(nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R μ (twoVec (0, n, r)),
          twoVec (0, n, r)⟫_ℝ ≤
        π / 2 * ((collarKappa ((n : ℝ) + 1 / 2) μ - ((n : ℝ) + 1 / 2)) +
          Real.log (ρ₁ / r₁) * M ^ 2 * Real.exp (-(collarKappa ((n : ℝ) + 1 / 2) μ * R / 2))) /
          traceWeight ((n : ℝ) + 1 / 2) := by
  have hρ₁ : 0 < ρ₁ := hr₁.trans k₁₁
  have hx₀ : 0 < Real.log (ρ₁ / r₁) := Real.log_pos ((one_lt_div hr₁).mpr k₁₁)
  have hL₂ : 0 < Real.log (ρ₂ / ρ₁) := Real.log_pos ((one_lt_div hρ₁).mpr h₁₂)
  have hR : 0 < min (Real.log (ρ₁ / r₁)) (Real.log (ρ₂ / ρ₁)) := lt_min hx₀ hL₂
  have hβ := contDiff_testBump (x₀ := Real.log (ρ₁ / r₁)) hR
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Real.log (ρ₁ / r₁))).exists_bound_of_continuousOn
    ((hβ.continuous_deriv (by simp)).continuousOn)
  exact ⟨M, _, hR, fun τ Pt h₁ k₁ => nsOutside_R_upper_fst_of_bound B τ S P e₁ e₂ he₁ he₂ hcharts A
    Pt h₁ h₁₂ h₂ k₁ k₁₁ _ rfl hR M hM⟩

/-- **R3, circle 2: the uniform outside bound.** One `M`, `R` for **all** `τ` with `4|τ| < ρ₁`. -/
theorem nsOutside_R_upper_snd_uniform (hρ₁ : 0 < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)
    (k₂₂ : ρ₂ < r₂) (k₂ : r₂ < 1 / 4) :
    ∃ M R : ℝ, 0 < R ∧ ∀ (τ : Parameter)
      (Pt : ComplexFibreFiniteFramePartition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts))
      (h₁ : 4 * ‖τ.value‖ < ρ₁),
      ∀ μ : ℝ, 0 < μ → ∀ (n : ℤ) (r : Bool),
      ⟪(nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R μ (twoVec (1, n, r)),
          twoVec (1, n, r)⟫_ℝ ≤
        π / 2 * ((collarKappa ((n : ℝ) + 1 / 2) μ + ((n : ℝ) + 1 / 2)) +
          Real.log (r₂ / ρ₂) * M ^ 2 * Real.exp (-(collarKappa ((n : ℝ) + 1 / 2) μ * R / 2))) /
          traceWeight ((n : ℝ) + 1 / 2) := by
  have hρ₂ : 0 < ρ₂ := hρ₁.trans h₁₂
  have hapos : 0 < (ρ₁ + ρ₂) / 2 := by linarith
  have hx₀ : 0 < Real.log (ρ₂ / ((ρ₁ + ρ₂) / 2)) :=
    Real.log_pos ((one_lt_div hapos).mpr (by linarith))
  have hℓ : 0 < Real.log (r₂ / ρ₂) := Real.log_pos ((one_lt_div hρ₂).mpr k₂₂)
  have hR : 0 < min (Real.log (ρ₂ / ((ρ₁ + ρ₂) / 2))) (Real.log (r₂ / ρ₂)) := lt_min hx₀ hℓ
  have hβ := contDiff_testBump (x₀ := Real.log (ρ₂ / ((ρ₁ + ρ₂) / 2))) hR
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := Real.log (ρ₂ / ((ρ₁ + ρ₂) / 2)))
    (b := Real.log (ρ₂ / ((ρ₁ + ρ₂) / 2)) + Real.log (r₂ / ρ₂))).exists_bound_of_continuousOn
    ((hβ.continuous_deriv (by simp)).continuousOn)
  exact ⟨M, _, hR, fun τ Pt h₁ => nsOutside_R_upper_snd_of_bound B τ S P e₁ e₂ he₁ he₂ hcharts A
    Pt h₁ h₁₂ h₂ k₂₂ k₂ _ rfl hR M hM⟩

end NSUpperUniform

end ArithCoh.Jorgenson.Gluing.CollarDtN
