module

public import RequestProject.Archimedean.ChartFrozenResidualPolynomialBound
public import RequestProject.Archimedean.ChartCompactMetricLipschitz

/-! Every constant needed by the residual estimate is obtained from the
actual smooth positive chart metrics and the genuine compact target test.
The common compact set is arbitrary; it need not be convex or a disk. -/

@[expose] public noncomputable section

open Set TopologicalSpace
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

structure ChartCompactResidualCoefficientBounds {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (θ : 𝓓(Ω, ℂ)) (S : Set ℂ) (α M : ℝ) : Prop where
  metric_lower : ∀ x ∈ S, α ≤ A x
  metric_upper : ∀ x ∈ S, A x ≤ M
  inverse_upper : ∀ x ∈ S, ‖(A x : ℂ)⁻¹‖ ≤ M
  logDerivative_upper : ∀ x ∈ S, ‖chartHeatLogMetricDerivative H x‖ ≤ M
  metric_lipschitz : ∀ x ∈ S, ∀ y ∈ S, ‖A x - A y‖ ≤ M * ‖x - y‖
  cutoff_upper : ∀ x, ‖θ x‖ ≤ M
  laplacian_upper : ∀ x, ‖chartWeightedLaplacianCoefficient A H θ x‖ ≤ M
  partial_upper : ∀ x, ‖chartLocalDpartial θ x‖ ≤ M
  dbar_upper : ∀ x, ‖localDbar θ x‖ ≤ M

theorem exists_chartCompactResidualCoefficientBounds {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ x ∈ Ω, 0 < A x) (hHpos : ∀ x ∈ Ω, 0 < H x)
    (θ : 𝓓(Ω, ℂ)) {S : Set ℂ} (hS : IsCompact S) (hsub : S ⊆ Ω) :
    ∃ α > 0, ∃ M > 0, ChartCompactResidualCoefficientBounds A H θ S α M := by
  have hlow : ∃ α > 0, ∀ x ∈ S, α ≤ A x := by
    rcases S.eq_empty_or_nonempty with hzero | hne
    · exact ⟨1, zero_lt_one, by simp [hzero]⟩
    · obtain ⟨x, hx, hmin⟩ := hS.exists_isMinOn hne (hA.continuousOn.mono hsub)
      exact ⟨A x, hApos x (hsub hx), hmin⟩
  obtain ⟨α, hα, hlo⟩ := hlow
  obtain ⟨B₀, hB₀⟩ := hS.exists_bound_of_continuousOn (hA.continuousOn.mono hsub)
  have hInv : ContinuousOn (fun x => (A x : ℂ)⁻¹) S := by
    intro x hx
    exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp x
      (hA.contDiffAt (Ω.isOpen.mem_nhds (hsub hx)))).inv
      (Complex.ofReal_ne_zero.mpr (hApos x (hsub hx)).ne')).continuousAt.continuousWithinAt
  obtain ⟨B₁, hB₁⟩ := hS.exists_bound_of_continuousOn hInv
  have hD : ContinuousOn (chartHeatLogMetricDerivative H) S := by
    intro x hx
    exact (contDiffAt_chartHeatLogMetricDerivative
      (hH.contDiffAt (Ω.isOpen.mem_nhds (hsub hx)))
      (hHpos x (hsub hx)).ne').continuousAt.continuousWithinAt
  obtain ⟨B₂, hB₂⟩ := hS.exists_bound_of_continuousOn hD
  obtain ⟨B₃, hB₃⟩ := θ.hasCompactSupport.exists_bound_of_continuous θ.contDiff.continuous
  let Lθ := chartWeightedDbarAdjointTest A H hA hH hApos hHpos (chartDbar Ω θ)
  obtain ⟨B₄, hB₄⟩ := Lθ.hasCompactSupport.exists_bound_of_continuous Lθ.contDiff.continuous
  obtain ⟨B₅, hB₅⟩ := (chartDpartial Ω θ).hasCompactSupport.exists_bound_of_continuous
    (chartDpartial Ω θ).contDiff.continuous
  obtain ⟨B₆, hB₆⟩ := (chartDbar Ω θ).hasCompactSupport.exists_bound_of_continuous
    (chartDbar Ω θ).contDiff.continuous
  obtain ⟨L, hL, hLip⟩ := exists_chartCompactMetric_lipschitz hA hS hsub
  let M : ℝ := 1 + |B₀| + |B₁| + |B₂| + |B₃| + |B₄| + |B₅| + |B₆| + L
  have hM : 0 < M := by dsimp [M]; positivity
  have hb₀ : B₀ ≤ M := by
    dsimp [M]
    linarith [le_abs_self B₀, abs_nonneg B₁,
      abs_nonneg B₂, abs_nonneg B₃, abs_nonneg B₄, abs_nonneg B₅, abs_nonneg B₆]
  have hb₁ : B₁ ≤ M := by
    dsimp [M]
    linarith [le_abs_self B₁, abs_nonneg B₀,
      abs_nonneg B₂, abs_nonneg B₃, abs_nonneg B₄, abs_nonneg B₅, abs_nonneg B₆]
  have hb₂ : B₂ ≤ M := by
    dsimp [M]
    linarith [le_abs_self B₂, abs_nonneg B₀,
      abs_nonneg B₁, abs_nonneg B₃, abs_nonneg B₄, abs_nonneg B₅, abs_nonneg B₆]
  have hb₃ : B₃ ≤ M := by
    dsimp [M]
    linarith [le_abs_self B₃, abs_nonneg B₀,
      abs_nonneg B₁, abs_nonneg B₂, abs_nonneg B₄, abs_nonneg B₅, abs_nonneg B₆]
  have hb₄ : B₄ ≤ M := by
    dsimp [M]
    linarith [le_abs_self B₄, abs_nonneg B₀,
      abs_nonneg B₁, abs_nonneg B₂, abs_nonneg B₃, abs_nonneg B₅, abs_nonneg B₆]
  have hb₅ : B₅ ≤ M := by
    dsimp [M]
    linarith [le_abs_self B₅, abs_nonneg B₀,
      abs_nonneg B₁, abs_nonneg B₂, abs_nonneg B₃, abs_nonneg B₄, abs_nonneg B₆]
  have hb₆ : B₆ ≤ M := by
    dsimp [M]
    linarith [le_abs_self B₆, abs_nonneg B₀,
      abs_nonneg B₁, abs_nonneg B₂, abs_nonneg B₃, abs_nonneg B₄, abs_nonneg B₅]
  have hLM : L ≤ M := by
    dsimp [M]
    linarith [abs_nonneg B₀, abs_nonneg B₁, abs_nonneg B₂, abs_nonneg B₃,
      abs_nonneg B₄, abs_nonneg B₅, abs_nonneg B₆]
  refine ⟨α, hα, M, hM, ⟨hlo, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x hx
    exact (Real.le_norm_self (A x)).trans ((hB₀ x hx).trans hb₀)
  · intro x hx
    exact (hB₁ x hx).trans hb₁
  · intro x hx
    exact (hB₂ x hx).trans hb₂
  · intro x hx y hy
    exact (hLip x hx y hy).trans (mul_le_mul_of_nonneg_right hLM (norm_nonneg _))
  · intro x
    exact (hB₃ x).trans hb₃
  · intro x
    exact (hB₄ x).trans hb₄
  · intro x
    exact (hB₅ x).trans hb₅
  · intro x
    exact (hB₆ x).trans hb₆

end ArithCoh.Archimedean
