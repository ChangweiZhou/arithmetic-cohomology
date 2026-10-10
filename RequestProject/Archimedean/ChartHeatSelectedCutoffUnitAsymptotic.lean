module

public import RequestProject.Archimedean.ChartHeatRetainedUnitDiagonalAsymptotic

/-! The retained-unit expansion for the already selected cutoff. This keeps
the same cutoff available for the differential-residual comparison and full
local Volterra series, without choosing another existential witness. -/

@[expose] public noncomputable section

open TopologicalSpace Set Metric MeasureTheory
open scoped ContDiff

namespace ArithCoh.Archimedean

theorem exists_chartHeatSelectedCutoffUnitAsymptotic
    {Ω : Opens ℂ} {A H : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hApos : ∀ z ∈ Ω, 0 < A z)
    (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {r R d : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) (hrR : r ≤ R) (hd : 0 < d)
    (ψ : ℂ → ℝ) (hψm : Measurable ψ) (hψ : ∀ z : ℂ, ‖ψ z‖ ≤ 1)
    (hsupport : ∀ z : ℂ, ψ z ≠ 0 → z ∈ closedBall z₀ R)
    (hsep : ∀ x ∈ closedBall z₀ r, ∀ z : ℂ, ψ z ≠ 1 → d ≤ ‖z-x‖) :
    ∃ C ≥ 0, ∀ x ∈ closedBall z₀ r, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ‖chartHeatRetainedUnitDiagonal A H ψ (ε^2) x -
        (((Real.pi*(ε^2)*H x : ℝ) : ℂ)⁻¹ + chartHeatDiagonalCorrectionConstant A H x)‖ ≤ C*ε := by
  obtain ⟨C₁,hC₁,hfirst⟩ :=
    exists_chartHeatOriginalFirstCorrectionAsymptotic hA hH hApos hHpos hKΩ hd
  obtain ⟨C₂,hC₂,hsecond⟩ :=
    exists_chartHeatOriginalSecondCorrectionAsymptotic hA hH hApos hHpos hKΩ hd
  have hsq (z : ℂ) : ‖(ψ z : ℂ)^2‖ ≤ 1 := by
    calc
      _ = ‖ψ z‖^2 := by rw [norm_pow,Complex.norm_real]
      _ ≤ (1 : ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) (hψ z) 2
      _ = 1 := by norm_num
  have hsqsupport (z : ℂ) (hz : (ψ z : ℂ)^2 ≠ 0) : z ∈ closedBall z₀ R := by
    apply hsupport z
    intro hzero
    apply hz
    simp only [hzero,Complex.ofReal_zero,zero_pow (by decide : 2 ≠ 0)]
  have hm₁ : Measurable (fun z : ℝ × ℂ => (ψ z.2 : ℂ)^2) := by fun_prop
  have hm₂ : Measurable (fun z : (ℝ × ℝ) × (ℂ × ℂ) =>
      (ψ z.2.1 : ℂ)^2*(ψ z.2.2 : ℂ)^2) := by fun_prop
  have hpair (z y : ℂ) : ‖(ψ z : ℂ)^2*(ψ y : ℂ)^2‖ ≤ 1 := by
    rw [norm_mul]
    calc
      _ ≤ (1 : ℝ)*1 := mul_le_mul (hsq z) (hsq y) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul _
  have hpairsupport (z y : ℂ) (hzy : (ψ z : ℂ)^2*(ψ y : ℂ)^2 ≠ 0) :
      z ∈ closedBall z₀ R ∧ y ∈ closedBall z₀ R :=
    ⟨hsqsupport z (mul_ne_zero_iff.mp hzy).1,hsqsupport y (mul_ne_zero_iff.mp hzy).2⟩
  refine ⟨C₁+C₂,add_nonneg hC₁ hC₂,?_⟩
  intro x hx ε hε hε1
  have hxR : x ∈ closedBall z₀ R := le_trans hx hrR
  have hsqdefect (z : ℂ) (hz : (ψ z : ℂ)^2 ≠ 1) : d ≤ ‖z-x‖ := by
    apply hsep x hx z
    intro hone
    exact hz (by simp only [hone,Complex.ofReal_one,one_pow])
  have hpairdefect (z y : ℂ) (hzy : (ψ z : ℂ)^2*(ψ y : ℂ)^2 ≠ 1) :
      d ≤ ‖z-x‖ ∨ d ≤ ‖y-x‖ := by
    by_cases hz : (ψ z : ℂ)^2 = 1
    · right
      apply hsqdefect y
      intro hy
      exact hzy (by rw [hz,hy,one_mul])
    · exact Or.inl (hsqdefect z hz)
  obtain ⟨hi₁,hb₁⟩ := hfirst x hxR ε hε hε1
    (fun z : ℝ × ℂ => (ψ z.2 : ℂ)^2) hm₁
    (fun _ _ z => hsq z) (fun _ _ z => hsqsupport z) (fun _ _ z => hsqdefect z)
  obtain ⟨hi₂,hb₂⟩ := hsecond x hxR ε hε hε1
    (fun z : (ℝ × ℝ) × (ℂ × ℂ) => (ψ z.2.1 : ℂ)^2*(ψ z.2.2 : ℂ)^2) hm₂
    (fun _ _ _ _ z y => hpair z y)
    (fun _ _ _ _ z y => hpairsupport z y)
    (fun _ _ _ _ z y => hpairdefect z y)
  have hQ := chartHeatUnitFrozenKernel_diagonal A H x
    (hApos x (hKΩ hxR)).ne' (hHpos x (hKΩ hxR)).ne' (sq_pos_of_pos hε).ne'
  rw [← hQ]
  calc
    _ = ‖-(chartHeatDiskFirstCorrection A H ψ (ε^2) x -
          chartHeatFirstDiagonalConstantNormalized A H x) +
        (chartHeatDiskSecondCorrection A H ψ (ε^2) x -
          chartHeatSecondDiagonalConstantNormalized A H x)‖ := by
      congr 1
      unfold chartHeatRetainedUnitDiagonal chartHeatDiagonalCorrectionConstant
      ring
    _ ≤ ‖chartHeatDiskFirstCorrection A H ψ (ε^2) x -
          chartHeatFirstDiagonalConstantNormalized A H x‖ +
        ‖chartHeatDiskSecondCorrection A H ψ (ε^2) x -
          chartHeatSecondDiagonalConstantNormalized A H x‖ := by
      simpa only [norm_neg] using norm_add_le
        (-(chartHeatDiskFirstCorrection A H ψ (ε^2) x - chartHeatFirstDiagonalConstantNormalized A H x))
        (chartHeatDiskSecondCorrection A H ψ (ε^2) x - chartHeatSecondDiagonalConstantNormalized A H x)
    _ ≤ C₁*ε+C₂*ε := add_le_add hb₁ hb₂
    _ = _ := by ring

end ArithCoh.Archimedean
