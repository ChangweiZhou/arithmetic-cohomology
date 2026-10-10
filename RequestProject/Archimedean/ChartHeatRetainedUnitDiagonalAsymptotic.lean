module

public import RequestProject.Archimedean.ChartHeatNestedDiskCorrectionBounds
public import RequestProject.Archimedean.ChartHeatLogarithmicDiagonalCoefficient

/-! The actual three retained local unit-residual terms have a uniform
two-term diagonal expansion on the inner disk. The smooth cutoff is
constructed, and both correction errors come from the actual metric proofs.
The cutoff differential commutator, full Volterra tail, and global heat
identification are separate from this retained unit-residual expression. -/

@[expose] public noncomputable section

open TopologicalSpace Set Metric MeasureTheory
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

def chartHeatRetainedUnitDiagonal (A H ψ : ℂ → ℝ) (t : ℝ) (x : ℂ) : ℂ :=
  chartCutoffFrozenHeatKernel A H (fun _ => 1) t x x -
    chartHeatDiskFirstCorrection A H ψ t x + chartHeatDiskSecondCorrection A H ψ t x

theorem chartHeatUnitFrozenKernel_diagonal (A H : ℂ → ℝ) (x : ℂ) {t : ℝ}
    (ha : A x ≠ 0) (hh : H x ≠ 0) (ht : t ≠ 0) :
    chartCutoffFrozenHeatKernel A H (fun _ => 1) t x x =
      ((Real.pi*t*H x : ℝ) : ℂ)⁻¹ := by
  unfold chartCutoffFrozenHeatKernel chartFrozenHeatGaussian
  simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
    Real.exp_zero, mul_one, one_mul]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr ha, Complex.ofReal_ne_zero.mpr hh,
    Complex.ofReal_ne_zero.mpr ht, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  <;> ring

theorem exists_chartHeatRetainedUnitDiagonalAsymptotic
    {Ω : Opens ℂ} {A H : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hApos : ∀ z ∈ Ω, 0 < A z)
    (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {r R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) (hgap : r < R) :
    ∃ ψ : 𝓓((⟨ball z₀ R, isOpen_ball⟩ : Opens ℂ), ℝ),
      (∀ z : ℂ, ‖ψ z‖ ≤ 1) ∧ (∀ x ∈ closedBall z₀ r, ψ x = 1) ∧
      ∃ C ≥ 0, ∀ x ∈ closedBall z₀ r, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ‖chartHeatRetainedUnitDiagonal A H ψ (ε^2) x -
          (((Real.pi*(ε^2)*H x : ℝ) : ℂ)⁻¹ + chartHeatDiagonalCorrectionConstant A H x)‖ ≤ C*ε := by
  obtain ⟨ψ,hψ,hψone,C,hC,hbound⟩ :=
    exists_chartHeatNestedDiskCorrectionBounds hA hH hApos hHpos hKΩ hgap
  refine ⟨ψ,hψ,hψone,C,hC,?_⟩
  intro x hx ε hε hε1
  have hxR : x ∈ closedBall z₀ R := le_trans hx hgap.le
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
    _ ≤ ‖-(chartHeatDiskFirstCorrection A H ψ (ε^2) x -
          chartHeatFirstDiagonalConstantNormalized A H x)‖ +
        ‖chartHeatDiskSecondCorrection A H ψ (ε^2) x -
          chartHeatSecondDiagonalConstantNormalized A H x‖ := norm_add_le _ _
    _ ≤ C*ε := by rw [norm_neg]; exact hbound x hx ε hε hε1

theorem exists_chartHeatRetainedUnitDiagonalLogarithmicAsymptotic
    {Ω : Opens ℂ} {A H : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hApos : ∀ z ∈ Ω, 0 < A z)
    (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {r R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) (hgap : r < R) :
    ∃ ψ : 𝓓((⟨ball z₀ R, isOpen_ball⟩ : Opens ℂ), ℝ),
      (∀ z : ℂ, ‖ψ z‖ ≤ 1) ∧ (∀ x ∈ closedBall z₀ r, ψ x = 1) ∧
      ∃ C ≥ 0, ∀ x ∈ closedBall z₀ r, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ‖chartHeatRetainedUnitDiagonal A H ψ (ε^2) x -
          (((Real.pi*(ε^2)*H x : ℝ) : ℂ)⁻¹ +
            (-(chartHeatMetricJetLaplacian (fun y => Real.log (A y)) x : ℂ) /
              ((24*Real.pi*A x*H x : ℝ) : ℂ) -
            chartHeatLogMetricJetDbar H x / ((2*Real.pi*A x*H x : ℝ) : ℂ)))‖ ≤ C*ε := by
  obtain ⟨ψ,hψ,hψone,C,hC,hbound⟩ :=
    exists_chartHeatRetainedUnitDiagonalAsymptotic hA hH hApos hHpos hKΩ hgap
  refine ⟨ψ,hψ,hψone,C,hC,?_⟩
  intro x hx ε hε hε1
  have hxR : x ∈ closedBall z₀ R := le_trans hx hgap.le
  rw [← chartHeatDiagonalCorrectionConstant_eq_logarithmic_metric_jets
    hA hH hApos hHpos hKΩ hxR]
  exact hbound x hx ε hε hε1

end ArithCoh.Archimedean
