module

public import RequestProject.Archimedean.ChartHeatNestedDiskCutoff
public import RequestProject.Archimedean.ChartHeatOriginalFirstCorrectionAsymptotic
public import RequestProject.Archimedean.ChartHeatOriginalSecondCorrectionAsymptotic

/-! Actual local correction bounds with a constructed nested-disk cutoff.
The squared internal cutoffs are exactly those produced by composing the
source/target-localized Q and unit residual kernels. The differential
residual of a cutoff Q additionally contains its cutoff commutator terms. -/

@[expose] public noncomputable section

open TopologicalSpace Set Metric MeasureTheory
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

def chartHeatDiskFirstCorrection (A H ψ : ℂ → ℝ) (t : ℝ) (x : ℂ) : ℂ :=
  chartHeatCutoffFirstDiagonalCorrection A H (fun _ z => (ψ z : ℂ)^2) t x

def chartHeatDiskSecondCorrection (A H ψ : ℂ → ℝ) (t : ℝ) (x : ℂ) : ℂ :=
  chartHeatCutoffSecondDiagonalCorrection A H
    (fun _ _ z y => (ψ z : ℂ)^2 * (ψ y : ℂ)^2) t x

theorem exists_chartHeatNestedDiskCorrectionBounds
    {Ω : Opens ℂ} {A H : ℂ → ℝ} (hA : ContDiffOn ℝ ∞ A Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hApos : ∀ z ∈ Ω, 0 < A z)
    (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {r R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) (hgap : r < R) :
    ∃ ψ : 𝓓((⟨ball z₀ R, isOpen_ball⟩ : Opens ℂ), ℝ),
      (∀ z : ℂ, ‖ψ z‖ ≤ 1) ∧
      (∀ x ∈ closedBall z₀ r, ψ x = 1) ∧
      ∃ C ≥ 0, ∀ x ∈ closedBall z₀ r, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ‖chartHeatDiskFirstCorrection A H ψ (ε^2) x -
          chartHeatFirstDiagonalConstantNormalized A H x‖ +
        ‖chartHeatDiskSecondCorrection A H ψ (ε^2) x -
          chartHeatSecondDiagonalConstantNormalized A H x‖ ≤ C*ε := by
  obtain ⟨d,hd,ψ,hψ,hψsupport,hψdefect⟩ := exists_chartHeatNestedDiskCutoff z₀ hgap
  obtain ⟨C₁,hC₁,hfirst⟩ := exists_chartHeatOriginalFirstCorrectionAsymptotic
    hA hH hApos hHpos hKΩ hd
  obtain ⟨C₂,hC₂,hsecond⟩ := exists_chartHeatOriginalSecondCorrectionAsymptotic
    hA hH hApos hHpos hKΩ hd
  have hψone (x : ℂ) (hx : x ∈ closedBall z₀ r) : ψ x = 1 := by
    by_contra h
    have hd0 := hψdefect x hx x h
    simp only [sub_self, norm_zero] at hd0
    exact (not_le_of_gt hd) hd0
  refine ⟨ψ,hψ,hψone,C₁+C₂,add_nonneg hC₁ hC₂,?_⟩
  intro x hx ε hε hε1
  have hxR : x ∈ closedBall z₀ R := le_trans hx hgap.le
  have hψm : Measurable ψ := ψ.contDiff.continuous.measurable
  have hsq (z : ℂ) : ‖(ψ z : ℂ)^2‖ ≤ 1 := by
    calc
      _ = ‖ψ z‖^2 := by rw [norm_pow, Complex.norm_real]
      _ ≤ (1 : ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) (hψ z) 2
      _ = 1 := by norm_num
  have hsqsupport (z : ℂ) (hz : (ψ z : ℂ)^2 ≠ 0) : z ∈ closedBall z₀ R := by
    apply hψsupport z
    intro hzero
    apply hz
    simp only [hzero, Complex.ofReal_zero, zero_pow (by decide : 2 ≠ 0)]
  have hsqdefect (z : ℂ) (hz : (ψ z : ℂ)^2 ≠ 1) : d ≤ ‖z-x‖ := by
    apply hψdefect x hx z
    intro hone
    apply hz
    simp only [hone, Complex.ofReal_one, one_pow]
  have hm₁ : Measurable (fun z : ℝ × ℂ => (ψ z.2 : ℂ)^2) := by fun_prop
  obtain ⟨hi₁,hb₁⟩ := hfirst x hxR ε hε hε1
    (fun z : ℝ × ℂ => (ψ z.2 : ℂ)^2) hm₁
    (fun _ _ z => hsq z) (fun _ _ z => hsqsupport z) (fun _ _ z => hsqdefect z)
  have hm₂ : Measurable (fun z : (ℝ × ℝ) × (ℂ × ℂ) =>
      (ψ z.2.1 : ℂ)^2 * (ψ z.2.2 : ℂ)^2) := by fun_prop
  have hpair (z y : ℂ) : ‖(ψ z : ℂ)^2 * (ψ y : ℂ)^2‖ ≤ 1 := by
    rw [norm_mul]
    calc
      _ ≤ (1 : ℝ)*1 := mul_le_mul (hsq z) (hsq y) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul _
  have hpairsupport (z y : ℂ) (hzy : (ψ z : ℂ)^2 * (ψ y : ℂ)^2 ≠ 0) :
      z ∈ closedBall z₀ R ∧ y ∈ closedBall z₀ R :=
    ⟨hsqsupport z (mul_ne_zero_iff.mp hzy).1, hsqsupport y (mul_ne_zero_iff.mp hzy).2⟩
  have hpairdefect (z y : ℂ) (hzy : (ψ z : ℂ)^2 * (ψ y : ℂ)^2 ≠ 1) :
      d ≤ ‖z-x‖ ∨ d ≤ ‖y-x‖ := by
    by_cases hz : (ψ z : ℂ)^2 = 1
    · right
      apply hsqdefect y
      intro hy
      exact hzy (by rw [hz,hy,one_mul])
    · exact Or.inl (hsqdefect z hz)
  obtain ⟨hi₂,hb₂⟩ := hsecond x hxR ε hε hε1
    (fun z : (ℝ × ℝ) × (ℂ × ℂ) => (ψ z.2.1 : ℂ)^2 * (ψ z.2.2 : ℂ)^2) hm₂
    (fun _ _ _ _ z y => hpair z y)
    (fun _ _ _ _ z y => hpairsupport z y)
    (fun _ _ _ _ z y => hpairdefect z y)
  calc
    _ ≤ C₁*ε+C₂*ε := add_le_add hb₁ hb₂
    _ = _ := by ring

end ArithCoh.Archimedean
