module
public import RequestProject.Jorgenson.Degeneration.SpinRadialGlobalKernel

/-! # Produced fixed-parameter bounds for the genuine spin radial kernels

The constants here depend on length and angular mode. They do not claim the
uniform degeneration estimates needed for the full geometric heat kernel.
-/
@[expose] public noncomputable section
open MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder ArithCoh.Archimedean

def spinRadialLocalKernelBound (ℓ k t : ℝ) : ℝ :=
  1 / Real.sqrt t + (4 * spinRadialResidualConstant ℓ k / Real.sqrt t) *
    (1 - 2 * Real.pi * spinRadialResidualConstant ℓ k * Real.sqrt t)⁻¹

theorem spinRadialLocalKernelBound_nonneg (ℓ k : ℝ) {t : ℝ}
    (ht : 0 < t) (hT : t ≤ spinRadialResidualTime ℓ k) :
    0 ≤ spinRadialLocalKernelBound ℓ k t := by
  have hden := sub_pos.mpr (spinRadialResidual_small ℓ k hT)
  have hC := spinRadialResidualConstant_pos ℓ k
  unfold spinRadialLocalKernelBound
  positivity

theorem spinRadialLocalHeatSchur_sup (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (hT : t ≤ spinRadialResidualTime ℓ k) (x y : ℝ) :
    ‖(spinRadialLocalHeatSchur ℓ k hℓ t ht hT).kernel x y‖ ≤
      spinRadialLocalKernelBound ℓ k t := by
  have htail := norm_measureHeatParametrixTail_le volume zero_le_one
    (spinRadialResidualConstant_pos ℓ k).le spinRadialFreeGaussian_envelope
    (spinRadialResidual_envelope ℓ k hℓ) 0 ht (hT.trans (min_le_left _ _))
    (spinRadialResidual_small ℓ k hT) x y
  simp only [pow_zero, mul_one] at htail
  change ‖(radialGaussianKernel t x y : ℂ) - _‖ ≤ _
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · simpa only [one_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (radialGaussianKernel_nonneg t x y)] using
      radialGaussianKernel_le_inv_sqrt ht x y
  · exact htail

theorem radialSchurPositivePower_column (S : L2SchurKernel (volume : Measure ℝ)
    (volume : Measure ℝ)) (j : ℕ) :
    (radialSchurPositivePower S j).columnConstant = S.columnConstant ^ (j + 1) := by
  induction j with
  | zero => simp [radialSchurPositivePower]
  | succ j ih =>
    change S.columnConstant * (radialSchurPositivePower S j).columnConstant = _
    rw [ih, pow_succ]
    ring

theorem radialSchurPositivePower_sup (S : L2SchurKernel (volume : Measure ℝ)
    (volume : Measure ℝ)) {M : ℝ} (hM : 0 ≤ M)
    (hS : ∀ x y, ‖S.kernel x y‖ ≤ M) (j : ℕ) (x y : ℝ) :
    ‖(radialSchurPositivePower S j).kernel x y‖ ≤ M * S.columnConstant ^ j := by
  cases j with
  | zero => simpa [radialSchurPositivePower] using hS x y
  | succ j =>
    change ‖(S.spatialComposition (radialSchurPositivePower S j)).kernel x y‖ ≤ _
    simpa only [radialSchurPositivePower_column] using
      S.spatialComposition_sup_bound (radialSchurPositivePower S j) hM hS x y

def spinRadialGlobalKernelBound (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    (t : ℝ) (ht : 0 < t) : ℝ :=
  let k := frequency n (1 / 2)
  let δ := radialKernelPatchStep ℓ k t
  let S := spinRadialLocalHeatSchur ℓ k hℓ δ (radialKernelPatchStep_pos ℓ k ht)
    (radialKernelPatchStep_lt ℓ k t).le
  spinRadialLocalKernelBound ℓ k δ * S.columnConstant ^ (radialKernelPatchCount ℓ k t - 1)

theorem spinRadialGlobalKernelBound_nonneg (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) : 0 ≤ spinRadialGlobalKernelBound ℓ hℓ n t ht := by
  unfold spinRadialGlobalKernelBound
  exact mul_nonneg (spinRadialLocalKernelBound_nonneg _ _
    (radialKernelPatchStep_pos _ _ ht) (radialKernelPatchStep_lt _ _ _).le)
    (pow_nonneg (L2SchurKernel.columnConstant_nonneg _) _)

theorem spinRadialGlobalKernel_sup (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ‖spinRadialGlobalKernel ℓ hℓ n t x y‖ ≤ spinRadialGlobalKernelBound ℓ hℓ n t ht := by
  simp only [spinRadialGlobalKernel, dif_pos ht]
  exact radialSchurPositivePower_sup _
    (spinRadialLocalKernelBound_nonneg _ _ (radialKernelPatchStep_pos _ _ ht)
      (radialKernelPatchStep_lt _ _ _).le)
    (spinRadialLocalHeatSchur_sup _ _ hℓ (radialKernelPatchStep_pos _ _ ht)
      (radialKernelPatchStep_lt _ _ _).le) _ x y

end ArithCoh.Jorgenson.Degeneration.Spin
