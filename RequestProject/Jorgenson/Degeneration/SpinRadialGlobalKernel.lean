module
public import RequestProject.Jorgenson.Degeneration.SpinRadialCorrectedModeIdentification
public import RequestProject.Jorgenson.Degeneration.SpinRadialKernelPatchTime
public import RequestProject.Archimedean.HeatKernelSchurSpatialComposition

/-! # Genuine original spin radial kernels at every positive time

Finite composition patches the proved literal local Volterra kernels. The
composition theorem is unconditional; no finite receiving support is assumed.
These fixed-mode kernels do not supply mode/length-uniform pointwise estimates.
-/
@[expose] public noncomputable section
open MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder ArithCoh.Archimedean

def spinRadialLocalHeatSchur (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (t : ℝ) (ht : 0 < t)
    (hT : t ≤ spinRadialResidualTime ℓ k) : L2SchurKernel (volume : Measure ℝ) (volume : Measure ℝ) :=
  (radialGaussianSchur t ht).difference (spinRadialCorrectionSchur ℓ k hℓ t ht hT)

theorem spinRadialLocalHeatSchur_operator (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (hT : t ≤ spinRadialResidualTime ℓ (frequency n (1 / 2))) :
    (spinRadialLocalHeatSchur ℓ (frequency n (1 / 2)) hℓ t ht hT).operator = radialModeHeat ℓ hℓ n t := by
  rw [spinRadialLocalHeatSchur, L2SchurKernel.difference_operator]
  exact spinRadialCorrectedOperator_eq_modeHeat ℓ hℓ n ht hT

def radialSchurPositivePower (S : L2SchurKernel (volume : Measure ℝ) (volume : Measure ℝ)) :
    ℕ → L2SchurKernel (volume : Measure ℝ) (volume : Measure ℝ)
  | 0 => S
  | j + 1 => S.spatialComposition (radialSchurPositivePower S j)

theorem radialSchurPositivePower_mode_operator
    (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ) {δ : ℝ} (hδ : 0 < δ)
    (S : L2SchurKernel (volume : Measure ℝ) (volume : Measure ℝ))
    (hS : S.operator = radialModeHeat ℓ hℓ n δ) (j : ℕ) :
    (radialSchurPositivePower S j).operator = radialModeHeat ℓ hℓ n (((j + 1 : ℕ) : ℝ) * δ) := by
  induction j with
  | zero => simpa only [radialSchurPositivePower, Nat.zero_add, Nat.cast_one, one_mul] using hS
  | succ j ih =>
    rw [radialSchurPositivePower, L2SchurKernel.spatialComposition_operator, hS, ih]
    apply ContinuousLinearMap.ext
    intro u
    change radialModeHeat ℓ hℓ n δ (radialModeHeat ℓ hℓ n (((j + 1 : ℕ) : ℝ) * δ) u) = _
    rw [← radialModeHeat_add ℓ hℓ n hδ (mul_pos (by positivity) hδ)]
    apply congrArg (fun r : ℝ => radialModeHeat ℓ hℓ n r u)
    push_cast
    ring

def spinRadialGlobalHeatSchur (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ) (t : ℝ) (ht : 0 < t) :
    L2SchurKernel (volume : Measure ℝ) (volume : Measure ℝ) :=
  radialSchurPositivePower
    (spinRadialLocalHeatSchur ℓ (frequency n (1 / 2)) hℓ
      (radialKernelPatchStep ℓ (frequency n (1 / 2)) t)
      (radialKernelPatchStep_pos ℓ (frequency n (1 / 2)) ht)
      (radialKernelPatchStep_lt ℓ (frequency n (1 / 2)) t).le)
    (radialKernelPatchCount ℓ (frequency n (1 / 2)) t - 1)

theorem spinRadialGlobalHeatSchur_operator (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) :
    (spinRadialGlobalHeatSchur ℓ hℓ n t ht).operator = radialModeHeat ℓ hℓ n t := by
  let k := frequency n (1 / 2)
  let N := radialKernelPatchCount ℓ k t
  let δ := radialKernelPatchStep ℓ k t
  let S := spinRadialLocalHeatSchur ℓ k hℓ δ
    (radialKernelPatchStep_pos ℓ k ht) (radialKernelPatchStep_lt ℓ k t).le
  have hS : S.operator = radialModeHeat ℓ hℓ n δ :=
    spinRadialLocalHeatSchur_operator ℓ hℓ n (radialKernelPatchStep_pos ℓ k ht)
      (radialKernelPatchStep_lt ℓ k t).le
  have hh := radialSchurPositivePower_mode_operator ℓ hℓ n (radialKernelPatchStep_pos ℓ k ht) S hS (N - 1)
  have hn : 1 ≤ N := Nat.succ_le_of_lt (radialKernelPatchCount_pos ℓ k t)
  have he : (((N - 1 + 1 : ℕ) : ℝ) * δ) = t := by
    rw [Nat.sub_add_cancel hn]
    exact radialKernelPatchStep_total ℓ k t
  rw [he] at hh
  exact hh

def spinRadialGlobalKernel (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ) (t x y : ℝ) : ℂ :=
  if ht : 0 < t then (spinRadialGlobalHeatSchur ℓ hℓ n t ht).kernel x y else 0

/-- Every original spin half-mode has a constructed literal radial integral kernel
for EVERY positive time and EVERY L² input. No kernel-identification premise. -/
theorem radialModeHeat_global_kernel (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (u : RadialL2) :
    (radialModeHeat ℓ hℓ n t u : ℝ → ℂ) =ᵐ[volume]
      fun x => ∫ y, spinRadialGlobalKernel ℓ hℓ n t x y * u y := by
  have hh := (spinRadialGlobalHeatSchur ℓ hℓ n t ht).coeFn_toL2 u
  change ((spinRadialGlobalHeatSchur ℓ hℓ n t ht).operator u : ℝ → ℂ) =ᵐ[volume] _ at hh
  simpa only [spinRadialGlobalHeatSchur_operator ℓ hℓ n ht, spinRadialGlobalKernel, dif_pos ht] using hh

theorem spinRadialGlobalKernel_measurable (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) :
    Measurable (fun p : ℝ × ℝ => spinRadialGlobalKernel ℓ hℓ n t p.1 p.2) := by
  simpa only [spinRadialGlobalKernel, dif_pos ht] using (spinRadialGlobalHeatSchur ℓ hℓ n t ht).measurable

theorem spinRadialGlobalKernel_row_integrable (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (spinRadialGlobalKernel ℓ hℓ n t x) := by
  change Integrable (fun y => spinRadialGlobalKernel ℓ hℓ n t x y)
  simpa only [spinRadialGlobalKernel, dif_pos ht] using (spinRadialGlobalHeatSchur ℓ hℓ n t ht).kernel_row_integrable x

theorem spinRadialGlobalKernel_column_integrable (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)
    {t : ℝ} (ht : 0 < t) (y : ℝ) :
    Integrable (fun x => spinRadialGlobalKernel ℓ hℓ n t x y) := by
  simpa only [spinRadialGlobalKernel, dif_pos ht] using (spinRadialGlobalHeatSchur ℓ hℓ n t ht).kernel_column_integrable y

end ArithCoh.Jorgenson.Degeneration.Spin
