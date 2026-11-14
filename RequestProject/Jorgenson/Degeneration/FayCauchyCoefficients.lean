module

public import RequestProject.Jorgenson.Degeneration.FayCoefficientOperator
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Normed.Group.Bounded

/-! # Fixed Cauchy kernels produce the infinite sewing coefficients

The matrix columns are actual double-circle Cauchy integrals of a fixed
regular kernel, rather than arbitrary parameter-dependent operators. The
Cauchy integral estimate gives their column-growth bound, uniformly in the
output Taylor index. This supplies the operator construction's hypotheses
from a single fixed-kernel bound on a compact product of circles.

The normalized third-kind kernel on the actual fixed surface must still be
constructed in the shared differential interface and identified with this
regular kernel; no varying differential or Fay asymptotic is assumed here.
-/

@[expose] public noncomputable section

open Set Topology Complex
open scoped Interval

namespace ArithCoh.Jorgenson.Degeneration.Fay

/-- An actual normalized Cauchy coefficient on the circle of radius r. -/
def circleCoefficient (f : ℂ → ℂ) (r : ℝ) (n : ℕ) : ℂ :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(0, r), f z / z ^ (n + 1)

theorem circleCoefficient_norm (f : ℂ → ℂ) {r M : ℝ} (hr : 0 < r)
    (hf : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖f z‖ ≤ M) (n : ℕ) :
    ‖circleCoefficient f r n‖ ≤ M / r ^ n := by
  have h := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le (c := (0 : ℂ))
    (C := M / r ^ (n + 1)) (f := fun z => f z / z ^ (n + 1)) (by
      intro z hz
      have hn : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      rw [norm_div, norm_pow, hn]
      exact (div_le_div_iff_of_pos_right (pow_pos hr _)).mpr (hf z hz))
  change ‖circleCoefficient f r n‖ ≤ _ at h
  have he : r * (M / r ^ (n + 1)) = M / r ^ n := by
    rw [pow_succ]
    field_simp [hr.ne']
  rwa [he] at h

/-- Regularized kernel's coefficient at output branch/index (i,k) and
pole branch/index (j,n+1), read by actual double Cauchy integrals. -/
def fixedKernelCoefficient (H : Fin 2 → Fin 2 → ℂ → ℂ → ℂ) (ρ : ℝ)
    (j : Fin 2) (n : ℕ) (i : CoeffIndex) : ℂ :=
  circleCoefficient (fun z => circleCoefficient (H i.1 j z) ρ (n + 1)) 1 i.2

theorem fixedKernelCoefficient_norm (H : Fin 2 → Fin 2 → ℂ → ℂ → ℂ)
    {ρ M : ℝ} (hρ : 0 < ρ)
    (hH : ∀ i j z, z ∈ Metric.sphere (0 : ℂ) 1 →
      ∀ w ∈ Metric.sphere (0 : ℂ) ρ, ‖H i j z w‖ ≤ M) (j : Fin 2) (n : ℕ) (i : CoeffIndex) :
    ‖fixedKernelCoefficient H ρ j n i‖ ≤ M / ρ ^ (n + 1) := by
  have h := circleCoefficient_norm (fun z => circleCoefficient (H i.1 j z) ρ (n + 1))
    (by norm_num : (0 : ℝ) < 1)
    (fun z hz => circleCoefficient_norm (H i.1 j z) hρ (hH i.1 j z hz) (n + 1)) i.2
  simpa only [fixedKernelCoefficient, one_pow, div_one] using h

/-- Actual kernel columns for the infinite sewing operator, with their
growth bound proved by two Cauchy integral estimates. -/
def KernelColumns.ofCauchyKernel (H : Fin 2 → Fin 2 → ℂ → ℂ → ℂ)
    (ρ M : ℝ) (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hH : ∀ i j z, z ∈ Metric.sphere (0 : ℂ) 1 →
      ∀ w ∈ Metric.sphere (0 : ℂ) ρ, ‖H i j z w‖ ≤ M) : KernelColumns where
  value := fixedKernelCoefficient H ρ
  C := M / ρ
  R := ρ⁻¹
  nonneg_C := div_nonneg hM hρ.le
  nonneg_R := inv_nonneg.mpr hρ.le
  bound j n i := by
    have h := fixedKernelCoefficient_norm H hρ hH j n i
    have he : M / ρ ^ (n + 1) = (M / ρ) * (ρ⁻¹) ^ n := by
      rw [pow_succ, inv_pow]
      field_simp [hρ.ne']
    rwa [he] at h

/-- Continuity on the fixed compact product of circles gives one uniform
kernel bound over all four branch pairs. No bound is assumed of a varying
surface or of a sewing solution. -/
theorem exists_fixedKernel_bound (H : Fin 2 → Fin 2 → ℂ → ℂ → ℂ) (ρ : ℝ)
    (hH : ∀ i j, ContinuousOn (fun p : ℂ × ℂ => H i j p.1 p.2)
      (Metric.sphere (0 : ℂ) 1 ×ˢ Metric.sphere (0 : ℂ) ρ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i j z, z ∈ Metric.sphere (0 : ℂ) 1 →
      ∀ w ∈ Metric.sphere (0 : ℂ) ρ, ‖H i j z w‖ ≤ M := by
  classical
  have hb : ∀ i j : Fin 2, ∃ M : ℝ, ∀ p ∈
      Metric.sphere (0 : ℂ) 1 ×ˢ Metric.sphere (0 : ℂ) ρ, ‖H i j p.1 p.2‖ ≤ M :=
    fun i j => ((isCompact_sphere (0 : ℂ) 1).prod (isCompact_sphere (0 : ℂ) ρ)).exists_bound_of_continuousOn (hH i j)
  choose M hM using hb
  let B : ℝ := ∑ i : Fin 2, ∑ j : Fin 2, |M i j|
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg (M i j)))
  refine ⟨B, hB, ?_⟩
  intro i j z hz w hw
  apply (hM i j (z, w) ⟨hz, hw⟩).trans
  apply (le_abs_self (M i j)).trans
  apply (Finset.single_le_sum (fun k _ => abs_nonneg (M i k)) (Finset.mem_univ j)).trans
  exact Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun l _ => abs_nonneg (M k l))) (Finset.mem_univ i)

end ArithCoh.Jorgenson.Degeneration.Fay
