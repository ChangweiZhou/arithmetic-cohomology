import RequestProject.Parshin.PrymBoundaryAnalytic.CollarIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Filter Topology

namespace ArithCoh.Parshin.PrymBoundaryAnalytic

theorem collar_exp_log (n : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    Real.exp (-2 * (n + 1) * (-Real.log ρ)) = ρ ^ (2 * (n + 1)) := by
  rw [show -2 * ((n : ℝ) + 1) * (-Real.log ρ) =
    ((2 * (n + 1) : ℕ) : ℝ) * Real.log ρ by push_cast; ring]
  rw [Real.exp_nat_mul, Real.exp_log hρ]

/-- Exact regular remainder of an actual finite Laurent polynomial integral,
written in the plumbing radius rather than cylinder length. -/
theorem collarEnergy_log_radius {N : ℕ} (c : ℂ) (f g : Fin N → ℂ)
    (ρ : ℝ) (hρ : 0 < ρ) :
    collarEnergy c f g (-Real.log ρ) =
      2 * Real.pi * (-Real.log ρ) * Complex.normSq c +
        Real.pi * ∑ n : Fin N,
          (Complex.normSq (f n) + Complex.normSq (g n)) *
            ((1 - ρ ^ (2 * (n.val + 1))) / (n.val + 1)) := by
  rw [collarEnergy_exact]
  simp_rw [collar_exp_log _ ρ hρ]
  conv_lhs =>
    rw [add_assoc, ← Finset.sum_add_distrib, mul_add, Finset.mul_sum]
  rw [Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro n hn
    have hp : (n.val : ℝ) + 1 ≠ 0 := by positivity
    field_simp

/-- The polarized formula gives every entry of the actual finite collar
Hodge Gram matrix, with a rank-one residue singularity. -/
theorem collarGram_log_radius {N : ℕ} (c d : ℂ) (f g F G : Fin N → ℂ)
    (ρ : ℝ) (hρ : 0 < ρ) :
    collarGram c d f g F G (-Real.log ρ) =
      (2 * Real.pi : ℂ) * (-Real.log ρ : ℝ) * (c * star d) +
        (Real.pi : ℂ) * ∑ n : Fin N,
          (f n * star (F n) + g n * star (G n)) *
            (((1 - ρ ^ (2 * (n.val + 1))) / (n.val + 1) : ℝ) : ℂ) := by
  rw [collarGram_exact]
  simp_rw [collar_exp_log _ ρ hρ]
  conv_lhs =>
    rw [add_assoc, ← Finset.sum_add_distrib, mul_add, Finset.mul_sum]
  rw [Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro n hn
    have hp : (n.val : ℂ) + 1 ≠ 0 := by
      exact_mod_cast (by omega : n.val + 1 ≠ 0)
    push_cast
    field_simp

/-- The regular pairing is continuous across radius zero for finite Laurent
polynomials. In particular no external plumbing asymptotic is assumed. -/
theorem collarGram_regular_limit {N : ℕ} (c d : ℂ) (f g F G : Fin N → ℂ) :
    Tendsto (fun ρ : ℝ => collarGram c d f g F G (-Real.log ρ) -
      (2 * Real.pi : ℂ) * (-Real.log ρ : ℝ) * (c * star d)) (𝓝[>] (0 : ℝ))
      (𝓝 ((Real.pi : ℂ) * ∑ n : Fin N,
        (f n * star (F n) + g n * star (G n)) / (n.val + 1))) := by
  have hc : Continuous (fun ρ : ℝ => (Real.pi : ℂ) * ∑ n : Fin N,
      (f n * star (F n) + g n * star (G n)) *
        (((1 - ρ ^ (2 * (n.val + 1))) / (n.val + 1) : ℝ) : ℂ)) := by fun_prop
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have he : (fun ρ : ℝ => collarGram c d f g F G (-Real.log ρ) -
      (2 * Real.pi : ℂ) * (-Real.log ρ : ℝ) * (c * star d)) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ρ : ℝ => (Real.pi : ℂ) * ∑ n : Fin N,
        (f n * star (F n) + g n * star (G n)) *
          (((1 - ρ ^ (2 * (n.val + 1))) / (n.val + 1) : ℝ) : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    rw [collarGram_log_radius c d f g F G ρ hρ, add_sub_cancel_left]
  apply Tendsto.congr' he.symm
  simpa using ht

/-- The regular part extends continuously across radius zero for finite
Laurent polynomials. This is a theorem about actual norm integrals. -/
theorem collarEnergy_regular_limit {N : ℕ} (c : ℂ) (f g : Fin N → ℂ) :
    Tendsto (fun ρ : ℝ => collarEnergy c f g (-Real.log ρ) -
      2 * Real.pi * (-Real.log ρ) * Complex.normSq c) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.pi * ∑ n : Fin N,
        (Complex.normSq (f n) + Complex.normSq (g n)) / (n.val + 1))) := by
  have hc : Continuous (fun ρ : ℝ => Real.pi * ∑ n : Fin N,
      (Complex.normSq (f n) + Complex.normSq (g n)) *
        ((1 - ρ ^ (2 * (n.val + 1))) / (n.val + 1))) := by fun_prop
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have he : (fun ρ : ℝ => collarEnergy c f g (-Real.log ρ) -
      2 * Real.pi * (-Real.log ρ) * Complex.normSq c) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ρ : ℝ => Real.pi * ∑ n : Fin N,
        (Complex.normSq (f n) + Complex.normSq (g n)) *
          ((1 - ρ ^ (2 * (n.val + 1))) / (n.val + 1))) := by
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    rw [collarEnergy_log_radius c f g ρ hρ, add_sub_cancel_left]
  apply Tendsto.congr' he.symm
  simpa using ht

/-- Changing the argument of the plumbing parameter rotates the negative
modes and leaves the actual squared-norm integral unchanged. -/
theorem collarEnergy_phase_invariant {N : ℕ} (c : ℂ) (f g : Fin N → ℂ)
    (s : ℝ) (ζ : ℂ) (hζ : Complex.normSq ζ = 1) :
    collarEnergy c f (fun n => g n * ζ ^ (n.val + 1)) s = collarEnergy c f g s := by
  simp only [collarEnergy_exact, Complex.normSq_mul, map_pow, hζ, one_pow, mul_one]

end ArithCoh.Parshin.PrymBoundaryAnalytic
