module

public import RequestProject.Jorgenson.ForwardCollarLogPeriod
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Regular terms in the plumbing collar Laurent expansion

The integral of z^k dz has an endpoint primitive for every k >= 0,
and therefore introduces no log(tau) divergence. This supplies the
regular counterpart to ForwardCollarLogPeriod's exact dz/z primitive.

This is a source-level draft. Lean compilation remains outstanding.
-/

@[expose] public noncomputable section

open scoped Interval

namespace ArithCoh.Jorgenson.ForwardPlumbing

/-- Integrate a regular Laurent monomial along the genuine exponential
collar path. This is an integral of z^k dz, not merely dz/z. -/
theorem expCollarPath_regular_power_integral (L0 L1 : ℂ) (k : ℕ) :
    (∫ t : ℝ in (0 : ℝ)..1,
      (expCollarPath L0 L1 t) ^ k * deriv (expCollarPath L0 L1) t) =
      (Complex.exp L1 ^ (k + 1) - Complex.exp L0 ^ (k + 1)) /
        ((k + 1 : ℕ) : ℂ) := by
  have hden : (((k + 1 : ℕ) : ℂ)) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero k
  let F : ℝ → ℂ := fun t => (expCollarPath L0 L1 t) ^ (k + 1) / ((k + 1 : ℕ) : ℂ)
  let f' : ℝ → ℂ := fun t =>
    (expCollarPath L0 L1 t) ^ k *
      (Complex.exp (L0 + (t : ℂ) * (L1 - L0)) * (L1 - L0))
  have hDerivative (t : ℝ) : HasDerivAt F (f' t) t := by
    have h := (expCollarPath_hasDerivAt L0 L1 t).pow (k + 1)
    have hdiv := h.div_const ((k + 1 : ℕ) : ℂ)
    convert hdiv using 1
    dsimp [F, f']
    simp only [Nat.add_sub_cancel_right]
    field_simp [hden]
    <;> ring
  have hContinuous : ContinuousOn f' (Set.uIcc (0 : ℝ) 1) := by
    dsimp [f', expCollarPath]
    fun_prop
  have hIntegrable : IntervalIntegrable f' MeasureTheory.volume (0 : ℝ) 1 :=
    hContinuous.intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := F) (f' := f') (a := (0 : ℝ)) (b := 1)
    (fun t _ => hDerivative t) hIntegrable
  have hEq (t : ℝ) :
      f' t = (expCollarPath L0 L1 t) ^ k * deriv (expCollarPath L0 L1) t := by
    dsimp [f']
    rw [(expCollarPath_hasDerivAt L0 L1 t).deriv]
  simp_rw [hEq] at hFTC
  simpa [F, expCollarPath] using hFTC

/-- Every regular monomial has zero period on the vanishing A-cycle.
This is the local reason why only dz/z can contribute to its period. -/
theorem vanishingLoop_regular_power_integral (eps : ℝ) (k : ℕ) :
    (∫ t : ℝ in (0 : ℝ)..1,
      (vanishingLoop eps t) ^ k * deriv (vanishingLoop eps) t) = 0 := by
  change (∫ t : ℝ in (0 : ℝ)..1,
      (expCollarPath (Real.log eps : ℂ)
          ((Real.log eps : ℂ) + 2 * (Real.pi : ℂ) * Complex.I) t) ^ k *
      deriv (expCollarPath (Real.log eps : ℂ)
          ((Real.log eps : ℂ) + 2 * (Real.pi : ℂ) * Complex.I)) t) = 0
  rw [expCollarPath_regular_power_integral]
  rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp

/-- On the longitudinal crossing path, regular Laurent monomials have
an exact endpoint contribution, with no log(tau) singularity. -/
theorem crossingPath_regular_power_integral (tau : ℂ) (eps : ℝ) (k : ℕ)
    (htau : tau ≠ 0) (heps : 0 < eps) :
    (∫ t : ℝ in (0 : ℝ)..1,
      (crossingPath tau eps t) ^ k * deriv (crossingPath tau eps) t) =
      ((tau / (eps : ℂ)) ^ (k + 1) - (eps : ℂ) ^ (k + 1)) /
        ((k + 1 : ℕ) : ℂ) := by
  change (∫ t : ℝ in (0 : ℝ)..1,
      (expCollarPath (Real.log eps : ℂ)
        (Complex.log tau - (Real.log eps : ℂ)) t) ^ k *
      deriv (expCollarPath (Real.log eps : ℂ)
        (Complex.log tau - (Real.log eps : ℂ))) t) = _
  rw [expCollarPath_regular_power_integral]
  have hs : Complex.exp (Real.log eps : ℂ) = (eps : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log heps]
  have he : Complex.exp (Complex.log tau - (Real.log eps : ℂ)) =
        tau / (eps : ℂ) := by
    rw [Complex.exp_sub, Complex.exp_log htau, hs]
  rw [hs, he]

end ArithCoh.Jorgenson.ForwardPlumbing
