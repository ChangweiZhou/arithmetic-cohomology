import RequestProject.Parshin.IterationForty.QuarticAlgebra
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Actual multiplicity exclusions for the pencil over fields away from 2 and 3.
A stable-model or elliptic-tail construction is a separate obligation. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationForty
open Polynomial
variable {k : Type*} [Field k]

lemma pencil_derivative (t : k) :
    (quartic 0 1 t).derivative = C 4 * X ^ 3 + 1 := by
  simp [quartic, derivative_pow] <;> ring

lemma pencil_second_derivative (t : k) :
    (quartic 0 1 t).derivative.derivative = C 12 * X ^ 2 := by
  rw [pencil_derivative]
  simp [derivative_pow]
  rw [← mul_assoc, ← C_mul]
  norm_num <;> ring

lemma pencil_derivatives_no_common_root (h₂ : (2 : k) ≠ 0) (h₃ : (3 : k) ≠ 0)
    (t r : k) : ¬((quartic 0 1 t).derivative.IsRoot r ∧
      (quartic 0 1 t).derivative.derivative.IsRoot r) := by
  rintro ⟨h1, h2⟩
  have h12 : (12 : k) ≠ 0 := by
    have he : (12 : k) = 3 * 2 * 2 := by ring
    rw [he]
    exact mul_ne_zero (mul_ne_zero h₃ h₂) h₂
  rw [pencil_derivative] at h1
  rw [pencil_second_derivative] at h2
  simp only [IsRoot, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one] at h1 h2
  have hr : r = 0 := (pow_eq_zero_iff (by decide)).mp
    ((mul_eq_zero.mp h2).resolve_left h12)
  simp [hr] at h1

/-- No cube of a linear factor divides the actual pencil. -/
theorem pencil_no_triple_root (h₂ : (2 : k) ≠ 0) (h₃ : (3 : k) ≠ 0)
    (t r : k) : ¬((X - C r) ^ 3 ∣ quartic 0 1 t) := by
  intro h
  have h1 : (X - C r) ^ 2 ∣ (quartic 0 1 t).derivative := by
    simpa using pow_sub_one_dvd_derivative_of_pow_dvd h
  have h2 : X - C r ∣ (quartic 0 1 t).derivative.derivative := by
    simpa using pow_sub_dvd_iterate_derivative_of_pow_dvd 2 h
  have hroot1 : (quartic 0 1 t).derivative.IsRoot r := by
    apply dvd_iff_isRoot.mp
    exact dvd_trans (dvd_pow_self (X - C r) (by decide : 2 ≠ 0)) h1
  exact pencil_derivatives_no_common_root h₂ h₃ t r ⟨hroot1, dvd_iff_isRoot.mp h2⟩

lemma two_double_factorization_impossible (h₂ : (2 : k) ≠ 0) (t r s : k) :
    quartic 0 1 t ≠ (X - C r) ^ 2 * (X - C s) ^ 2 := by
  intro h
  have hp : (X - C r) ^ 2 * (X - C s) ^ 2 =
      X ^ 4 - C (2 * (r + s)) * X ^ 3 + C (r ^ 2 + 4 * r * s + s ^ 2) * X ^ 2 -
        C (2 * r * s * (r + s)) * X + C (r ^ 2 * s ^ 2) := by
    simp only [map_mul, map_add, map_pow, map_ofNat]; ring
  rw [hp] at h
  have h3 := congrArg (fun f : k[X] => f.coeff 3) h
  have h1 := congrArg (fun f : k[X] => f.coeff 1) h
  norm_num only [quartic, coeff_add, coeff_sub, coeff_C_mul, coeff_mul_X,
    coeff_C, coeff_X_pow, coeff_X] at h3 h1
  simp only [ite_true, ite_false, mul_zero, mul_one, add_zero, zero_add, sub_zero, zero_sub] at h3 h1
  have hrs : r + s = 0 := by
    have hm : 2 * (r + s) = 0 := by linear_combination h3
    exact (mul_eq_zero.mp hm).resolve_left h₂
  simp [hrs] at h1

/-- Two distinct double factors cannot both divide the degree-four monic pencil. -/
theorem pencil_no_two_double_roots (h₂ : (2 : k) ≠ 0) (t r s : k) (hrs : r ≠ s) :
    ¬((X - C r) ^ 2 ∣ quartic 0 1 t ∧ (X - C s) ^ 2 ∣ quartic 0 1 t) := by
  rintro ⟨hr, hs⟩
  have hc := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hrs).isUnit
  have hd : (X - C r) ^ 2 * (X - C s) ^ 2 ∣ quartic 0 1 t := hc.pow.mul_dvd hr hs
  have hm : ((X - C r) ^ 2 * (X - C s) ^ 2).Monic :=
    ((monic_X_sub_C r).pow 2).mul ((monic_X_sub_C s).pow 2)
  have hdeg : ((X - C r) ^ 2 * (X - C s) ^ 2).natDegree = 4 := by compute_degree!
  have he := eq_of_monic_of_dvd_of_natDegree_le hm (quartic_monic 0 1 t) hd
    (by rw [quartic_natDegree, hdeg])
  exact two_double_factorization_impossible h₂ t r s he

/-- At most one repeated linear factor, with multiplicity exactly two if present. -/
theorem pencil_collision_unique (h₂ : (2 : k) ≠ 0) (h₃ : (3 : k) ≠ 0)
    {t r s : k} (hr : (X - C r) ^ 2 ∣ quartic 0 1 t)
    (hs : (X - C s) ^ 2 ∣ quartic 0 1 t) :
    r = s ∧ ¬((X - C r) ^ 3 ∣ quartic 0 1 t) := by
  constructor
  · by_contra hne
    exact pencil_no_two_double_roots h₂ t r s hne ⟨hr, hs⟩
  · exact pencil_no_triple_root h₂ h₃ t r

/-- A nonzero actual quartic discriminant excludes any common root with its
formal derivative; the proof works in arbitrary characteristic. -/
theorem quartic_no_repeated_root {a b c : k} (hDisc : (quartic a b c).discr ≠ 0)
    (r : k) : ¬((quartic a b c).IsRoot r ∧ (quartic a b c).derivative.IsRoot r) := by
  rintro ⟨hf,hd⟩
  have hder : (quartic a b c).derivative = C 4 * X ^ 3 + C (2 * a) * X + C b := by
    simp [quartic, derivative_pow] <;> ring
  simp only [IsRoot, quartic, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hf
  rw [hder] at hd
  simp only [IsRoot, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hd
  have hb : b = -4 * r ^ 3 - 2 * a * r := by linear_combination hd
  have hc : c = 3 * r ^ 4 + a * r ^ 2 := by
    rw [hb] at hf
    linear_combination hf
  apply hDisc
  rw [quartic_discriminant]
  unfold quarticDiscriminant
  rw [hb,hc]
  ring

/-- Pointwise affine Jacobian criterion for the actual equation y^3=f(x).
This does not itself construct a smooth projective scheme or prove genus three. -/
theorem picard_affine_jacobian {a b c : k} (h₃ : (3 : k) ≠ 0)
    (hDisc : (quartic a b c).discr ≠ 0) (x y : k)
    (hEquation : y ^ 3 = (quartic a b c).eval x) :
    ¬((quartic a b c).derivative.eval x = 0 ∧ 3 * y ^ 2 = 0) := by
  rintro ⟨hx,hy⟩
  have hy0 : y = 0 := (pow_eq_zero_iff (by decide)).mp
    ((mul_eq_zero.mp hy).resolve_left h₃)
  exact quartic_no_repeated_root hDisc x ⟨by simpa [IsRoot,hy0] using hEquation.symm,hx⟩

/-- Concrete residue-field adapter: the exclusions apply at every prime p≥5. -/
theorem prime_collision_unique {p : ℕ} [Fact p.Prime] (h5 : 5 ≤ p)
    {t r s : ZMod p} (hr : (X - C r) ^ 2 ∣ quartic 0 1 t)
    (hs : (X - C s) ^ 2 ∣ quartic 0 1 t) :
    r = s ∧ ¬((X - C r) ^ 3 ∣ quartic 0 1 t) := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    have hl := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 3 p).mp hz
    have hl := Nat.le_of_dvd (by decide : 0 < 3) hd
    omega
  exact pencil_collision_unique h2 h3 hr hs

end ArithCoh.Parshin.IterationForty
