import RequestProject.Parshin.PrymDoubleConic.GlobalClosure
import RequestProject.Parshin.PrymDoubleConic.Frames

/-!
Exact parameter and determinant orders at101. Their identification with the
stable nodal and hyperelliptic orders uses good reduction of the actual weighted
family and the geometric Petri-divisor comparison. The integer computations
themselves do not assume those local invariant values.
-/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PrymDoubleConic

instance prime101 : Fact (Nat.Prime 101) := ⟨by norm_num⟩

theorem boundary_order101 (m : ℕ) (hm : 1 ≤ m) :
    padicValInt 101 (boundaryPolynomial.eval ((101 : ℤ)^m)) = 0 :=
  padicValInt.eq_zero_of_not_dvd (boundary_prime_power_unit101 m hm)

theorem petri_order101 (m : ℕ) :
    padicValInt 101 (Horikawa.canonicalMultiplication ((101 : ℤ)^m)).det = m := by
  rw [Horikawa.canonical_multiplication_det]
  simp [padicValInt, Int.natAbs_pow]

theorem boundary_petrii_gcd (n : ℤ) :
    (Int.gcd n (boundaryPolynomial.eval n) : ℤ) ∣ (-131769647919104 : ℤ) := by
  simpa [boundaryPolynomial_zero] using polynomial_gcd_divides_constant boundaryPolynomial n

theorem primePower_on_tail (m : ℕ) (hm : 1 ≤ m) : 12 ≤ 101^m := by
  have h := pow_le_pow_right₀ (by norm_num : 1 ≤ (101 : ℕ)) hm
  norm_num at h
  omega

/-- Once good reduction identifies the actual local stable discriminant
with the computed polynomial order, its local mass is zero. -/
theorem goodPrime_boundary_zero (m : ℕ) (hm : 1 ≤ m) (localBoundary : ℝ)
    (hIdentify : localBoundary =
      (padicValInt 101 (boundaryPolynomial.eval ((101 : ℤ)^m)) : ℝ)*Real.log 101) :
    localBoundary = 0 := by rw [hIdentify, boundary_order101 m hm]; simp

/-- The actual diagonal Petri determinant gives growing interior contact.
No numerical length is supplied; the geometric identification uses its
computed determinant order. -/
theorem goodPrime_interior_growth (m : ℕ) (localInterior : ℝ)
    (hIdentify : localInterior =
      (padicValInt 101 (Horikawa.canonicalMultiplication ((101 : ℤ)^m)).det : ℝ)*Real.log 101) :
    localInterior = (m : ℝ)*Real.log 101 := by rw [hIdentify, petri_order101]

variable {E V : Type*} [DecidableEq E]
  [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V]
  {M : FixedComparisonModel E V} {F : Type*}

/-- All other primes carry the residual boundary growth. This combines the
fixed-model comparison and polynomial coercivity with the proved local zero. -/
theorem goodPrime_away_growth (m : ℕ) (hm : 1 ≤ m)
    (S : M.Specialization (101^m) F) (localBoundary awayBoundary : ℝ)
    (hIdentify : localBoundary =
      (padicValInt 101 (boundaryPolynomial.eval ((101 : ℤ)^m)) : ℝ)*Real.log 101)
    (hSplit : S.mass .boundary = localBoundary + awayBoundary) :
    |awayBoundary - 26*(m : ℝ)*Real.log 101| ≤
      M.errorConstant .boundary + boundaryLogConstant := by
  have hz := goodPrime_boundary_zero m hm localBoundary hIdentify
  have hg := fixed_model_boundary_error (101^m) (primePower_on_tail m hm) S
  rw [hSplit, hz, zero_add] at hg
  simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, mul_assoc] using hg

end ArithCoh.Parshin.PrymDoubleConic
