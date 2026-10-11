import RequestProject.Parshin.DoubleConicSections.JacobianFrame
import RequestProject.Parshin.ArithmeticWeierstrassContact.Cokernel
import Mathlib.Tactic

/-!
# Unconditional scalar Jacobian certificate for a = 5^m over Z_5

The ring is the actual p-adic integer ring PadicInt 5, NOT the finite field
ZMod 5. We construct the required inverses from the already formalized
integer-unit criterion and the elementary integer divisibility calculation.

No smoothness, projective model, canonical sheaf, or geometric Petri
identification is taken as an input.
-/
set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.DoubleConicSections

open ArithCoh.Parshin.ArithmeticWeierstrassContact

/-- The discriminant 1-4*5^(4m) is not divisible by 5 when m>0.
This is elementary integer algebra, not a number-theoretic black box. -/
theorem five_not_dvd_discriminant (m : ℕ) (hm : 0 < m) :
    ¬ (5 : ℤ) ∣ 1 - 4 * (5 : ℤ) ^ (4 * m) := by
  intro h
  have hpow : (5 : ℤ) ∣ (5 : ℤ) ^ (4 * m) := by
    cases m with
    | zero => omega
    | succ n =>
      refine ⟨(5 : ℤ) ^ (4 * n + 3), ?_⟩
      rw [show 4 * (n + 1) = 4 * n + 3 + 1 by omega, pow_succ]
      ring
  obtain ⟨k, hk⟩ := hpow
  have hmult : (5 : ℤ) ∣ 4 * (5 : ℤ) ^ (4 * m) := by
    refine ⟨4 * k, ?_⟩
    rw [hk]
    ring
  have hone : (5 : ℤ) ∣ 1 := by
    simpa only [sub_add_cancel] using (dvd_add h hmult)
  norm_num at hone

/-- The actual p-adic discriminant is a unit for a=5^m, m>0. -/
theorem z5_discriminant_unit (m : ℕ) (hm : 0 < m) :
    IsUnit (1 - 4 * ((5 : Z5) ^ m) ^ 4) := by
  have h := integer_unit (1 - 4 * (5 : ℤ) ^ (4 * m))
    (five_not_dvd_discriminant m hm)
  have heq :
      (((1 - 4 * (5 : ℤ) ^ (4 * m) : ℤ) : Z5)) =
        1 - 4 * ((5 : Z5) ^ m) ^ 4 := by
    push_cast
    rw [show 4 * m = m * 4 by omega, pow_mul]
  rw [← heq]
  exact h

/-- Explicit Jacobian unit coefficients in the genuine Z_5 family.
No inverse element is left as an unproved input. -/
theorem z5_chart_jacobian_bezout (m : ℕ) (hm : 0 < m) :
    ∃ P Q : Chart Z5 ((5 : Z5) ^ m),
      P * (2 * chartU ((5 : Z5) ^ m) -
        4 * algebraMap Z5 (Chart Z5 ((5 : Z5) ^ m)) ((5 : Z5) ^ m) *
          chartZ ((5 : Z5) ^ m) ^ 3) +
        Q * (8 * chartY ((5 : Z5) ^ m) *
          chartZ ((5 : Z5) ^ m) ^ 3) = 1 := by
  let u2 : Z5ˣ := (integer_unit 2 (by norm_num)).unit
  let ud : Z5ˣ := (z5_discriminant_unit m hm).unit
  have hu2 : (u2 : Z5) = 2 :=
    (integer_unit 2 (by norm_num)).unit_spec
  have hud : (ud : Z5) = 1 - 4 * ((5 : Z5) ^ m) ^ 4 :=
    (z5_discriminant_unit m hm).unit_spec
  have htwo : ((u2⁻¹ : Z5ˣ) : Z5) * 2 = 1 := by
    rw [←hu2]
    simp
  have hdisc : ((ud⁻¹ : Z5ˣ) : Z5) *
      (1 - 4 * ((5 : Z5) ^ m) ^ 4) = 1 := by
    rw [←hud]
    simp
  exact chart_jacobian_unit_of_scalar_inverses ((5 : Z5) ^ m)
    ((u2⁻¹ : Z5ˣ) : Z5) ((ud⁻¹ : Z5ˣ) : Z5) htwo hdisc


/-- End-to-end local result for the *actual* p-adic test family.
Every R-derivation into every chart module is uniquely specified by one
element. No inverse witness or Jacobian condition is supplied by the caller.
This is not yet a statement about a globally glued sheaf. -/
theorem z5_chart_derivation_one_coefficient
    (m : ℕ) (hm : 0 < m)
    {M : Type*} [AddCommGroup M]
    [Module (Chart Z5 ((5 : Z5) ^ m)) M] [Module Z5 M]
    [IsScalarTower Z5 (Chart Z5 ((5 : Z5) ^ m)) M]
    (D : Derivation Z5 (Chart Z5 ((5 : Z5) ^ m)) M) :
    ∃! eta : M,
      D (chartY ((5 : Z5) ^ m)) =
        (2 * chartU ((5 : Z5) ^ m) -
          4 * algebraMap Z5 (Chart Z5 ((5 : Z5) ^ m)) ((5 : Z5) ^ m) *
            chartZ ((5 : Z5) ^ m) ^ 3) • eta ∧
      D (chartU ((5 : Z5) ^ m)) =
        (8 * chartY ((5 : Z5) ^ m) *
          chartZ ((5 : Z5) ^ m) ^ 3) • eta ∧
      D (chartZ ((5 : Z5) ^ m)) =
        (4 * chartY ((5 : Z5) ^ m) *
          chartU ((5 : Z5) ^ m)) • eta := by
  obtain ⟨P, Q, hPQ⟩ := z5_chart_jacobian_bezout m hm
  exact chart_derivation_one_coefficient ((5 : Z5) ^ m) D P Q hPQ

end ArithCoh.Parshin.DoubleConicSections
