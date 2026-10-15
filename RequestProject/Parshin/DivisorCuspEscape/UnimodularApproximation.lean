import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.DivisorCuspEscape.Approximation
/-- Explicit inverse of a consecutive-convergent matrix. This works over every
commutative ring, hence modulo every prescribed modulus simultaneously. -/
theorem solve_congruences {R : Type*} [CommRing R]
    (p q p' q' v u d : R) (hd : d*(p*q'-p'*q)=1) :
    let a := d*(v*q'-p'*u)
    let b := d*(p*u-v*q)
    a*p+b*p'=v ∧ a*q+b*q'=u := by
  dsimp
  constructor
  · linear_combination v*hd
  · linear_combination u*hd

/-- Cancellation is uniformly bounded: every common divisor of the modified
numerator and denominator divides the two bounded coefficients, and conversely. -/
theorem common_divisors (p q p' q' a b d c : ℤ)
    (hd : d*(p*q'-p'*q)=1) :
    (c ∣ a*p+b*p' ∧ c ∣ a*q+b*q') ↔ (c ∣ a ∧ c ∣ b) := by
  constructor
  · rintro ⟨hv,hu⟩
    have ha : a=d*((a*p+b*p')*q'-p'*(a*q+b*q')) := by
      linear_combination -a*hd
    have hb : b=d*(p*(a*q+b*q')-(a*p+b*p')*q) := by
      linear_combination -b*hd
    constructor
    · rw [ha]
      exact dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_left hv _) (dvd_mul_of_dvd_right hu _)) _
    · rw [hb]
      exact dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_left hv _)) _
  · rintro ⟨ha,hb⟩
    exact ⟨dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _),
      dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _)⟩

theorem congruence_preserved_after_cancellation {R : Type*} [CommRing R]
    (g v u v0 u0 : R) (hv : g*v=v0) (hu : g*u=u0) : v*u0=v0*u := by
  rw [← hv,← hu]; ring

/-- If the prescribed vector is primitive modulo M, its common cancellation
factor is a unit modulo M. This makes the reduced local ratio legitimate. -/
theorem cancellation_unit {R : Type*} [CommRing R]
    (g v u v0 u0 x y : R) (hv : g*v=v0) (hu : g*u=u0)
    (hprimitive : x*v0+y*u0=1) : IsUnit g := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨x*v+y*u, ?_⟩
  linear_combination hprimitive+x*hv+y*hu

/-- Error estimate for bounded positive combinations of two successive
convergents. The two standard linear-form CF error bounds are explicit inputs;
no distribution hypothesis on continued-fraction digits is used. -/
theorem modified_convergent_error (α p q p' q' a b M : ℝ)
    (hq : 0<q) (hq' : 0<q') (hqq : q' ≤ q)
    (ha : 0<a) (hb : 0<b) (haM : a ≤ M) (hbM : b ≤ M)
    (hp : |p-α*q| ≤ 1/q) (hp' : |p'-α*q'| ≤ 1/q) :
    |(a*p+b*p')/(a*q+b*q')-α| ≤ 4*M^2/(a*q+b*q')^2 := by
  have hM : 0<M := lt_of_lt_of_le ha haM
  have hden : 0<a*q+b*q' := by positivity
  have hlin : |a*p+b*p'-α*(a*q+b*q')| ≤ 2*M/q := by
    calc
      |a*p+b*p'-α*(a*q+b*q')| = |a*(p-α*q)+b*(p'-α*q')| := by congr 1; ring
      _ ≤ |a*(p-α*q)|+|b*(p'-α*q')| := abs_add_le _ _
      _ = a*|p-α*q|+b*|p'-α*q'| := by rw [abs_mul,abs_mul,abs_of_pos ha,abs_of_pos hb]
      _ ≤ a*(1/q)+b*(1/q) := add_le_add (mul_le_mul_of_nonneg_left hp ha.le) (mul_le_mul_of_nonneg_left hp' hb.le)
      _ ≤ 2*M/q := by
        have hh := mul_le_mul_of_nonneg_right (show a+b ≤ 2*M by linarith) (le_of_lt (one_div_pos.mpr hq))
        nlinarith [show (2*M/q:ℝ)=2*M*(1/q) by ring]
  have hsize : a*q+b*q' ≤ 2*M*q := by
    have h₁ := mul_le_mul_of_nonneg_right haM hq.le
    have h₂ := mul_le_mul_of_nonneg_right hbM hq'.le
    have h₃ := mul_le_mul_of_nonneg_left hqq hM.le
    linarith
  have hratio : (2*M/q)/(a*q+b*q') ≤ 4*M^2/(a*q+b*q')^2 := by
    rw [div_div]
    apply (div_le_div_iff₀ (mul_pos hq hden) (sq_pos_of_pos hden)).mpr
    have hh := mul_le_mul_of_nonneg_left hsize (show 0 ≤ 2*M*(a*q+b*q') by positivity)
    nlinarith
  calc
    |(a*p+b*p')/(a*q+b*q')-α| = |a*p+b*p'-α*(a*q+b*q')|/(a*q+b*q') := by
      have heq : (a*p+b*p')/(a*q+b*q')-α=(a*p+b*p'-α*(a*q+b*q'))/(a*q+b*q') := by field_simp <;> ring
      rw [heq,abs_div,abs_of_pos hden]
    _ ≤ (2*M/q)/(a*q+b*q') := div_le_div_of_nonneg_right hlin hden.le
    _ ≤ 4*M^2/(a*q+b*q')^2 := hratio

/-- Reducing numerator and denominator only improves this denominator-square
bound, since the cancellation integer has absolute value at least one. -/
theorem reduction_error (error C u g : ℝ) (hC : 0 ≤ C) (hu : 0<u)
    (hg : 1 ≤ g) (he : error ≤ C/(g*u)^2) : error ≤ C/u^2 := by
  apply he.trans
  apply div_le_div_of_nonneg_left hC (sq_pos_of_pos hu)
  nlinarith [sq_nonneg (g*u-u)]
end ArithCoh.Parshin.DivisorCuspEscape.Approximation

namespace ArithCoh.Parshin.DivisorCuspEscape.Approximation
/-- Bounded positive representatives exist for every congruence class. -/
theorem positive_representative (M : ℕ) [NeZero M] (t : ZMod M) :
    ∃ a : ℕ, 0<a ∧ a ≤ M ∧ (a : ZMod M)=t := by
  by_cases ht : t=0
  · refine ⟨M,Nat.pos_of_ne_zero (NeZero.ne M),le_rfl,?_⟩
    simpa [ht]
  · refine ⟨t.val,?_,(ZMod.val_lt t).le,ZMod.natCast_zmod_val t⟩
    exact Nat.pos_of_ne_zero (fun hz => ht ((ZMod.val_eq_zero t).mp hz))

/-- Arbitrary simultaneous local congruences, with coefficients in 1,...,M.
The prescribed vector need not itself be an integral convergent. -/
theorem bounded_congruence_solution (M : ℕ) [NeZero M]
    (p q p' q' v u d : ZMod M) (hd : d*(p*q'-p'*q)=1) :
    ∃ a b : ℕ, 0<a ∧ a ≤ M ∧ 0<b ∧ b ≤ M ∧
      (a : ZMod M)*p+b*p'=v ∧ (a : ZMod M)*q+b*q'=u := by
  obtain ⟨a,ha,haM,haeq⟩ := positive_representative M (d*(v*q'-p'*u))
  obtain ⟨b,hb,hbM,hbeq⟩ := positive_representative M (d*(p*u-v*q))
  refine ⟨a,b,ha,haM,hb,hbM,?_⟩
  rw [haeq,hbeq]
  exact solve_congruences p q p' q' v u d hd

theorem cancellation_bound (p q p' q' a b d : ℤ) (M : ℕ)
    (hd : d*(p*q'-p'*q)=1) (ha : 0<a) (haM : a ≤ M) :
    Int.gcd (a*p+b*p') (a*q+b*q') ≤ M := by
  have hh := (common_divisors p q p' q' a b d
    (Int.gcd (a*p+b*p') (a*q+b*q')) hd).mp
      ⟨Int.gcd_dvd_left _ _,Int.gcd_dvd_right _ _⟩
  have hh' := Int.natCast_dvd.mp hh.1
  have haabs : 0<a.natAbs := Int.natAbs_pos.mpr (ne_of_gt ha)
  have hle := Nat.le_of_dvd haabs hh'
  have haM' : a.natAbs ≤ M := by
    have heq : (a.natAbs : ℤ)=a := by simpa [abs_of_pos ha] using (Int.natCast_natAbs a)
    exact_mod_cast (show (a.natAbs : ℤ) ≤ M by rw [heq]; exact haM)
  exact hle.trans haM'
end ArithCoh.Parshin.DivisorCuspEscape.Approximation
