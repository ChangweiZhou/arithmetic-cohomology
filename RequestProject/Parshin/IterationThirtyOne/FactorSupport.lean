import Mathlib.Tactic

set_option autoImplicit false
namespace ArithCoh.Parshin.IterationThirtyOne

/-- Pairwise noncollision from explicit binomial identities. This applies in
any field of characteristic different from two and three. -/
theorem factor_pairwise_exclusion {K : Type*} [Field K]
    (h2 : (2:K)≠0) (h3 : (3:K)≠0) (s : K) :
    ¬(1-2*s^2=0 ∧ 1-s^2=0) ∧
    ¬(1-2*s^2=0 ∧ 3-2*s^2=0) ∧
    ¬(1-2*s^2=0 ∧ 1+2*s^2=0) ∧
    ¬(1-s^2=0 ∧ 3-2*s^2=0) ∧
    ¬(1-s^2=0 ∧ 1+2*s^2=0) ∧
    ¬(3-2*s^2=0 ∧ 1+2*s^2=0) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨a,b⟩; apply (one_ne_zero : (1:K)≠0); linear_combination 2*b-a
  · rintro ⟨a,b⟩; apply h2; linear_combination b-a
  · rintro ⟨a,b⟩; apply h2; linear_combination a+b
  · rintro ⟨a,b⟩; apply (one_ne_zero : (1:K)≠0); linear_combination b-2*a
  · rintro ⟨a,b⟩; apply h3; linear_combination b+2*a
  · rintro ⟨a,b⟩; apply mul_ne_zero h2 h2; linear_combination a+b

/-- The affine binary-octic chart and its derivative have no common zero in
characteristic different from two and three, including the fixed prime five.
The other chart is identical by symmetry; weighted properness/flatness and
relative genus are separate geometry. -/
theorem octic_no_common_zero {K : Type*} [Field K]
    (h2 : (2:K)≠0) (h3 : (3:K)≠0) (u : K) :
    ¬(u^8+u^4+1=0 ∧ 8*u^7+4*u^3=0) := by
  rintro ⟨f,d⟩
  have hd : (4:K)*u^3*(2*u^4+1)=0 := by linear_combination d
  rcases mul_eq_zero.mp hd with h | h
  · have hu : u^3=0 := (mul_eq_zero.mp h).resolve_left (by
      convert mul_ne_zero h2 h2 using 1 <;> norm_num)
    have hz : u=0 := pow_eq_zero hu
    subst u
    norm_num at f
  · apply h3
    linear_combination 4*f-(2*u^4+1)*h

/-- Exact reciprocal-parameter transport of the displayed discriminant
candidate. This does not identify it with a primitive resultant or boundary. -/
theorem reciprocal_candidate {K : Type*} [Field K] {s : K} (hs : s≠0) :
    s^54*((2:K)^28*(s⁻¹^2-2)^6*(s⁻¹^2-1)*(3*s⁻¹^2-2)^4*(s⁻¹^2+2)^2) =
    (2:K)^28*s^28*((1-2*s^2)^6*(1-s^2)*(3-2*s^2)^4*(1+2*s^2)^2) := by
  field_simp

end ArithCoh.Parshin.IterationThirtyOne
