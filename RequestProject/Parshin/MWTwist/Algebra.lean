import Mathlib.Tactic
set_option autoImplicit false
namespace ArithCoh.Parshin.MWTwist
variable {R : Type*} [CommRing R]
def binary (x z : R) : R := x^4-8*x^3*z-16*x*z^3-4*z^4
def f (x : R) : R := x^4-8*x^3-16*x-4
def fp (x : R) : R := 4*x^3-24*x^2-16

/-- Denominator twist d=v and Y=V/v: a factorization-free representative
of the same quadratic twist class as the squarefree denominator. -/
theorem twist_equation (u v x y z : R) :
    (v*x*z-y^2)^2-u^2*binary x z=
      v^2*x^2*z^2-2*v*x*z*y^2+y^4-u^2*binary x z := by ring

theorem denominator_special_fibre (u x y z : R) :
    ((0:R)*x*z-y^2)^2-u^2*binary x z=y^4-u^2*binary x z := by ring

/-- Cleared coordinate substitution in the original rational twist. -/
theorem twist_coordinate_substitution {K : Type*} [Field K]
    (u v x V z : K) (hv : v ≠ 0) :
    v^2*((x*z-v*(V/v)^2)^2-(u/v)^2*binary x z)=
      (v*x*z-V^2)^2-u^2*binary x z := by
  field_simp

theorem binary_bezout (x : R) :
    (-8*x^2+52*x-20)*f x+(2*x^3-17*x^2+7*x-22)*fp x=432 := by
  unfold f fp
  ring

/-- Nonvanishing affine partials of the actual tame denominator special
fibre. Scheme-theoretic smoothness is a separate Jacobian-criterion step. -/
theorem denominator_affine_partials {K : Type*} [Field K]
    (u x Y : K) (hu : u ≠ 0) (h4 : (4:K) ≠ 0) (h432 : (432:K) ≠ 0)
    (hcurve : Y^4=u^2*f x) : 4*Y^3 ≠ 0 ∨ u^2*fp x ≠ 0 := by
  by_cases hy : Y=0
  · have hf : f x=0 := by
      have hz : u^2*f x=0 := by rw [←hcurve,hy]; simp
      exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 hu)
    have hd : fp x ≠ 0 := by
      intro hd
      have h := binary_bezout x
      rw [hf,hd] at h
      exact h432 (by simpa using h.symm)
    exact Or.inr (mul_ne_zero (pow_ne_zero 2 hu) hd)
  · exact Or.inl (mul_ne_zero h4 (pow_ne_zero 3 hy))

/-- The infinity chart of the same plane quartic has a nonzero Y partial. -/
theorem denominator_infinity_partial {K : Type*} [Field K]
    (u x Y : K) (hu : u ≠ 0) (hx : x ≠ 0) (h4 : (4:K) ≠ 0)
    (hcurve : Y^4=u^2*x^4) : 4*Y^3 ≠ 0 := by
  have hy : Y ≠ 0 := by
    intro hy
    have hn := mul_ne_zero (pow_ne_zero 2 hu) (pow_ne_zero 4 hx)
    apply hn
    rw [←hcurve,hy]
    simp
  exact mul_ne_zero h4 (pow_ne_zero 3 hy)

/-- Explicit map of the genus-one quartic to an isogenous short cubic. -/
theorem quartic_to_cubic (c a y : R) (h : c*y^2=432*a^4-1) :
    (432*c^2*a*y)^2=(432*c*a^2)^3-432*c^2*(432*c*a^2) := by
  linear_combination 432^2*c^3*a^2*h

/-- Visible c=26 point and its first two chord-tangent multiples. -/
theorem c26_points :
    (26:ℚ)*1^2=432*(1/2)^4-1 ∧
    (146016:ℚ)^2=2808^3-292032*2808 ∧
    (15904:ℚ)^2=784^3-292032*784 ∧
    (-4068151776/16194277:ℚ)^2=
      (34597368/64009)^3-292032*(34597368/64009) := by norm_num

theorem c26_tangent_and_secant :
    (3*(2808:ℚ)^2-292032)/(2*146016)=80 ∧
    (80:ℚ)^2-2*2808=784 ∧
    (80:ℚ)*(2808-784)-146016=15904 ∧
    ((15904:ℚ)-146016)/(784-2808)=16264/253 ∧
    (16264/253:ℚ)^2-2808-784=34597368/64009 ∧
    (16264/253:ℚ)*(2808-34597368/64009)-146016= -4068151776/16194277 := by
  norm_num

/-- Exact obstruction to integral torsion coordinates for 3Q. Invoking
Lutz-Nagell and the elliptic group interpretation is not done by an axiom. -/
theorem c26_third_x_nonintegral : ¬ ∃ n : ℤ, (n:ℚ)=34597368/64009 := by
  rintro ⟨n,hn⟩
  have hz : (64009:ℤ)*n=34597368 := by
    have he : (64009:ℚ)*(n:ℚ)=34597368 := by rw [hn]; norm_num
    exact_mod_cast he
  omega
end ArithCoh.Parshin.MWTwist

#print axioms ArithCoh.Parshin.MWTwist.twist_equation
#print axioms ArithCoh.Parshin.MWTwist.denominator_special_fibre
#print axioms ArithCoh.Parshin.MWTwist.twist_coordinate_substitution
#print axioms ArithCoh.Parshin.MWTwist.binary_bezout
#print axioms ArithCoh.Parshin.MWTwist.denominator_affine_partials
#print axioms ArithCoh.Parshin.MWTwist.denominator_infinity_partial
#print axioms ArithCoh.Parshin.MWTwist.quartic_to_cubic
#print axioms ArithCoh.Parshin.MWTwist.c26_points
#print axioms ArithCoh.Parshin.MWTwist.c26_tangent_and_secant
#print axioms ArithCoh.Parshin.MWTwist.c26_third_x_nonintegral
