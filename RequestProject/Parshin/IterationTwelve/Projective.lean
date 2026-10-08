import RequestProject.Parshin.IterationTwelve.CriticalLocus

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationTwelve
open Polynomial
variable {R : Type*} [CommRing R]

def homogeneous (s x y z : R) : R :=
  (s-1)*y^4-y^3*z-2*s*x*y^2*z-(x^3+2*x*z^2+3*z^3)*y-(x^2+z^2)^2
def homogeneousDx (s x y z : R) : R :=
  -2*s*y^2*z-(3*x^2+2*z^2)*y-4*x*(x^2+z^2)
def homogeneousDz (s x y z : R) : R :=
  -y^3-2*s*x*y^2-(4*x*z+9*z^2)*y-4*z*(x^2+z^2)
def homogeneousXSlice (s y z : R) : Polynomial R :=
  C ((s-1)*y^4-y^3*z-3*z^3*y-z^4)-C (2*s*y^2*z+2*z^2*y)*X-
    C (2*z^2)*X^2-C y*X^3-X^4
def homogeneousZSlice (s x y : R) : Polynomial R :=
  C ((s-1)*y^4-x^3*y-x^4)-C (y^3+2*s*x*y^2)*X-
    C (2*x*y+2*x^2)*X^2-C (3*y)*X^3-X^4

/-- Actual homogeneous equation and actual x/z derivatives, expressed as
univariate slices. They are not imported assertions about a discriminant. -/
theorem homogeneous_slices (s x y z : R) :
    (homogeneousXSlice s y z).eval x=homogeneous s x y z ∧
    (homogeneousZSlice s x y).eval z=homogeneous s x y z := by
  constructor <;> simp [homogeneousXSlice,homogeneousZSlice,homogeneous] <;> ring

theorem homogeneous_partials (s x y z : R) :
    (homogeneousXSlice s y z).derivative.eval x=homogeneousDx s x y z ∧
    (homogeneousZSlice s x y).derivative.eval z=homogeneousDz s x y z := by
  constructor <;> simp [homogeneousXSlice,homogeneousZSlice,homogeneousDx,
    homogeneousDz,derivative_mul,derivative_pow] <;> ring

theorem affine_chart (s x y : R) : homogeneous s x y 1=F s x y := by
  simp [homogeneous,F]

theorem infinity_formulas (s u : R) :
    homogeneous s u 1 0=s-1-u^3-u^4 ∧
    homogeneousDx s u 1 0= -u^2*(3+4*u) ∧
    homogeneousDz s u 1 0= -1-2*s*u := by
  constructor
  · simp [homogeneous]; ring
  · constructor <;> simp [homogeneousDx,homogeneousDz] <;> ring

variable {K : Type*} [Field K] [CharZero K]

theorem no_critical_infinity_chart (s u : K) :
    ¬(homogeneous s u 1 0=0 ∧ homogeneousDx s u 1 0=0 ∧
      homogeneousDz s u 1 0=0) := by
  rintro ⟨hf,hx,hz⟩
  obtain ⟨ef,ex,ez⟩ := infinity_formulas s u
  rw [ef] at hf
  rw [ex] at hx
  rw [ez] at hz
  have hp : u^2*(3+4*u)=0 := by linear_combination -hx
  rcases mul_eq_zero.mp hp with hu | hu
  · have hzero : u=0 := sq_eq_zero_iff.mp hu
    subst u
    norm_num at hz
  · have hval : u= -3/4 := by linear_combination hu/4
    rw [hval] at hf hz
    have hs : s=229/256 := by linear_combination hf
    rw [hs] at hz
    norm_num at hz

/-- Homogeneity transports the actual equation and partials to Y=1. -/
theorem infinity_rescale (s x y : K) (hy : y≠0) :
    homogeneous s x y 0=y^4*homogeneous s (x/y) 1 0 ∧
    homogeneousDx s x y 0=y^3*homogeneousDx s (x/y) 1 0 ∧
    homogeneousDz s x y 0=y^3*homogeneousDz s (x/y) 1 0 := by
  unfold homogeneous homogeneousDx homogeneousDz
  constructor
  · field_simp; ring
  · constructor <;> field_simp <;> ring

/-- Every nonzero homogeneous point at infinity fails at least one of
the actual equation, x partial, and z partial. Hence a characteristic-zero
singularity must occur in the affine Z≠0 chart. -/
theorem no_projective_critical_at_infinity {s x y : K}
    (hnz : x≠0 ∨ y≠0) :
    ¬(homogeneous s x y 0=0 ∧ homogeneousDx s x y 0=0 ∧
      homogeneousDz s x y 0=0) := by
  rintro ⟨hf,hx,hz⟩
  by_cases hy : y=0
  · subst y
    have hx3 : x^3=0 := by
      have hh : (-4:K)*x^3=0 := by
        simp only [homogeneousDx,mul_zero,zero_pow (by decide : 2≠0),add_zero,sub_zero] at hx
        linear_combination hx
      exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
    have hx0 : x=0 := eq_zero_of_pow_eq_zero hx3
    exact hnz.elim (fun h => h hx0) (fun h => h rfl)
  · obtain ⟨ef,ex,ez⟩ := infinity_rescale s x y hy
    rw [ef] at hf
    rw [ex] at hx
    rw [ez] at hz
    have h4 : y^4≠0 := pow_ne_zero 4 hy
    have h3 : y^3≠0 := pow_ne_zero 3 hy
    exact no_critical_infinity_chart s (x/y)
      ⟨(mul_eq_zero.mp hf).resolve_left h4,
        (mul_eq_zero.mp hx).resolve_left h3,(mul_eq_zero.mp hz).resolve_left h3⟩

end ArithCoh.Parshin.IterationTwelve
