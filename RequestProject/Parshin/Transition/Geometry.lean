module
public import RequestProject.Parshin.Transition.Arithmetic
set_option autoImplicit false
@[expose] public section
noncomputable section
open MvPolynomial
namespace ArithCoh.Parshin.Transition

/-- Actual two charts agree after the quadratic base change. -/
theorem reciprocal_gluing (t X Y Z : ℚ) :
    ((X*Z-(t*Y)^2)^2-(t^2)^2*(X^4+Z^4)) =
      (t^2*Y^2-X*Z)^2-t^4*(X^4+Z^4) := by ring

theorem reciprocal_rescale {t X Y Z : ℚ} (ht : t ≠ 0) :
    ((X*Z-(t*Y)^2)^2-t^4*(X^4+Z^4))/t^4 =
      (Y^2-(1/t)^2*X*Z)^2-X^4-Z^4 := by field_simp <;> ring

theorem weighted_gluing (r X Y Z : ℚ) :
    (r^2*X*Z-Y^2)^2-X^4-Z^4 = (Y^2-r^2*X*Z)^2-X^4-Z^4 := by ring

def quartic (s : ℚ) : MvPolynomial (Fin 3) ℚ :=
  (X 0*X 2-X 1^2)^2-C (s^2)*(X 0^4+X 2^4)

theorem partials (s x y z : ℚ) :
    eval ![x,y,z] (pderiv 0 (quartic s)) = 2*z*(x*z-y^2)-4*s^2*x^3 ∧
    eval ![x,y,z] (pderiv 1 (quartic s)) = -4*y*(x*z-y^2) ∧
    eval ![x,y,z] (pderiv 2 (quartic s)) = 2*x*(x*z-y^2)-4*s^2*z^3 := by
  norm_num [quartic,pderiv_mul,pderiv_pow,pderiv_C,Pi.single_apply,Fin.ext_iff,Matrix.cons_val_two]
  constructor
  · ring
  constructor <;> ring

def affineQuartic : MvPolynomial (Fin 3) ℚ :=
  (X 2-X 1^2)^2-X 0^2*(1+X 2^4)

theorem nodal_derivatives {s z : ℚ} (hs : 4*s^4 = 1) (hz : z^2 = 2*s^2) :
    eval ![s,0,z] (pderiv 1 (pderiv 1 affineQuartic)) = -4*z ∧
    eval ![s,0,z] (pderiv 2 (pderiv 1 affineQuartic)) = 0 ∧
    eval ![s,0,z] (pderiv 2 (pderiv 2 affineQuartic)) = -4 ∧
    eval ![s,0,z] (pderiv 0 affineQuartic) = -4*s := by
  have hz4 : z^4 = 1 := by nlinarith [sq_nonneg (z^2-2*s^2)]
  norm_num [affineQuartic,pderiv_mul,pderiv_pow,pderiv_C,Pi.single_apply,Fin.ext_iff,Matrix.cons_val_two]
  have h4 : pderiv (2:Fin 3) (4:MvPolynomial (Fin 3) ℚ) = 0 := by
    change pderiv 2 (C 4) = 0
    exact pderiv_C
  have hsz : s^2*z^2 = 1/2 := by linear_combination s^2*hz+hs/2
  simp only [h4,map_zero,zero_mul,mul_zero,add_zero,hz4]
  constructor
  · ring
  constructor <;> nlinarith [hsz]

theorem nodal_hessian {K : Type*} [Field K] {s z : K}
    (h2 : (2:K) ≠ 0) (hs : 4*s^4 = 1) (hz : z^2 = 2*s^2) :
    Matrix.det (!![-4*z,0;0,-4] : Matrix (Fin 2) (Fin 2) K) = 16*z ∧
    16*z ≠ 0 ∧ -4*s ≠ 0 := by
  have h4 : (4:K) ≠ 0 := by rw [show (4:K) = 2^2 by ring]; exact pow_ne_zero 2 h2
  have h16 : (16:K) ≠ 0 := by rw [show (16:K) = 2^4 by ring]; exact pow_ne_zero 4 h2
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp only [zero_pow (by norm_num : 2 ≠ 0)] at hz; have hh : 2*s^2 ≠ 0 := mul_ne_zero h2 (pow_ne_zero 2 hs0); exact hh hz.symm
  refine ⟨?_,mul_ne_zero h16 hz0,mul_ne_zero (neg_ne_zero.mpr h4) hs0⟩
  simp [Matrix.det_fin_two]; ring

theorem base_change_boundary (t : ℚ) : 1-4*(t^2)^4 = 1-4*t^8 := by ring

theorem rational_parameter_avoids_nodes {u v : ℤ} (hu : u ≠ 0) (hv : 0 < v) :
    1-4*((u:ℚ)/(v:ℚ))^4 ≠ 0 := by
  have hvQ : (v:ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hv)
  have hP : P u v ≠ 0 := by rw [factorization]; apply mul_ne_zero (A_ne_zero hu); have h := (norm_form_bounds hu hv).2.1; exact_mod_cast h.ne'
  intro h
  have hQ : (v:ℚ)^4-4*(u:ℚ)^4 = 0 := by
    have he := h
    field_simp at he
    nlinarith
  have hZ : P u v = 0 := by exact_mod_cast hQ
  exact hP hZ

/-- Singular-point elimination over *every* field of characteristic other
than two, before the standard nodal/stability interpretation. -/
theorem singular_classification {K : Type*} [Field K] {s x y z : K}
    (h2 : (2:K) ≠ 0) (hs : s ≠ 0) (hpoint : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (hX : 2*z*(x*z-y^2)-4*s^2*x^3 = 0)
    (hY : -4*y*(x*z-y^2) = 0)
    (hZ : 2*x*(x*z-y^2)-4*s^2*z^3 = 0) :
    y = 0 ∧ x ≠ 0 ∧ z ≠ 0 ∧ z^2 = 2*s^2*x^2 ∧ x^2 = 2*s^2*z^2 ∧ 4*s^4 = 1 := by
  have h4 : (4:K) ≠ 0 := by simpa only [show (4:K) = 2*2 by ring] using mul_ne_zero h2 h2
  have hc : -(4:K)*s^2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h4) (pow_ne_zero 2 hs)
  have hq : x*z-y^2 ≠ 0 := by
    intro hq
    have hx3 : x^3 = 0 := by
      have hh : (-4*s^2)*x^3 = 0 := by rw [hq] at hX; linear_combination hX
      exact (mul_eq_zero.mp hh).resolve_left hc
    have hz3 : z^3 = 0 := by
      have hh : (-4*s^2)*z^3 = 0 := by rw [hq] at hZ; linear_combination hZ
      exact (mul_eq_zero.mp hh).resolve_left hc
    have hx : x = 0 := pow_eq_zero hx3
    have hz : z = 0 := pow_eq_zero hz3
    have hy2 : y^2 = 0 := by rw [hx,hz] at hq; simpa using hq
    have hy : y = 0 := pow_eq_zero hy2
    rcases hpoint with hp|hp|hp <;> contradiction
  have hy : y = 0 := by
    have hh : (-4)*y = 0 := (mul_eq_zero.mp hY).resolve_right hq
    exact (mul_eq_zero.mp hh).resolve_left (neg_ne_zero.mpr h4)
  have hx : x ≠ 0 := by intro hx; apply hq; simp [hx,hy]
  have hz : z ≠ 0 := by intro hz; apply hq; simp [hz,hy]
  have hx2 : z^2 = 2*s^2*x^2 := by
    have hh : (2*x)*(z^2-2*s^2*x^2) = 0 := by rw [hy] at hX; linear_combination hX
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (mul_ne_zero h2 hx))
  have hz2 : x^2 = 2*s^2*z^2 := by
    have hh : (2*z)*(x^2-2*s^2*z^2) = 0 := by rw [hy] at hZ; linear_combination hZ
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (mul_ne_zero h2 hz))
  have hh : x^2*(1-4*s^4) = 0 := by linear_combination hz2+2*s^2*hx2
  have hb : 1-4*s^4 = 0 := (mul_eq_zero.mp hh).resolve_left (pow_ne_zero 2 hx)
  exact ⟨hy,hx,hz,hx2,hz2,(sub_eq_zero.mp hb).symm⟩

theorem fermat_nonsingular {K : Type*} [Field K] {x y z : K}
    (h4 : (4:K) ≠ 0) (hpoint : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (hX : -4*x^3 = 0) (hY : 4*y^3 = 0) (hZ : -4*z^3 = 0) : False := by
  have hx : x = 0 := pow_eq_zero ((mul_eq_zero.mp hX).resolve_left (neg_ne_zero.mpr h4))
  have hy : y = 0 := pow_eq_zero ((mul_eq_zero.mp hY).resolve_left h4)
  have hz : z = 0 := pow_eq_zero ((mul_eq_zero.mp hZ).resolve_left (neg_ne_zero.mpr h4))
  rcases hpoint with hp|hp|hp <;> contradiction

theorem two_nodes_component_budget {d : ℕ} (hd : 0 < d) (hd4 : d < 4) :
    2 < d*(4-d) := by interval_cases d <;> norm_num

/-- Discriminant homogenization after the weight-27 scaling input. -/
theorem discriminant_homogenization {u v : ℚ} (hv : v ≠ 0) :
    v^54*(2^36*(u/v)^28*(1-4*(u/v)^4)^2) =
      2^36*u^28*v^18*(v^4-4*u^4)^2 := by field_simp
end ArithCoh.Parshin.Transition
