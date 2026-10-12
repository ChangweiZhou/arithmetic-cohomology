import Mathlib.Tactic

/-! Exact equations of the supplied polarization-switch positive control.
No Jacobian isogeny, stable model, or global reconstruction is postulated here.
The smoothness statement is the projective Jacobian criterion's algebraic input.
-/

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PolarizationSwitch

variable {K : Type*} [Field K] [CharZero K]

def quartic (x y z : K) : K :=
  -x^4 + 64*y^4 + 12*z^4 + 24*(x^2*y^2+x^2*z^2+y^2*z^2)

def gx (x y z : K) : K := 4*x*(-x^2+12*y^2+12*z^2)
def gy (x y z : K) : K := 4*y*(12*x^2+64*y^2+12*z^2)
def gz (x y z : K) : K := 4*z*(12*x^2+12*y^2+12*z^2)

theorem euler_identity (x y z : K) :
    x*gx x y z+y*gy x y z+z*gz x y z = 4*quartic x y z := by
  unfold gx gy gz quartic
  ring

/-- All three literal partials vanish only at the affine origin. In particular
there is no projective singular point, over any characteristic-zero field. -/
theorem gradient_zero_only_origin (x y z : K)
    (hx : gx x y z = 0) (hy : gy x y z = 0) (hz : gz x y z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have hx' : x*(-x^2+12*y^2+12*z^2) = 0 := by
    unfold gx at hx
    linear_combination (1/4 : K)*hx
  have hy' : y*(12*x^2+64*y^2+12*z^2) = 0 := by
    unfold gy at hy
    linear_combination (1/4 : K)*hy
  have hz' : z*(12*x^2+12*y^2+12*z^2) = 0 := by
    unfold gz at hz
    linear_combination (1/4 : K)*hz
  have xzero : x = 0 := by
    by_contra hxn
    have X := (mul_eq_zero.mp hx').resolve_left hxn
    have Xsq : x^2 = 0 := by
      by_cases hzn : z = 0
      · rw [hzn] at X hy'
        by_cases hyn : y = 0
        · rw [hyn] at X
          linear_combination -X
        · have Y := (mul_eq_zero.mp hy').resolve_left hyn
          linear_combination (-4/13 : K)*X+(3/52 : K)*Y
      · have Z := (mul_eq_zero.mp hz').resolve_left hzn
        linear_combination (-1/13 : K)*X+(1/13 : K)*Z
    exact hxn (pow_eq_zero Xsq)
  subst x
  have yzero : y = 0 := by
    by_contra hyn
    have Y := (mul_eq_zero.mp hy').resolve_left hyn
    have Ysq : y^2 = 0 := by
      by_cases hzn : z = 0
      · rw [hzn] at Y
        linear_combination (1/64 : K)*Y
      · have Z := (mul_eq_zero.mp hz').resolve_left hzn
        linear_combination (1/52 : K)*Y-(1/52 : K)*Z
    exact hyn (pow_eq_zero Ysq)
  subst y
  have zzero : z = 0 := by
    by_contra hzn
    have Z := (mul_eq_zero.mp hz').resolve_left hzn
    have Zsq : z^2 = 0 := by linear_combination (1/12 : K)*Z
    exact hzn (pow_eq_zero Zsq)
  exact ⟨rfl, rfl, zzero⟩

theorem projective_jacobian_exclusion (x y z : K)
    (hprojective : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    ¬(gx x y z = 0 ∧ gy x y z = 0 ∧ gz x y z = 0) := by
  rintro ⟨hx, hy, hz⟩
  obtain ⟨rfl, rfl, rfl⟩ := gradient_zero_only_origin x y z hx hy hz
  simp at hprojective

theorem completed_square_x (x y z : K) :
    (-2*x^2+24*y^2+24*z^2)^2 -
      (832*y^4+1248*y^2*z^2+624*z^4) = -4*quartic x y z := by
  unfold quartic
  ring

theorem completed_square_y (x y z : K) :
    (128*y^2+24*x^2+24*z^2)^2 -
      (832*x^4-4992*x^2*z^2-2496*z^4) = 256*quartic x y z := by
  unfold quartic
  ring

theorem completed_square_z (x y z : K) :
    (24*z^2+24*x^2+24*y^2)^2 -
      (624*x^4-2496*y^4) = 48*quartic x y z := by
  unfold quartic
  ring

def evenQuarticJ (a b c : ℚ) : ℚ :=
  16*(b^2+12*a*c)^3 / (a*c*(b^2-4*a*c)^2)

theorem quotient_x_j : evenQuarticJ 832 1248 624 = 54000 := by
  norm_num [evenQuarticJ]
theorem quotient_y_j : evenQuarticJ 832 (-4992) (-2496) = 0 := by
  norm_num [evenQuarticJ]
theorem quotient_z_j : evenQuarticJ 624 0 (-2496) = 1728 := by
  norm_num [evenQuarticJ]

def a6 (β : K) : K := 8*β
def a4 : K := 4
def a2 (β : K) : K := (2/3)*(β-2)
def a0 (β : K) : K := (2/27)*(3-β)
def normalization (β t : K) : K := a6 β*t^6+a4*t^4+a2 β*t^2+a0 β
def quotient1 (β x : K) : K := a6 β*x^3+a4*x^2+a2 β*x+a0 β
def quotient2 (β x : K) : K := x*quotient1 β x

theorem normalization_quotient1 (β t : K) :
    quotient1 β (t^2) = normalization β t := by
  unfold quotient1 normalization
  ring
theorem normalization_quotient2 (β t : K) :
    quotient2 β (t^2) = t^2*normalization β t := by
  rw [quotient2, normalization_quotient1]

theorem source_cubic_c6_zero (β : K) (hβ : β^2-2*β-2 = 0) :
    2*(a4 : K)^3-9*a6 β*a4*a2 β+27*(a6 β)^2*a0 β = 0 := by
  unfold a6 a4 a2 a0
  linear_combination (-128*β-64)*hβ

theorem source_quartic_I_zero (β : K) (hβ : β^2-2*β-2 = 0) :
    (a2 β)^2-3*(a4 : K)*a0 β = 0 := by
  unfold a2 a4 a0
  linear_combination (4/9 : K)*hβ

theorem source_quartic_J (β : K) (hβ : β^2-2*β-2 = 0) :
    9*(a4 : K)*a2 β*a0 β-27*a6 β*(a0 β)^2-2*(a2 β)^3 =
      128/27-16*β/9 := by
  unfold a4 a2 a0 a6
  linear_combination (16/3-16*β/9)*hβ

theorem source_quartic_J_nonzero (β : K) (hβ : β^2-2*β-2 = 0) :
    128/27-16*β/9 ≠ 0 := by
  intro h
  have hb : β = 8/3 := by linear_combination (-9/16 : K)*h
  rw [hb] at hβ
  norm_num at hβ

/-- The rational isogeny equation cleared by x^4. This polynomial identity
does not claim its extension as a morphism of elliptic curves. -/
theorem elliptic_isogeny_identity (x y : K) :
    y^2*(x^2-3)^2-x*(x^2-3*x+3)^3-6*x^2*(x^2-3*x+3)^2+
      3*x^3*(x^2-3*x+3) =
    (x^2-3)^2*(y^2-(x^3-3*x^2+3*x)) := by ring

theorem fixed_degree_arithmetic : (8 : ℕ)*8 = 64 ∧ (4 : ℕ)^3 = 64 := by
  norm_num

/-- Cardinality of labelled paths, once the independently enumerated 135
kernels are indexed. This is not a construction of geometric quotients. -/
theorem labelled_path_card : Fintype.card (Fin 135 × Fin 135) = 18225 := by
  norm_num [Fintype.card_prod]

theorem signed_row7_identity :
    (432 : ℤ)*451080529^4-9184114578^4 =
      -864*(229*1091*11471254229291)^2 := by norm_num

end ArithCoh.Parshin.PolarizationSwitch
