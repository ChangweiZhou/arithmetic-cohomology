module
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.OcticPrym

def f (t x : ℚ) := x*(x-1)*(x-t)

theorem old_equation (t x : ℚ) (hx : x ≠ 0) :
    x^16*((1/x)^7*(1-1/x)^3*(1-t/x)^3) = (f t x)^3 := by
  unfold f; field_simp <;> ring

theorem birational_forward {Z F : ℚ} (hF : F ≠ 0) (hZ : Z^8 = F^3) :
    (Z^3/F)^8 = F ∧ (Z^3/F)^3 = Z := by
  constructor
  · rw [div_pow]
    apply (div_eq_iff (pow_ne_zero 8 hF)).mpr
    calc (Z^3)^8 = (Z^8)^3 := by ring
         _ = F*F^8 := by rw [hZ]; ring
  · rw [div_pow]
    apply (div_eq_iff (pow_ne_zero 3 hF)).mpr
    calc (Z^3)^3 = Z*Z^8 := by ring
         _ = Z*F^3 := by rw [hZ]

theorem birational_inverse {y F : ℚ} (hF : F ≠ 0) (hy : y^8 = F) :
    (y^3)^8 = F^3 ∧ (y^3)^3/F = y := by
  constructor
  · calc (y^3)^8 = (y^8)^3 := by ring
         _ = F^3 := by rw [hy]
  · apply (div_eq_iff hF).mpr
    calc (y^3)^3 = y*y^8 := by ring
         _ = y*F := by rw [hy]

theorem inner_equation (r ξ : ℚ) : f (r^4) (r^4*ξ) = r^8*(ξ*(ξ-1)*(r^4*ξ-1)) := by
  unfold f; ring

theorem reciprocal_equation (t ξ : ℚ) (ht : t ≠ 0) :
    f t (t*ξ) = t^3*f (1/t) ξ := by unfold f; field_simp <;> ring

theorem quotient_node {U V r : ℚ} (h : U*V = r) : U^2*V^2 = r^2 := by rw [← h]; ring

/-- Riemann--Hurwitz arithmetic, after the normalized-cover realization. -/
theorem genus_calculations :
    (2:ℤ)*7-2 = -2*8+4*(8-1) ∧
    (2:ℤ)*3-2 = -2*4+4*(4-1) ∧
    (2:ℤ)*3-2 = -2*8+(8-1)+(8-1)+(8-2) ∧
    (2:ℤ)*3-2 = -2*8+(8-2)+(8-1)+(8-1) ∧
    (2:ℤ)*1-2 = -2*4+(4-1)+(4-1)+(4-2) ∧
    (7:ℤ)-3=4 ∧ (2:ℕ)^(2*3)=64 := by norm_num

def regularPairs : Finset (ℕ × ℕ) := {(3,0),(4,0),(5,0),(6,0),(6,1),(7,0),(7,1)}

theorem differential_enumeration {j i : ℕ} (hj : 1 ≤ j) (hj7 : j ≤ 7) :
    (9+8*i ≤ 3*j) ↔ (j,i) ∈ regularPairs := by
  simp only [regularPairs,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
  omega

theorem odd_enumeration {j i : ℕ} (hj : 1 ≤ j) (hj7 : j ≤ 7) :
    (9+8*i ≤ 3*j ∧ j%2=1) ↔ (j,i) ∈ ({(3,0),(5,0),(7,0),(7,1)} : Finset (ℕ × ℕ)) := by
  simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
  omega

theorem frame_orders :
    (4:ℤ)-3=1 ∧ (4:ℤ)-5+1=0 ∧ (4:ℤ)-7+3=0 ∧
    (8:ℤ)-7=1 ∧ (1:ℤ)+3=4 ∧
    (-1/8:ℚ)+(-7/8)+(-13/8)+(-5/8) = -13/4 ∧
    (1:ℚ)-13/4 = -9/4 := by norm_num

/-- Coefficients in dU/U: the node expressions are polynomials U,V,V³,U. -/
theorem node_forms {U V r : ℚ} (h : U*V=r) (hU : U ≠ 0) :
    r/U = V ∧ r^3/U^3 = V^3 := by rw [← h]; constructor <;> field_simp <;> ring

/-- Divisors are coefficient vectors at zero, one and infinity.
This records the rational section, rather than merely a degree equality. -/
def alphaDiv : Fin 3 → ℚ := ![-1,-1,9/4]
def tDiv : Fin 3 → ℚ := ![1,0,-1]
def tMinusOneDiv : Fin 3 → ℚ := ![0,1,-1]

theorem specified_section_divisor (i : Fin 3) :
    4*alphaDiv i+4*tDiv i+4*tMinusOneDiv i = (![0,0,1] : Fin 3 → ℚ) i := by
  fin_cases i <;> norm_num [alphaDiv,tDiv,tMinusOneDiv]

theorem integral_cover_orders (i : Fin 3) :
    8*alphaDiv i = (![-8,-8,18] : Fin 3 → ℚ) i := by
  fin_cases i <;> norm_num [alphaDiv]

theorem hodge_degree : (-1:ℚ)-1+9/4=1/4 := by norm_num

theorem normalized_thickness {e r t : ℝ} (he : 0 < e) (ht : t=4*r) :
    (2*r+2*r)/e=t/e ∧ (r+r)/e=t/(2*e) := by constructor <;> field_simp <;> linarith

/-- The prescribed section UV(U-V) of O(3) is the integer product. -/
theorem boundary_section (u v : ℤ) : u*v*(u-v)=u^2*v-u*v^2 := by ring
theorem cubing_preserves_odd (j : ℕ) : (3*j)%2=j%2 := by omega

theorem fixed_cover_degree : (8:ℕ)*8=64 ∧ (8:ℚ)*(-1) = -8 ∧
    (8:ℚ)*(9/4)=18 ∧ (8:ℕ)*2=16 ∧ (4:ℕ)*16=64 := by norm_num
end ArithCoh.Parshin.OcticPrym
