module
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.YuanDGHThickness

/-- The point/uniform mixture uses the supplied circle mean resistance l/6. -/
theorem loop_mean_resistance (g l : ℝ) (hg : g ≠ 0) :
    2*((g-1)/g)*(1/g)*(l/6)+(1/g)^2*(l/6) = (2*g-1)*l/(6*g^2) := by
  field_simp
  ring

theorem bridge_mean_resistance (i j g l : ℝ) (hg : g ≠ 0) (hs : i+j = g) :
    i/g+j/g = 1 ∧ 2*(i/g)*(j/g)*l = 2*i*j/g^2*l := by
  constructor
  · rw [← add_div, hs, div_self hg]
  · field_simp

/-- Finite-measure substitution in the Green/epsilon formula. The resistance integrals
are inputs; this theorem performs the exact normalization algebra. -/
theorem loop_epsilon (g l : ℝ) (hg : g ≠ 0) :
    (2*g-2)*((2*g-1)*l/(12*g^2)) + (2*g-2)*(l/(12*g^2)) =
      (g-1)/(3*g)*l := by field_simp; ring

theorem loop_vertex_green (g l : ℝ) (hg : g ≠ 0) :
    l/(6*g) - ((2*g-1)*l/(6*g^2))/2 = l/(12*g^2) := by
  field_simp; ring

theorem bridge_green (i j g l : ℝ) (hg : g ≠ 0) (hs : i+j = g) :
    j/g*l - (2*i*j/g^2*l)/2 = j^2/g^2*l ∧
    i/g*l - (2*i*j/g^2*l)/2 = i^2/g^2*l := by
  subst g
  constructor <;> field_simp <;> ring

theorem bridge_epsilon (i j g l : ℝ) (hg : g ≠ 0) (hs : i+j = g) :
    (2*g-2)*(i/g*(j^2/g^2*l)+j/g*(i^2/g^2*l)) +
      (2*i-1)*(j^2/g^2*l)+(2*j-1)*(i^2/g^2*l) =
      (4*i*j/g-1)*l := by
  subst g
  field_simp
  ring

theorem genus_three_graph_costs (l : ℝ) :
    ((3:ℝ)-1)/(3*3)*l = 2*l/9 ∧
    (4*(1:ℝ)*2/3-1)*l = 5*l/3 ∧
    l+2*l/9 = 11*l/9 ∧ l+5*l/3 = 8*l/3 := by
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem graph_cost_grows (l : ℝ) (hl : 0 < l) :
    0 < 2*l/9 ∧ 0 < 5*l/3 := by constructor <;> positivity

end ArithCoh.Parshin.YuanDGHThickness
