module
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.YuanDGHThickness

/-- Conditional degree test: existence of the complete smooth family is a separate
geometric theorem. Boundary corrections and finite cover degree are explicit. -/
theorem smooth_family_degree_obstruction (lam D0 D1 N Xi correction d : ℝ)
    (hlam : 0 < lam) (h0 : D0 = 0) (h1 : D1 = 0)
    (hN : N = 12*lam) (hXi : Xi = 12*lam-N)
    (hc : correction = 0) (hd : 0 < d) :
    d*(D0+D1-3*lam+correction) < 0 ∧
    d*(Xi-3*lam) < 0 ∧ d*(N-9*lam) > 0 := by
  subst D0; subst D1; subst N; subst Xi; subst correction
  constructor
  · nlinarith [mul_pos hd hlam]
  constructor <;> nlinarith [mul_pos hd hlam]

theorem hodge_perturbation_threshold (lam t : ℝ) (hlam : 0 < lam)
    (hne : 0 ≤ -3*lam+t*lam) : 3 ≤ t := by nlinarith

theorem hyperelliptic_contact_degree (lam D0 D1 H : ℝ)
    (hlam : 0 < lam) (h0 : D0 = 0) (h1 : D1 = 0)
    (hH : H = 9*lam-D0-3*D1) : H = 9*lam ∧ 0 < H := by
  constructor <;> linarith

theorem quartic_pencil_arithmetic :
    (9:ℚ)-16 = -7 ∧ -7+4*4 = 9 ∧
    3+16-2*(-4) = 27 ∧ (9+27)/12 = 3 ∧ 3*3-27 = -18 := by
  norm_num

/-- A genuinely trivialized bounded metric difference transfers an unbounded ample
height. This does not assert boundedness for arbitrary degree-zero line bundles. -/
theorem unbounded_residual_of_unbounded_hodge {X : Type*}
    (h L E : X → ℝ) (c b : ℝ)
    (hunbounded : ∀ B : ℝ, ∃ x, B < h x)
    (hmetric : ∀ x, |L x-3*h x| ≤ b)
    (hE : ∀ x, 0 ≤ E x) :
    ∀ B : ℝ, ∃ x, B < L x+E x-c := by
  intro B
  obtain ⟨x, hx⟩ := hunbounded ((B+c+b)/3)
  have hm := (abs_le.mp (hmetric x)).1
  exact ⟨x, by linarith [hE x]⟩

end ArithCoh.Parshin.YuanDGHThickness
