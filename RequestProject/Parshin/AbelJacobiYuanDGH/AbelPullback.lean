module
public import RequestProject.Parshin.AbelJacobiYuanDGH.Pairing
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.AbelJacobiYuanDGH

variable {V B : Type*} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup B] [Module ℚ B]

/-- Derive (2.1) from universal-divisor adjunction and Poincare comparison.
The pullback class A is not assumed to equal the resulting formula. -/
theorem abel_jacobi_pullback (p : Pairing (V := V) (B := B))
    (d : ℚ) (diagonal beta : V) (W alpha basePair A : B)
    (hdiag : p diagonal diagonal = -W)
    (hc : p diagonal beta = alpha) (hc' : p beta diagonal = alpha)
    (hb : p beta beta = basePair)
    (hPD : A = -p (d • diagonal-beta) (d • diagonal-beta)) :
    A = d^2 • W+(2*d) • alpha-basePair := by
  rw [hPD, square_sub, hdiag, hc, hc', hb]
  module

theorem extension_shift_invariance (d : ℚ) (W alpha basePair shift : B) :
    d^2 • W+(2*d) • (alpha+shift)-(basePair+(2*d) • shift) =
      d^2 • W+(2*d) • alpha-basePair := by module

/-- Derive the relative square (2.2) using the actual projection-rule evaluations
as inputs to a bilinear pairing; this is not a stored self-pairing assumption. -/
theorem abel_relative_square (p : Pairing (V := V) (B := B))
    (g d : ℚ) (W alpha basePair A : V) (N C betaPair : B)
    (hsym : ∀ x y, p x y = p y x)
    (hA : A = d^2 • W+(2*d) • alpha-basePair)
    (hWW : p W W = N) (hWa : p W alpha = C)
    (haa : p alpha alpha = betaPair)
    (hWb : p W basePair = (2*g-2) • betaPair)
    (hab : p alpha basePair = d • betaPair)
    (hbb : p basePair basePair = 0) :
    p A A = d^4 • N+(4*d^3) • C-(4*(g-1)*d^2) • betaPair := by
  rw [hA]
  simp only [map_sub, map_add, map_smul, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.smul_apply]
  rw [hsym alpha W, hsym basePair W, hsym basePair alpha,
    hWW, hWa, haa, hWb, hab, hbb]
  module

theorem mismatch_decomposition (g d : ℚ) (square N C betaPair mismatch : B)
    (hSquare : square = d^4 • N+(4*d^3) • C-(4*(g-1)*d^2) • betaPair)
    (hPD : (2*g-2)^2 • betaPair-(2*(2*g-2)*d) • C+d^2 • N = -mismatch) :
    (g-1) • square = (g*d^4) • N+d^2 • mismatch := by
  have hm : mismatch = -((2*g-2)^2 • betaPair-(2*(2*g-2)*d) • C+d^2 • N) := by
    rw [hPD]; simp
  rw [hSquare, hm]
  module

theorem genus_three_degree_one (square N mismatch : B)
    (h : (2:ℚ) • square = (3:ℚ) • N+mismatch) :
    square = (3/2:ℚ) • N+(1/2:ℚ) • mismatch := by
  apply smul_right_injective (M := B) (show (2:ℚ) ≠ 0 by norm_num)
  dsimp only
  rw [h]
  module

end ArithCoh.Parshin.AbelJacobiYuanDGH
