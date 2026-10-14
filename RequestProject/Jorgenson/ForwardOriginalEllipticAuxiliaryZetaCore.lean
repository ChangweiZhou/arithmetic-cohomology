module

public import RequestProject.Jorgenson.ForwardOriginalEllipticCompletedMellinCore
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-! The exact existing auxiliary regularized-zeta definition and its completed-Mellin identity for s != 0. No zero derivative, eta value or determinant is accepted here. -/

@[expose] public noncomputable section

open Complex

namespace ArithCoh.Jorgenson.ForwardElliptic

open ArithCoh.Jorgenson.ForwardFlatTorus

/-- Constructed area-one zeta from the ACTUAL area-one
completed Mellin regular part; no determinant value is imposed. -/
def originalAreaOneRegularizedZeta
    (a b : ℝ) (hb : 0 < b) (s : ℂ) : ℂ :=
  (4*(Real.pi : ℂ))^(-s) *
    (s*originalAreaOneCompletedMellin₀ a b hb s -
      1 - s/(1-s)) / Complex.Gamma (s+1)

/-- The removable zero regularization is identical, when s!=0,
to its original theta Mellin /Gamma expression. -/
theorem originalAreaOneRegularizedZeta_eq_completed
    (a b : ℝ) (hb : 0 < b) {s : ℂ} (hs : s ≠ 0) :
    originalAreaOneRegularizedZeta a b hb s =
      (4*(Real.pi : ℂ))^(-s) *
        originalAreaOneCompletedMellin a b hb s /
          Complex.Gamma s := by
  rw [originalAreaOneRegularizedZeta,
    originalAreaOneCompletedMellin_eq_regularPart,
    Complex.Gamma_add_one s hs]
  have he :
      s*originalAreaOneCompletedMellin₀ a b hb s -
          1 - s/(1-s) =
      s*(originalAreaOneCompletedMellin₀ a b hb s -
          1/s - 1/(1-s)) := by
    rw [mul_sub,mul_sub,mul_one_div_cancel hs,mul_one_div]
  rw [he, ← mul_assoc,
    mul_comm ((4*(Real.pi : ℂ))^(-s)) s,
    mul_assoc,mul_div_mul_left _ _ hs]

end ArithCoh.Jorgenson.ForwardElliptic
end
