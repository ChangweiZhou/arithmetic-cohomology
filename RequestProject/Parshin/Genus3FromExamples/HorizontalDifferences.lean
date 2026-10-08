import RequestProject.DRR.HorizontalIteration.RelativeRR

/-! Second and third differences of actual repeatedly twisted coefficient
sheaves, using the proved insertion sequence. These are Picard-class
equalities, not canonical determinant-line or Hermitian isometries. -/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.Genus3FromExamples
open AlgebraicGeometry NumberField ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.DRR.HorizontalIteration

variable {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)

theorem horizontal_center_squared_second_difference (N : CurveLine C) :
    (N.up C E).lambda C ^ 2 * (N.down C E).lambda C ^ 2 =
      N.lambda C ^ 4 * selfNorm C E ^ 2 := by
  rw [lambda_up, lambda_down]
  apply Additive.ofMul.injective
  simp only [pow_two, pow_succ, pow_zero, mul_one, ofMul_mul, ofMul_inv]
  abel

theorem horizontal_up_squared_second_difference (N : CurveLine C) (n : ℕ) :
    (N.upIter C E (n+2)).lambda C ^ 2 * (N.upIter C E n).lambda C ^ 2 =
      (N.upIter C E (n+1)).lambda C ^ 4 * selfNorm C E ^ 2 := by
  have h := lambda_up_secondDifference C E (N.upIter C E n)
  have hs := congrArg (fun z => z^2) h
  simpa only [CurveLine.upIter, mul_pow, ← pow_mul] using hs

theorem horizontal_down_squared_second_difference (N : CurveLine C) (n : ℕ) :
    (N.downIter C E (n+2)).lambda C ^ 2 * (N.downIter C E n).lambda C ^ 2 =
      (N.downIter C E (n+1)).lambda C ^ 4 * selfNorm C E ^ 2 := by
  have h := lambda_down_secondDifference C E (N.downIter C E n)
  have hs := congrArg (fun z => z^2) h
  simpa only [CurveLine.downIter, mul_pow, ← pow_mul] using hs

theorem horizontal_up_third_difference (N : CurveLine C) (n : ℕ) :
    (N.upIter C E (n+3)).lambda C * (N.upIter C E (n+1)).lambda C ^ 3 =
      (N.upIter C E (n+2)).lambda C ^ 3 * (N.upIter C E n).lambda C := by
  have h₀ := lambda_up_secondDifference C E (N.upIter C E n)
  have h₁ := lambda_up_secondDifference C E (N.upIter C E (n+1))
  change (N.upIter C E (n+2)).lambda C * (N.upIter C E n).lambda C =
      (N.upIter C E (n+1)).lambda C ^ 2 * selfNorm C E at h₀
  change (N.upIter C E (n+3)).lambda C * (N.upIter C E (n+1)).lambda C =
      (N.upIter C E (n+2)).lambda C ^ 2 * selfNorm C E at h₁
  calc
    _ = ((N.upIter C E (n+3)).lambda C * (N.upIter C E (n+1)).lambda C) *
        (N.upIter C E (n+1)).lambda C ^ 2 := by group
    _ = ((N.upIter C E (n+2)).lambda C ^ 2 * selfNorm C E) *
        (N.upIter C E (n+1)).lambda C ^ 2 := by rw [h₁]
    _ = (N.upIter C E (n+2)).lambda C ^ 2 *
        ((N.upIter C E (n+1)).lambda C ^ 2 * selfNorm C E) := by
          ac_rfl
    _ = (N.upIter C E (n+2)).lambda C ^ 2 *
        ((N.upIter C E (n+2)).lambda C * (N.upIter C E n).lambda C) := by rw [← h₀]
    _ = _ := by group

theorem horizontal_down_third_difference (N : CurveLine C) (n : ℕ) :
    (N.downIter C E (n+3)).lambda C * (N.downIter C E (n+1)).lambda C ^ 3 =
      (N.downIter C E (n+2)).lambda C ^ 3 * (N.downIter C E n).lambda C := by
  have h₀ := lambda_down_secondDifference C E (N.downIter C E n)
  have h₁ := lambda_down_secondDifference C E (N.downIter C E (n+1))
  change (N.downIter C E (n+2)).lambda C * (N.downIter C E n).lambda C =
      (N.downIter C E (n+1)).lambda C ^ 2 * selfNorm C E at h₀
  change (N.downIter C E (n+3)).lambda C * (N.downIter C E (n+1)).lambda C =
      (N.downIter C E (n+2)).lambda C ^ 2 * selfNorm C E at h₁
  calc
    _ = ((N.downIter C E (n+3)).lambda C * (N.downIter C E (n+1)).lambda C) *
        (N.downIter C E (n+1)).lambda C ^ 2 := by group
    _ = ((N.downIter C E (n+2)).lambda C ^ 2 * selfNorm C E) *
        (N.downIter C E (n+1)).lambda C ^ 2 := by rw [h₁]
    _ = (N.downIter C E (n+2)).lambda C ^ 2 *
        ((N.downIter C E (n+1)).lambda C ^ 2 * selfNorm C E) := by ac_rfl
    _ = (N.downIter C E (n+2)).lambda C ^ 2 *
        ((N.downIter C E (n+2)).lambda C * (N.downIter C E n).lambda C) := by rw [← h₀]
    _ = _ := by group

end ArithCoh.Parshin.Genus3FromExamples
