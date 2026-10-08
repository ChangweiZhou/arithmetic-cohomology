module

public import RequestProject.Parshin.FermatVojta.CoupledCounting

/-!
# Conditional Fermat-cover descent and the unresolved arithmetic defect

The untruncated field-Vojta inequality is an EXPLICIT CONJECTURAL input.
Logcanonical height functoriality and the field-discriminant/truncated-count
comparison are separately supplied. Their constants survive the descent.
An arithmetic-discriminant inequality instead leaves its normalization and
metric defect present; no desired field saving is assumed or proved.

Sources: Vojta, A more general abc conjecture, Conjecture 2.1, Lemma 3.5
and Theorem 3.1, https://arxiv.org/pdf/math/9806171 ; and the author-hosted
Diophantine Approximation and Nevanlinna Theory, Proposition 31.2,
https://math.berkeley.edu/~vojta/cime/cime.pdf . These are numerical consumers,
not constructions of number fields, heights, regular models, or exceptional sets.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace ArithCoh.Parshin.FermatVojta

/-- A value-level statement of the conjectural untruncated field-Vojta
inequality. Its use must be justified on bounded-degree lifts outside the
conjecture's exceptional set. -/
def FieldVojtaInput (logcanonicalHeight upstairsCount fieldDiscriminant
    epsilon ampleHeight constant : ℝ) : Prop :=
  logcanonicalHeight ≤ upstairsCount + fieldDiscriminant +
    epsilon * ampleHeight + constant

/-- Value-level arithmetic analogue. Replacing its discriminant requires
a proved comparison, including the entire metric and integral defect. -/
def ArithmeticVojtaInput (logcanonicalHeight upstairsCount arithmeticDiscriminant
    epsilon ampleHeight constant : ℝ) : Prop :=
  logcanonicalHeight ≤ upstairsCount + arithmeticDiscriminant +
    epsilon * ampleHeight + constant

/-- Standard field-Vojta plus the coupled comparison gives the coefficient
`1 - 3/n - epsilon`. The lower logcanonical height and upper boundary-height
errors, base field discriminant, and all comparison constants remain explicit. -/
theorem field_vojta_descent {H logcanonicalHeight upstairsCount liftFieldDisc
    baseFieldDisc truncatedCount divisorHeight epsilon heightError
    divisorHeightError vojtaConstant comparisonConstant : ℝ}
    {n : ℕ} (hn : 0 < n)
    (hheight : H - heightError ≤ logcanonicalHeight)
    (hdivisor : divisorHeight ≤ 3 * H + divisorHeightError)
    (hvojta : FieldVojtaInput logcanonicalHeight upstairsCount liftFieldDisc
      epsilon H vojtaConstant)
    (hcomparison : upstairsCount + liftFieldDisc ≤ truncatedCount + baseFieldDisc +
      divisorHeight / (n : ℝ) + comparisonConstant) :
    (1 - 3 / (n : ℝ) - epsilon) * H ≤ truncatedCount + baseFieldDisc +
      (heightError + divisorHeightError / (n : ℝ) +
        vojtaConstant + comparisonConstant) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hdiv := div_le_div_of_nonneg_right hdivisor hnR.le
  have hdivEq : (3 * H + divisorHeightError) / (n : ℝ) =
      (3 / (n : ℝ)) * H + divisorHeightError / (n : ℝ) := by ring
  rw [hdivEq] at hdiv
  unfold FieldVojtaInput at hvojta
  nlinarith

/-- A rational base point has relative field discriminant zero. -/
theorem rational_field_vojta_descent {H logcanonicalHeight upstairsCount liftFieldDisc
    truncatedCount divisorHeight epsilon heightError divisorHeightError
    vojtaConstant comparisonConstant : ℝ}
    {n : ℕ} (hn : 0 < n)
    (hheight : H - heightError ≤ logcanonicalHeight)
    (hdivisor : divisorHeight ≤ 3 * H + divisorHeightError)
    (hvojta : FieldVojtaInput logcanonicalHeight upstairsCount liftFieldDisc
      epsilon H vojtaConstant)
    (hcomparison : upstairsCount + liftFieldDisc ≤ truncatedCount +
      divisorHeight / (n : ℝ) + comparisonConstant) :
    (1 - 3 / (n : ℝ) - epsilon) * H ≤ truncatedCount +
      (heightError + divisorHeightError / (n : ℝ) +
        vojtaConstant + comparisonConstant) := by
  simpa using field_vojta_descent (baseFieldDisc := 0) hn hheight
    hdivisor hvojta (by simpa using hcomparison)

/-- Arithmetic Vojta and the exact discriminant difference retain the
defect. A determinant-line identity alone does not remove it. -/
theorem arithmetic_vojta_descent_with_defect {H logcanonicalHeight upstairsCount
    liftFieldDisc arithmeticDisc defect baseFieldDisc truncatedCount divisorHeight
    epsilon heightError divisorHeightError vojtaConstant comparisonConstant : ℝ}
    {n : ℕ} (hn : 0 < n)
    (hheight : H - heightError ≤ logcanonicalHeight)
    (hdivisor : divisorHeight ≤ 3 * H + divisorHeightError)
    (hvojta : ArithmeticVojtaInput logcanonicalHeight upstairsCount arithmeticDisc
      epsilon H vojtaConstant)
    (hdefect : arithmeticDisc = liftFieldDisc + defect)
    (hcomparison : upstairsCount + liftFieldDisc ≤ truncatedCount + baseFieldDisc +
      divisorHeight / (n : ℝ) + comparisonConstant) :
    (1 - 3 / (n : ℝ) - epsilon) * H ≤ truncatedCount + baseFieldDisc + defect +
      (heightError + divisorHeightError / (n : ℝ) +
        vojtaConstant + comparisonConstant) := by
  have hcomp : upstairsCount + arithmeticDisc ≤
      (truncatedCount + defect) + baseFieldDisc +
        divisorHeight / (n : ℝ) + comparisonConstant := by
    rw [hdefect]
    linarith
  have h := field_vojta_descent (truncatedCount := truncatedCount + defect)
    hn hheight hdivisor hvojta hcomp
  linarith

/-- A proved global correlated comparison of the arithmetic discriminant
and counting would close the remaining descent. This is a criterion, not
an assertion that such a comparison exists or follows from S6. -/
theorem joint_arithmetic_comparator_descent {H logcanonicalHeight upstairsCount
    arithmeticDisc baseFieldDisc truncatedCount divisorHeight epsilon heightError
    divisorHeightError vojtaConstant jointConstant : ℝ}
    {n : ℕ} (hn : 0 < n)
    (hheight : H - heightError ≤ logcanonicalHeight)
    (hdivisor : divisorHeight ≤ 3 * H + divisorHeightError)
    (hvojta : ArithmeticVojtaInput logcanonicalHeight upstairsCount arithmeticDisc
      epsilon H vojtaConstant)
    (hjoint : upstairsCount + arithmeticDisc ≤ truncatedCount + baseFieldDisc +
      divisorHeight / (n : ℝ) + jointConstant) :
    (1 - 3 / (n : ℝ) - epsilon) * H ≤ truncatedCount + baseFieldDisc +
      (heightError + divisorHeightError / (n : ℝ) +
        vojtaConstant + jointConstant) := by
  exact field_vojta_descent hn hheight hdivisor hvojta hjoint

/-- Dividing by a positive descent coefficient gives the logarithmic
abc-shaped estimate, with the constant divided by that coefficient. -/
theorem abc_coefficient_consumer {H truncatedCount C coefficient : ℝ}
    (hcoefficient : 0 < coefficient)
    (hdescent : coefficient * H ≤ truncatedCount + C) :
    H ≤ (1 / coefficient) * truncatedCount + C / coefficient := by
  have h : H ≤ (truncatedCount + C) / coefficient :=
    (le_div_iff₀' hcoefficient).mpr hdescent
  calc
    H ≤ (truncatedCount + C) / coefficient := h
    _ = (1 / coefficient) * truncatedCount + C / coefficient := by ring

/-- Choose the cover exponent and Vojta epsilon so the reciprocal descent
coefficient is at most the requested abc coefficient. Constants stay visible. -/
theorem abc_epsilon_consumer {H truncatedCount C epsilon eta : ℝ} {n : ℕ}
    (hcoefficient : 0 < 1 - 3 / (n : ℝ) - epsilon)
    (hcount : 0 ≤ truncatedCount)
    (hchoice : 1 / (1 - 3 / (n : ℝ) - epsilon) ≤ 1 + eta)
    (hdescent : (1 - 3 / (n : ℝ) - epsilon) * H ≤ truncatedCount + C) :
    H ≤ (1 + eta) * truncatedCount + C / (1 - 3 / (n : ℝ) - epsilon) := by
  have h := abc_coefficient_consumer hcoefficient hdescent
  have hmul := mul_le_mul_of_nonneg_right hchoice hcount
  linarith

end ArithCoh.Parshin.FermatVojta
