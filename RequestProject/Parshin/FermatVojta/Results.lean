module

public import RequestProject.Parshin.FermatVojta.ContactCounting
public import RequestProject.Parshin.FermatVojta.Descent

/-!
# Composed conditional Fermat--Vojta descent

This endpoint derives the coupled cover bound from the finite-place extension
table, contact pullback, tame different formula, height decomposition, and
bounded excluded-place correction; the desired coupled bound is not a premise.
The boundary is explicitly identified with positive base contact.

`FieldVojtaInput` remains conjectural. Actual number fields, projective divisor
models, bounded-degree lifts, and height functoriality are not constructed by
this value-level consumer. Both local/global normalizations must use the same
base degree, and the global discriminant correction remains an explicit input.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.FermatVojta

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]

/-- Conditional descent from the standard local contact/different data,
with the complete constant retained. Field Vojta is the conjectural input. -/
theorem standard_contact_field_vojta_descent
    (above : W → V) (m : V → ℕ) (s e f : W → ℕ)
    (boundary : Finset V) (weight : V → ℝ) (differentExponent : W → ℝ)
    {baseDegree : ℝ} (hbaseDegree : 0 < baseDegree)
    {relativeDegree : ℕ} (hrelativeDegree : 0 < relativeDegree)
    {n : ℕ} (hn : 0 < n)
    (hfundamental : ∀ v, ∑ w ∈ Finset.univ.filter (fun w => above w = v),
      e w * f w = relativeDegree)
    (hcontact : ∀ w, n * s w = e w * m (above w))
    (hboundary : ∀ v, v ∈ boundary ↔ 0 < m v)
    (hweight : ∀ v, 0 ≤ weight v)
    (htame : ∀ w, differentExponent w =
      if 0 < m (above w) then (e w : ℝ) - 1 else 0)
    {baseFieldDisc liftFieldDisc correction globalConstant divisorHeight
      proximity modelError countConstant H logcanonicalHeight
      heightError divisorHeightError epsilon vojtaConstant : ℝ}
    (hglobal : liftFieldDisc - baseFieldDisc =
      relativeDifferentCost above f differentExponent weight baseDegree relativeDegree + correction)
    (hcorrection : correction ≤ globalConstant)
    (hcountHeight : divisorHeight =
      baseMultiplicityCount m weight baseDegree + proximity + modelError)
    (hproximity : 0 ≤ proximity) (hmodelError : |modelError| ≤ countConstant)
    (hheight : H - heightError ≤ logcanonicalHeight)
    (hdivisorHeight : divisorHeight ≤ 3 * H + divisorHeightError)
    (hvojta : FieldVojtaInput logcanonicalHeight
      (liftMultiplicityCount above s f weight baseDegree relativeDegree)
      liftFieldDisc epsilon H vojtaConstant) :
    (1 - 3 / (n : ℝ) - epsilon) * H ≤
      baseTruncatedCount boundary weight baseDegree + baseFieldDisc +
        (heightError + divisorHeightError / (n : ℝ) + vojtaConstant +
          (globalConstant + countConstant / (n : ℝ))) := by
  have htameBoundary (w : W) : differentExponent w =
      if above w ∈ boundary then (e w : ℝ) - 1 else 0 := by
    simpa only [hboundary (above w)] using htame w
  have hcoupled := standard_cover_coupled_upper above m s e f boundary weight
    differentExponent hbaseDegree hrelativeDegree hn hfundamental hcontact hweight
    htameBoundary hglobal hcorrection hcountHeight hproximity hmodelError
  exact field_vojta_descent hn hheight hdivisorHeight hvojta hcoupled

/-- Relative field discriminant zero for the base point removes only that
term; the entire excluded-place and metric/model correction remains. -/
theorem rational_contact_field_vojta_descent
    (above : W → V) (m : V → ℕ) (s e f : W → ℕ)
    (boundary : Finset V) (weight : V → ℝ) (differentExponent : W → ℝ)
    {baseDegree : ℝ} (hbaseDegree : 0 < baseDegree)
    {relativeDegree : ℕ} (hrelativeDegree : 0 < relativeDegree)
    {n : ℕ} (hn : 0 < n)
    (hfundamental : ∀ v, ∑ w ∈ Finset.univ.filter (fun w => above w = v),
      e w * f w = relativeDegree)
    (hcontact : ∀ w, n * s w = e w * m (above w))
    (hboundary : ∀ v, v ∈ boundary ↔ 0 < m v)
    (hweight : ∀ v, 0 ≤ weight v)
    (htame : ∀ w, differentExponent w =
      if 0 < m (above w) then (e w : ℝ) - 1 else 0)
    {liftFieldDisc correction globalConstant divisorHeight proximity modelError
      countConstant H logcanonicalHeight heightError divisorHeightError
      epsilon vojtaConstant : ℝ}
    (hglobal : liftFieldDisc =
      relativeDifferentCost above f differentExponent weight baseDegree relativeDegree + correction)
    (hcorrection : correction ≤ globalConstant)
    (hcountHeight : divisorHeight =
      baseMultiplicityCount m weight baseDegree + proximity + modelError)
    (hproximity : 0 ≤ proximity) (hmodelError : |modelError| ≤ countConstant)
    (hheight : H - heightError ≤ logcanonicalHeight)
    (hdivisorHeight : divisorHeight ≤ 3 * H + divisorHeightError)
    (hvojta : FieldVojtaInput logcanonicalHeight
      (liftMultiplicityCount above s f weight baseDegree relativeDegree)
      liftFieldDisc epsilon H vojtaConstant) :
    (1 - 3 / (n : ℝ) - epsilon) * H ≤
      baseTruncatedCount boundary weight baseDegree +
        (heightError + divisorHeightError / (n : ℝ) + vojtaConstant +
          (globalConstant + countConstant / (n : ℝ))) := by
  simpa using standard_contact_field_vojta_descent
    (baseFieldDisc := 0) above m s e f boundary weight differentExponent
    hbaseDegree hrelativeDegree hn hfundamental hcontact hboundary hweight htame
    (by simpa using hglobal) hcorrection hcountHeight hproximity hmodelError
    hheight hdivisorHeight hvojta

end ArithCoh.Parshin.FermatVojta
