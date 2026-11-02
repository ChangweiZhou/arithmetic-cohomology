import FaltingsRRActualDistinctPrimeReadback

set_option stderrAsMessages false
run_cmd do
  let stream ← IO.getStderr
  stream.putStrLn "ACCEPTED ORIGINAL TRANSPORT AND LITERAL CAST READBACK IMPORTED"
  stream.flush

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Faltings.Calculus ArithCoh.RelativeCanonical
open scoped Classical BigOperators
local macro "actualMeeting%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualDistinctPrimeMeeting
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "actualTransport%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualDistinctPrimeTransport
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K)

run_cmd do
  let stream ← IO.getStderr
  stream.putStrLn "BEGIN actualRRMeetingFirstSourcePoint"
  stream.flush

private def actualRRMeetingFirstSourcePoint (p q : (actualMeeting% actualRRPrime) C)
    (z : (actualMeeting% actualRRPrimeMeeting) C p q) :
    (actualMeeting% actualRRPrimeClosure) C p :=
  pullback.fst ((actualMeeting% actualRRPrimeImmersion) C p)
    ((actualMeeting% actualRRPrimeImmersion) C q) z

run_cmd do
  let stream ← IO.getStderr
  stream.putStrLn "BEGIN actualRRMeetingFirstStalkIdeal"
  stream.flush

private def actualRRMeetingFirstStalkIdeal (p q : (actualMeeting% actualRRPrime) C)
    (z : (actualMeeting% actualRRPrimeMeeting) C p q) :
    Ideal (C.X.presheaf.stalk ((actualMeeting% actualRRPrimeMeetingImmersion) C p q z)) :=
  (actualTransport% actualRRPrimeStalkIdeal) C p
    (actualRRMeetingFirstSourcePoint C p q z)

private abbrev actualRRMeetingSecondStalkIdeal :=
  (actualTransport% actualRRMeetingSecondStalkIdeal) C

run_cmd do
  let stream ← IO.getStderr
  stream.putStrLn "BEGIN actualRRMeetingTwoStalkIdeals"
  stream.flush

private def actualRRMeetingTwoStalkIdeals (p q : (actualMeeting% actualRRPrime) C)
    (j : Fin 2) (z : (actualMeeting% actualRRPrimeMeeting) C p q) :
    Ideal (C.X.presheaf.stalk ((actualMeeting% actualRRPrimeMeetingImmersion) C p q z)) :=
  if j = 0 then actualRRMeetingFirstStalkIdeal C p q z
  else actualRRMeetingSecondStalkIdeal C p q z

run_cmd do
  let stream ← IO.getStderr
  stream.putStrLn "BEGIN actualRRMeetingTwoStalkIdeals_isPrincipal"
  stream.flush

private theorem actualRRMeetingTwoStalkIdeals_isPrincipal [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (p q : (actualMeeting% actualRRPrime) C) :
    ∀ j z, (actualRRMeetingTwoStalkIdeals C p q j z).IsPrincipal := by
  intro j z
  by_cases hj : j = 0
  · simp only [actualRRMeetingTwoStalkIdeals, if_pos hj, actualRRMeetingFirstStalkIdeal]
    exact (actualTransport% actualRRPrimeStalkIdeal_isPrincipal) C hregular hdim p
      (actualRRMeetingFirstSourcePoint C p q z)
  · simp only [actualRRMeetingTwoStalkIdeals, if_neg hj]
    exact (actualTransport% actualRRMeetingSecondStalkIdeal_isPrincipal) C hregular hdim p q z

#print axioms actualRRMeetingTwoStalkIdeals_isPrincipal

run_cmd do
  let stream ← IO.getStderr
  stream.putStrLn "BEGIN actualRRMeetingTwoStalkIdeals_sup"
  stream.flush

private theorem actualRRMeetingTwoStalkIdeals_sup (p q : (actualMeeting% actualRRPrime) C)
    (z : (actualMeeting% actualRRPrimeMeeting) C p q) :
    actualRRMeetingTwoStalkIdeals C p q (0 : Fin 2) z ⊔
        actualRRMeetingTwoStalkIdeals C p q (1 : Fin 2) z =
      actualRRMeetingFirstStalkIdeal C p q z ⊔ actualRRMeetingSecondStalkIdeal C p q z := by
  simp only [actualRRMeetingTwoStalkIdeals, if_true,
    if_neg (show (1 : Fin 2) ≠ 0 from by decide)]

#print axioms actualRRMeetingTwoStalkIdeals_sup

/- Exact off-diagonal local quotient evaluation, with both actual stalk
kernels and their generators constructed above. Existing owner proves the
equation/ideal quotient-length identity; no length comparison is assumed. -/
run_cmd do
  let stream ← IO.getStderr
  stream.putStrLn "BEGIN actualRRDistinctPrimeCartier_length_application"
  stream.flush

private theorem actualRRDistinctPrimeCartier_length_application [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (p q : (actualMeeting% actualRRPrime) C) (hpq : p ≠ q) :
    letI : Finite ((actualMeeting% actualRRPrimeMeeting) C p q) :=
      (actualMeeting% actualRRDistinctPrimeMeeting_finite) C hdim p q hpq
    letI : Fintype ((actualMeeting% actualRRPrimeMeeting) C p q) := Fintype.ofFinite _
    let point := (actualMeeting% actualRRPrimeMeetingImmersion) C p q
    let ideals := actualRRMeetingTwoStalkIdeals C p q
    let equations := schemeCartierEquationOfIdeal C.X point ideals
      (actualRRMeetingTwoStalkIdeals_isPrincipal C hregular hdim p q)
    (∑ z : (actualMeeting% actualRRPrimeMeeting) C p q,
      ((finiteCartierIntersectionAt C.X (point z)
        (equations 0 z) (equations 1 z)).toNat : ℝ) *
          Real.log (surfacePointResidueCard C.X (point z) : ℝ)) =
    ∑ z : (actualMeeting% actualRRPrimeMeeting) C p q,
      ((Module.length (C.X.presheaf.stalk (point z))
        ((C.X.presheaf.stalk (point z)) ⧸
          (actualRRMeetingFirstStalkIdeal C p q z ⊔
            actualRRMeetingSecondStalkIdeal C p q z))).toNat : ℝ) *
          Real.log (surfacePointResidueCard C.X (point z) : ℝ) := by
  letI : Finite ((actualMeeting% actualRRPrimeMeeting) C p q) :=
    (actualMeeting% actualRRDistinctPrimeMeeting_finite) C hdim p q hpq
  letI : Fintype ((actualMeeting% actualRRPrimeMeeting) C p q) := Fintype.ofFinite _
  apply Finset.sum_congr rfl
  intro z _
  rw [schemeCartierEquationOfIdeal_length]
  exact congrArg (fun J : Ideal (C.X.presheaf.stalk
      ((actualMeeting% actualRRPrimeMeetingImmersion) C p q z)) =>
    ((Module.length (C.X.presheaf.stalk ((actualMeeting% actualRRPrimeMeetingImmersion) C p q z))
      ((C.X.presheaf.stalk ((actualMeeting% actualRRPrimeMeetingImmersion) C p q z)) ⧸ J)).toNat : ℝ) *
      Real.log (surfacePointResidueCard C.X ((actualMeeting% actualRRPrimeMeetingImmersion) C p q z) : ℝ))
    (actualRRMeetingTwoStalkIdeals_sup C p q z)

/- Pointwise symmetry is an application of the existing intrinsic quotient
owner. This does NOT assert a global pairing symmetry or a self-intersection. -/
run_cmd do
  let stream ← IO.getStderr
  stream.putStrLn "BEGIN actualRRMeetingLocalLength_swap"
  stream.flush

private theorem actualRRMeetingLocalLength_swap (p q : (actualMeeting% actualRRPrime) C)
    (z : (actualMeeting% actualRRPrimeMeeting) C p q) :
    schemeCartierIdealIntersectionLength C.X ((actualMeeting% actualRRPrimeMeetingImmersion) C p q)
        (actualRRMeetingTwoStalkIdeals C p q) 0 1 z =
      schemeCartierIdealIntersectionLength C.X ((actualMeeting% actualRRPrimeMeetingImmersion) C p q)
        (actualRRMeetingTwoStalkIdeals C p q) 1 0 z :=
  schemeCartierIdealIntersectionLength_symm ((actualMeeting% actualRRPrimeMeetingImmersion) C p q)
    (actualRRMeetingTwoStalkIdeals C p q) 0 1 z

/- After substituting these actual ideals, the OFF-DIAGONAL hLocalKernel
leaf is precisely the right-hand sum above plus the original signed Green
sum. The displayed equality closes the equation-versus-original-ideal
quotient-length portion. The additional equality from the actual restricted
norm-line degree to that expression has NOT been claimed here. Neither
finiteness of each local length nor residue cardinality is inferred merely
from the use of toNat/Nat.card. Those geometric comparisons remain separate
consumer fields of the existing accepted local-length producers.
-/

#print axioms actualRRMeetingTwoStalkIdeals_isPrincipal
#print axioms actualRRDistinctPrimeCartier_length_application
#print axioms actualRRMeetingLocalLength_swap

end ArithCoh.Faltings.RiemannRochConstruction
