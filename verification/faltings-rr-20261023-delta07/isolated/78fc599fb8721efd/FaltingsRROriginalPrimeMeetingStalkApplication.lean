import FaltingsRROriginalPullbackStalkKernel
import FaltingsRRActualDistinctPrimeReadback
import FaltingsRRActualDistinctPrimeLengthApplication
import FaltingsRRActualMeetingQuotientDonorPrefix

/-! The already used original horizontal quotient/stalk proof,
with only its affine-neighborhood receiver corrected. It now applies to the
SAME scheme-theoretic meeting of any two original primes, including vertical
primes. No new support, ideal, Cartier equation or compatibility is supplied. -/
noncomputable section
set_option autoImplicit false
set_option stderrAsMessages false
set_option Elab.async false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Faltings.Calculus ArithCoh.RelativeCanonical
open scoped Classical
local macro "meeting%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualDistinctPrimeMeeting
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "meetingLocal%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualDistinctPrimeLengthApplication
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "meetingTransport%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualDistinctPrimeTransport
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "meetingReadback%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualDistinctPrimeReadback
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "stalkPaste%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalPullbackStalkKernel
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)
local notation "Prime" => (meeting% actualRRPrime) C
local notation "Z[" p "," q "]" => (meeting% actualRRPrimeMeeting) C p q
local notation "ι[" p "]" => (meeting% actualRRPrimeImmersion) C p
local notation "i[" p "," q "]" => (meeting% actualRRPrimeMeetingImmersion) C p q

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN INFERRED ORIGINAL STALK APPLICATION"
  err.flush : IO Unit)

/-- The literal specialization of the accepted abstract stalk theorem.
The result is inferred before any original second-ideal readback/pasting. -/
def actualRRPrimeMeeting_firstStalkKernelApplication (p q : Prime) (z : Z[p,q]) :=
  let ip := ι[p]
  let iq := ι[q]
  letI : IsClosedImmersion ip := (meeting% actualRRPrimeImmersion_isClosedImmersion) C p
  letI : IsClosedImmersion iq := (meeting% actualRRPrimeImmersion_isClosedImmersion) C q
  originalClosedImmersionPullback_firstStalkKernel ip iq z
    ((meetingTransport% actualRRMeetingSecondPoint_eq) C p q z)

#eval (do
  let err ← IO.getStderr
  err.putStrLn "INFERRED ORIGINAL STALK APPLICATION SYNCHRONOUS DECLARATION RETURNED"
  err.flush : IO Unit)

end ArithCoh.Faltings.RiemannRochConstruction

#check @ArithCoh.Faltings.RiemannRochConstruction.actualRRPrimeMeeting_firstStalkKernelApplication
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRPrimeMeeting_firstStalkKernelApplication
