import FaltingsRROriginalPullbackSurfaceQuotient
import FaltingsRRActualDistinctPrimeLengthApplication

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
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)
local notation "Prime" => (meeting% actualRRPrime) C
local notation "Z[" p "," q "]" => (meeting% actualRRPrimeMeeting) C p q
local notation "ι[" p "]" => (meeting% actualRRPrimeImmersion) C p
local notation "i[" p "," q "]" => (meeting% actualRRPrimeMeetingImmersion) C p q

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN ORIGINAL QUOTIENT EXPLICIT GLOBAL SECOND POINT DATA"
  err.flush : IO Unit)

/-- Exact original quotient application, cached only through its I/J data.
The first-ideal and second-ideal proofs are still required. -/
def actualRRPrimeMeeting_surfaceQuotientGlobalPointData (p q : Prime) (z : Z[p,q]) :=
  let ip := ι[p]
  let iq := ι[q]
  letI : IsClosedImmersion ip := (meeting% actualRRPrimeImmersion_isClosedImmersion) C p
  letI : IsClosedImmersion iq := (meeting% actualRRPrimeImmersion_isClosedImmersion) C q
  let h := (meeting% actualRRPrimeMeeting._proof_1) C p q
  let f := pullback.fst ip iq
  let i := (meeting% actualRRPrimeMeetingImmersion) C p q
  let zq := @pullback.snd Scheme _
    ((meeting% actualRRPrimeClosure) C p) ((meeting% actualRRPrimeClosure) C q)
    C.X ip iq (Scheme.Pullback.instHasPullback ip iq) z
  let I := (meetingLocal% actualRRMeetingFirstStalkIdeal) C p q z
  let J := (meetingTransport% actualRRMeetingSecondStalkIdeal) C p q z
  originalClosedImmersionPullback_surfaceQuotientEquivStalk
    (X := C.X) (P := (meeting% actualRRPrimeClosure) C p)
    (Q := (meeting% actualRRPrimeClosure) C q)
    ip iq h f rfl i rfl z zq rfl I J

#eval (do
  let err ← IO.getStderr
  err.putStrLn "ORIGINAL QUOTIENT EXPLICIT GLOBAL SECOND POINT DATA DECLARATION RETURNED"
  err.flush : IO Unit)

end ArithCoh.Faltings.RiemannRochConstruction

#check @ArithCoh.Faltings.RiemannRochConstruction.actualRRPrimeMeeting_surfaceQuotientGlobalPointData
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRPrimeMeeting_surfaceQuotientGlobalPointData
open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.actualRRPrimeMeeting_surfaceQuotientGlobalPointData
  let axioms ← Lean.collectAxioms name
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
