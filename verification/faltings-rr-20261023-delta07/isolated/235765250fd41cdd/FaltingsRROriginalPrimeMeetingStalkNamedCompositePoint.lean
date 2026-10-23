import FaltingsRROriginalPrimeMeetingStalkNamedPoints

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
  err.putStrLn "BEGIN actualRRPrimeMeeting_secondIdeal_namedCompositePoint"
  err.flush : IO Unit)

/-- Next unchanged argument of the original named-composite application. -/
def actualRRPrimeMeeting_secondIdeal_namedCompositePoint (p q : Prime) (z : Z[p,q]) :=
  let iq := ι[q]
  let hpoint := (meetingReadback% actualRRMeetingSecondSourcePoint_readback) C p q z
  let e := (meetingTransport% actualRRMeetingSecondPoint_eq) C p q z
  let e' := (congrArg (fun t => iq t) hpoint).symm.trans e
  actualRRPrimeMeeting_secondIdeal_namedPoints C p q z e' 

#eval (do
  let err ← IO.getStderr
  err.putStrLn "actualRRPrimeMeeting_secondIdeal_namedCompositePoint SYNCHRONOUS DECLARATION RETURNED"
  err.flush : IO Unit)

end ArithCoh.Faltings.RiemannRochConstruction

#check @ArithCoh.Faltings.RiemannRochConstruction.actualRRPrimeMeeting_secondIdeal_namedCompositePoint
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRPrimeMeeting_secondIdeal_namedCompositePoint
open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.actualRRPrimeMeeting_secondIdeal_namedCompositePoint
  let axioms ← Lean.collectAxioms name
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
