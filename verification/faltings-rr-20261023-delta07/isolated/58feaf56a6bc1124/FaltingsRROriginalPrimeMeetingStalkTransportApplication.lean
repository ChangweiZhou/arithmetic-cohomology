import FaltingsRRStalkDependentTransportReadback
import FaltingsRROriginalPrimeMeetingStalkApplication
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
  err.putStrLn "BEGIN ORIGINAL SECOND IDEAL TRANSPORT APPLICATION"
  err.flush : IO Unit)

/-- Apply the accepted dependent transport only. The literal endpoint proof
is composed from the original point equality and its accepted alias readback. -/
def actualRRPrimeMeeting_secondIdeal_transportApplication (p q : Prime) (z : Z[p,q]) :=
  let iq := ι[q]
  let zq := (meetingTransport% actualRRMeetingSecondSourcePoint) C p q z
  let hpoint := (meetingReadback% actualRRMeetingSecondSourcePoint_readback) C p q z
  let e := (meetingTransport% actualRRMeetingSecondPoint_eq) C p q z
  let e' := (congrArg (fun t => iq t) hpoint).symm.trans e
  let hkernel := (meetingReadback% actualRRPrimeStalkIdeal_readback) C q zq
  let hcast := originalDependentTransport_readback
    (fun t => iq t) (fun x => Ideal (C.X.presheaf.stalk x))
    hpoint e e'
    ((meetingTransport% actualRRPrimeStalkIdeal) C q zq)
    (fun t => RingHom.ker (iq.stalkMap t).hom) hkernel
  hcast

#eval (do
  let err ← IO.getStderr
  err.putStrLn "ORIGINAL TRANSPORT APPLICATION SYNCHRONOUS DECLARATION RETURNED"
  err.flush : IO Unit)

end ArithCoh.Faltings.RiemannRochConstruction

#check @ArithCoh.Faltings.RiemannRochConstruction.actualRRPrimeMeeting_secondIdeal_transportApplication
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRPrimeMeeting_secondIdeal_transportApplication
