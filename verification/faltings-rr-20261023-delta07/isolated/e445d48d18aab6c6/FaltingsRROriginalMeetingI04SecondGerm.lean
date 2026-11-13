import FaltingsRROriginalMeetingI04FirstGerm
import FaltingsRROriginalPrimeMeetingStalk
import FaltingsRRActualIntersection

/-! Full-localization cardinality of the SAME
scheme-theoretic original p×q meeting, read back to the exact I04 surface
ideals and support. Affineness and finiteness are the existing geometric
instances, not a replacement ring, reduced intersection, or coefficient field. -/
noncomputable section
set_option autoImplicit false
set_option stderrAsMessages false
set_option Elab.async false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Faltings.Calculus
open scoped Classical BigOperators
local macro "meetingCard%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualDistinctPrimeMeeting
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "meetingCardLocal%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualDistinctPrimeLengthApplication
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "meetingCardTransport%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualDistinctPrimeTransport
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "intersectionCard%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualIntersection
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)
local notation "Prime" => (meetingCard% actualRRPrime) C
variable (p q : ((meetingCard% actualRRPrime) C))
local notation "Z" => (meetingCard% actualRRPrimeMeeting) C p q
local notation "i" => (meetingCard% actualRRPrimeMeetingImmersion) C p q
local notation "ip" => (meetingCard% actualRRPrimeImmersion) C p
local notation "iq" => (meetingCard% actualRRPrimeImmersion) C q

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRROriginalMeetingLogCardReadback.:"
  err.flush : IO Unit)

local instance : IsClosedImmersion ip := (meetingCard% actualRRPrimeImmersion_isClosedImmersion) C p

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRROriginalMeetingLogCardReadback.:"
  err.flush : IO Unit)

local instance : IsClosedImmersion iq := (meetingCard% actualRRPrimeImmersion_isClosedImmersion) C q

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRROriginalMeetingLogCardReadback.:"
  err.flush : IO Unit)

local instance : IsClosedImmersion i := (meetingCard% actualRRPrimeMeeting_isClosedImmersion) C p q

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN ORIGINAL I04 actualRRPrimeMeeting_I04_secondGerm"
  err.flush : IO Unit)

/-- The exact original germ application, before the concrete kernel-ideal rewrite. -/
noncomputable def actualRRPrimeMeeting_I04_secondGerm (z : Z) :=
  let U := (intersectionCard% actualRRStalkChart) C (i z)
  closedImmersion_stalkKernel_germ_at_equal_point
    iq (pullback.snd ip iq z) (i z)
      ((meetingCardTransport% actualRRMeetingSecondPoint_eq) C p q z)
      U.val.1 U.val.2 U.property

#eval (do
  let err ← IO.getStderr
  err.putStrLn "ORIGINAL I04 actualRRPrimeMeeting_I04_secondGerm DECLARATION RETURNED"
  err.flush : IO Unit)

end ArithCoh.Faltings.RiemannRochConstruction
#check @ArithCoh.Faltings.RiemannRochConstruction.actualRRPrimeMeeting_I04_secondGerm
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRPrimeMeeting_I04_secondGerm
open Lean Elab Command
run_cmd do
  for name in [``ArithCoh.Faltings.RiemannRochConstruction.actualRRPrimeMeeting_I04_secondGerm] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
