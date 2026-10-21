import FaltingsRRActualDistinctPrimeTransport

set_option stderrAsMessages false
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

/-- Definitional readback of the named native kernel to the literal original immersion. -/
private theorem actualRRPrimeStalkIdeal_readback (p : (actualMeeting% actualRRPrime) C)
    (z : (actualMeeting% actualRRPrimeClosure) C p) :
    (actualTransport% actualRRPrimeStalkIdeal) C p z =
      RingHom.ker (((actualMeeting% actualRRPrimeImmersion) C p).stalkMap z).hom := rfl

/-- Definitional readback retains the original second projection point. -/
private theorem actualRRMeetingSecondSourcePoint_readback
    (p q : (actualMeeting% actualRRPrime) C)
    (z : (actualMeeting% actualRRPrimeMeeting) C p q) :
    (actualTransport% actualRRMeetingSecondSourcePoint) C p q z =
      pullback.snd ((actualMeeting% actualRRPrimeImmersion) C p)
        ((actualMeeting% actualRRPrimeImmersion) C q) z := rfl

/-- Generic readback for the already-accepted original transport definition.
Keeping independent typed arguments prevents reduction of the geometric point
proof while checking the Eq.rec constructor. -/
private theorem actualRRStalkIdealTransport_readback {X : Scheme} {x y : X}
    (e : x = y) (I : Ideal (X.presheaf.stalk x)) :
    (actualTransport% actualRRStalkIdealTransport) e I = e ▸ I := rfl

#print axioms actualRRStalkIdealTransport_readback
run_cmd do
  let stream ← IO.getStderr
  stream.putStrLn "GENERIC ORIGINAL TRANSPORT READBACK CHECKED"
  stream.flush

/-- Only one definition is unfolded: the actual data stay named. -/
private theorem actualRRMeetingSecondStalkIdeal_named_readback
    (p q : (actualMeeting% actualRRPrime) C)
    (z : (actualMeeting% actualRRPrimeMeeting) C p q) :
    (actualTransport% actualRRMeetingSecondStalkIdeal) C p q z =
      (actualTransport% actualRRStalkIdealTransport)
        ((actualTransport% actualRRMeetingSecondPoint_eq) C p q z)
        ((actualTransport% actualRRPrimeStalkIdeal) C q
          ((actualTransport% actualRRMeetingSecondSourcePoint) C p q z)) := rfl

#print axioms actualRRMeetingSecondStalkIdeal_named_readback
run_cmd do
  let stream ← IO.getStderr
  stream.putStrLn "NAMED ACTUAL IDEAL READBACK CHECKED; BEGIN INFERRED TRANSITIVITY"
  stream.flush

/-- Inferred, literal original cast readback. No expanded target conversion. -/
private def actualRRMeetingSecondStalkIdeal_readback
    (p q : (actualMeeting% actualRRPrime) C)
    (z : (actualMeeting% actualRRPrimeMeeting) C p q) :=
  (actualRRMeetingSecondStalkIdeal_named_readback C p q z).trans
    (actualRRStalkIdealTransport_readback
      ((actualTransport% actualRRMeetingSecondPoint_eq) C p q z)
      ((actualTransport% actualRRPrimeStalkIdeal) C q
        ((actualTransport% actualRRMeetingSecondSourcePoint) C p q z)))

#print axioms actualRRPrimeStalkIdeal_readback
#print axioms actualRRMeetingSecondSourcePoint_readback
#print axioms actualRRMeetingSecondStalkIdeal_readback
run_cmd do
  let stream ← IO.getStderr
  stream.putStrLn "ACTUAL LITERAL CAST READBACK CHECKED"
  stream.flush
end ArithCoh.Faltings.RiemannRochConstruction
