import FaltingsRROriginalPrimeMeetingStalkLiteralReadback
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

/- Return the exact data prefix of the failed60 application. The transient
elaboration uses its unchanged ring, ideal and stalk-map arguments. Only the
three proof arguments are dropped; the resulting ordinary declaration still
requires kernel checking and its own full-type/fatal axiom audit. -/
local elab "originalStalkPasteData" : term => do
  let err ← IO.getStderr
  let getLocalTerm (name : Lean.Name) : Lean.Elab.Term.TermElabM (Lean.TSyntax `term) := do
    let mut found : Option Lean.LocalDecl := none
    for decl in (← Lean.getLCtx) do
      if decl.userName.eraseMacroScopes == name then found := some decl
    let some decl := found | throwError "Missing exact original local {name}"
    Lean.Elab.Term.exprToSyntax (Lean.mkFVar decl.fvarId)
  let c ← getLocalTerm `C
  let p ← getLocalTerm `p
  let q ← getLocalTerm `q
  let z ← getLocalTerm `z
  err.putStrLn "STALK PASTE: exact60 transient application begins"
  err.flush
  let stx ← `(term|
    let ip := (meeting% actualRRPrimeImmersion) $c $p
    let iq := (meeting% actualRRPrimeImmersion) $c $q
    letI : IsClosedImmersion ip := (meeting% actualRRPrimeImmersion_isClosedImmersion) $c $p
    letI : IsClosedImmersion iq := (meeting% actualRRPrimeImmersion_isClosedImmersion) $c $q
    let h := actualRRPrimeMeeting_firstStalkKernelApplication $c $p $q $z
    let hread := actualRRPrimeMeeting_secondIdeal_literalReadback $c $p $q $z
    let f := (ip.stalkMap (pullback.fst ip iq $z)).hom
    (stalkPaste% actualRRMeeting_idealMapPaste) _ _ _ _ f h rfl hread)
  let mut full ← Lean.Elab.Term.withoutErrToSorry do
    let value ← Lean.Elab.Term.elabTerm stx none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    Lean.instantiateMVars value
  err.putStrLn "STALK PASTE: exact60 transient application elaborated"
  err.flush
  -- Only peel the outer original lets; do not reduce geometric constants.
  for _ in List.range 32 do
    match full with
    | .letE _ _ value body _ => full := body.instantiate1 value
    | .mdata _ body => full := body
    | _ => pure ()
  let name := Lean.mkPrivateNameCore `FaltingsRROriginalPullbackStalkKernel
    `ArithCoh.Faltings.RiemannRochConstruction.actualRRMeeting_idealMapPaste
  let args := full.getAppArgs
  unless full.getAppFn.constName? == some name && args.size == 12 do
    throwError "Expected exact original paste head and12 arguments, got {full.getAppFn.constName?}, {args.size}"
  let result := Lean.mkAppN full.getAppFn (args.extract 0 9)
  err.putStrLn ("STALK PASTE: exact data-only prefix returned, hash=" ++ toString (hash result))
  err.flush
  return result

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN actualRRPrimeMeeting_firstStalkKernelPasteData"
  err.flush : IO Unit)

/-- The exact original two ring carriers, instances, four ideals and stalk map,
before any of the three equality proofs is applied. -/
def actualRRPrimeMeeting_firstStalkKernelPasteData (p q : Prime) (z : Z[p,q]) :=
  originalStalkPasteData

#eval (do
  let err ← IO.getStderr
  err.putStrLn "actualRRPrimeMeeting_firstStalkKernelPasteData SYNCHRONOUS DECLARATION RETURNED"
  err.flush : IO Unit)

end ArithCoh.Faltings.RiemannRochConstruction

#check @ArithCoh.Faltings.RiemannRochConstruction.actualRRPrimeMeeting_firstStalkKernelPasteData
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRPrimeMeeting_firstStalkKernelPasteData
open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.actualRRPrimeMeeting_firstStalkKernelPasteData
  let axioms ← Lean.collectAxioms name
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
