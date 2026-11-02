import FaltingsRRStalkNamedCompositeTargetReadback
import FaltingsRROriginalPrimeMeetingStalkLiteralReadback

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

/- Same explicit four schemes and original four morphisms as426, before
map identity, point arguments, point proofs, ideal or final readback. -/
local elab "stalkNamedCompositeDataApplication" : term => do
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
  let schemes : Array (String × Lean.Syntax) := #[
    ("X", ← `(term| ($c).X)),
    ("P", ← `(term| (meeting% actualRRPrimeClosure) $c $p)),
    ("Q", ← `(term| (meeting% actualRRPrimeClosure) $c $q)),
    ("Z", ← `(term| (meeting% actualRRPrimeMeeting) $c $p $q))]
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.originalSchemeNamedCompositeStalkTarget_readback
  let info ← Lean.getConstInfo name
  let mut app := Lean.mkConst name (info.levelParams.map (fun _ => Lean.Level.zero))
  for (label, stx) in schemes do
    let arg ← Lean.Elab.Term.withoutErrToSorry do
      let value ← Lean.Elab.Term.elabTerm stx none
      Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
      Lean.instantiateMVars value
    app := Lean.mkApp app arg
    err.putStrLn ("COMPOSITE SCHEME " ++ label ++ " bound hash=" ++ toString (hash arg))
    err.flush
  let args : Array (String × Lean.Syntax) := #[
    ("f", ← `(term| pullback.fst ((meeting% actualRRPrimeImmersion) $c $p)
      ((meeting% actualRRPrimeImmersion) $c $q))),
    ("ip", ← `(term| (meeting% actualRRPrimeImmersion) $c $p)),
    ("iq", ← `(term| (meeting% actualRRPrimeImmersion) $c $q)),
    ("namedImmersion", ← `(term| (meeting% actualRRPrimeMeetingImmersion) $c $p $q))]
  for (label, stx) in args do
    err.putStrLn ("COMPOSITE ARGUMENT BEGIN " ++ label)
    err.flush
    let arg ← Lean.Elab.Term.withoutErrToSorry do
      let value ← Lean.Elab.Term.elabTerm stx none
      Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
      Lean.instantiateMVars value
    let argType ← Lean.Meta.inferType arg
    err.putStrLn ("COMPOSITE ARGUMENT ELABORATED " ++ label ++ " termHash=" ++ toString (hash arg) ++
      " typeHash=" ++ toString (hash argType) ++ " typeHead=" ++ toString argType.getAppFn.constName?)
    err.flush
    app ← Lean.Meta.mkAppM' app #[arg]
    let appType ← Lean.Meta.inferType app
    err.putStrLn ("COMPOSITE ARGUMENT APPLIED " ++ label ++ " appHash=" ++ toString (hash app) ++
      " typeHash=" ++ toString (hash appType) ++ " typeHead=" ++ toString appType.getAppFn.constName?)
    err.flush
  err.putStrLn "NAMED COMPOSITE DATA-ONLY EXACT PARTIAL APPLICATION RETURNED"
  err.flush
  return app

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN actualRRPrimeMeeting_secondIdeal_namedData"
  err.flush : IO Unit)

/-- Exact original named-map data prefix of accepted421. -/
def actualRRPrimeMeeting_secondIdeal_namedData (p q : Prime) :=
  stalkNamedCompositeDataApplication

#eval (do
  let err ← IO.getStderr
  err.putStrLn "actualRRPrimeMeeting_secondIdeal_namedData SYNCHRONOUS DECLARATION RETURNED"
  err.flush : IO Unit)

end ArithCoh.Faltings.RiemannRochConstruction

#check @ArithCoh.Faltings.RiemannRochConstruction.actualRRPrimeMeeting_secondIdeal_namedData
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRPrimeMeeting_secondIdeal_namedData
open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.actualRRPrimeMeeting_secondIdeal_namedData
  let axioms ← Lean.collectAxioms name
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
