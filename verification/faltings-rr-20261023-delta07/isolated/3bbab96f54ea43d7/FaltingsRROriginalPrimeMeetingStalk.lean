import FaltingsRROriginalNamedPullbackSurfaceQuotient
import FaltingsRROriginalPrimeMeetingQuotientIdealReadback
import FaltingsRROriginalPrimeMeetingQuotientPointEquality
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

/-! Export the exact original term checked in525/538 as an ordinary safe
kernel definition. 538 localized resource blowup to Lean's optional nested-proof
abstraction of that already checked term. This command omits that transformation,
not kernel checking. The public type, original maps/ideals, and all proofs remain
unchanged; no auxiliary axiom or compatibility premise is introduced. -/
/-- Bounded elaboration error tags only. No environment/expression dump. -/
private def quotientKernelExceptionTag : Lean.Kernel.Exception → String
  | .unknownConstant _ name => "unknownConstant " ++ toString name
  | .alreadyDeclared _ name => "alreadyDeclared " ++ toString name
  | .declTypeMismatch .. => "declTypeMismatch"
  | .declHasMVars _ name _ => "declHasMVars " ++ toString name
  | .declHasFVars _ name _ => "declHasFVars " ++ toString name
  | .funExpected .. => "funExpected"
  | .typeExpected .. => "typeExpected"
  | .letTypeMismatch _ _ name _ _ => "letTypeMismatch " ++ toString name
  | .exprTypeMismatch .. => "exprTypeMismatch"
  | .appTypeMismatch .. => "appTypeMismatch"
  | .invalidProj .. => "invalidProj"
  | .thmTypeIsNotProp _ name _ => "thmTypeIsNotProp " ++ toString name
  | .other message => "other " ++ String.ofList (message.toList.take 240)
  | .deterministicTimeout => "deterministicTimeout"
  | .excessiveMemory => "excessiveMemory"
  | .deepRecursion => "deepRecursion"
  | .interrupted => "interrupted"

local elab "originalQuotientCheckedExport" : term => do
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
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.originalNamedClosedImmersionPullback_surfaceQuotientEquivStalk
  let info ← Lean.getConstInfo name
  let mut app := Lean.mkConst name (info.levelParams.map (fun _ => Lean.Level.zero))
  let args : Array (String × Lean.Syntax) := #[
    ("X", ← `(term| ($c).X)),
    ("P", ← `(term| (meeting% actualRRPrimeClosure) $c $p)),
    ("Q", ← `(term| (meeting% actualRRPrimeClosure) $c $q)),
    ("Z", ← `(term| (meeting% actualRRPrimeMeeting) $c $p $q)),
    ("ip", ← `(term| (meeting% actualRRPrimeImmersion) $c $p)),
    ("iq", ← `(term| (meeting% actualRRPrimeImmersion) $c $q)),
    ("originalCIip", ← `(term| (meeting% actualRRPrimeImmersion_isClosedImmersion) $c $p)),
    ("originalCIiq", ← `(term| (meeting% actualRRPrimeImmersion_isClosedImmersion) $c $q)),
    ("originalHasPullback", ← `(term| (meeting% actualRRPrimeMeeting._proof_1) $c $p $q)),
    ("hZ", ← `(term| (by rfl))),
    ("f", ← `(term| pullback.fst ((meeting% actualRRPrimeImmersion) $c $p)
      ((meeting% actualRRPrimeImmersion) $c $q))),
    ("hf", ← `(term| (by rfl))),
    ("i", ← `(term| (meeting% actualRRPrimeMeetingImmersion) $c $p $q)),
    ("hi", ← `(term| (by rfl))),
    ("z", z),
    ("zq", ← `(term| @pullback.snd Scheme _
      ((meeting% actualRRPrimeClosure) $c $p) ((meeting% actualRRPrimeClosure) $c $q)
      ($c).X ((meeting% actualRRPrimeImmersion) $c $p)
      ((meeting% actualRRPrimeImmersion) $c $q)
      (Scheme.Pullback.instHasPullback ((meeting% actualRRPrimeImmersion) $c $p)
        ((meeting% actualRRPrimeImmersion) $c $q)) $z)),
    ("hq", ← `(term| (by rfl))),
    ("originalFirstIdeal", ← `(term| (meetingLocal% actualRRMeetingFirstStalkIdeal) $c $p $q $z)),
    ("originalSecondIdeal", ← `(term| (meetingTransport% actualRRMeetingSecondStalkIdeal) $c $p $q $z)),
    ("firstIdealReadbackRfl", ← `(term| (by rfl))),
    ("pointProof490", ← `(term| actualRRPrimeMeeting_surfaceQuotientPointEquality $c $p $q $z)),
    ("readback511", ← `(term| actualRRPrimeMeeting_secondIdeal_cachedPointReadback $c $p $q $z))]
  for (label, stx) in args do
    let appType ← Lean.Meta.whnf (← Lean.Meta.inferType app)
    let .forallE _ domain _ _ := appType | throwError "Expected next quotient argument {label}"
    let arg ← Lean.Elab.Term.withoutErrToSorry do
      let value ← Lean.Elab.Term.elabTerm stx (some domain)
      Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
      Lean.instantiateMVars value
    let arg ← Lean.instantiateMVars arg
    let domain ← Lean.instantiateMVars domain
    let argType ← Lean.instantiateMVars (← Lean.Meta.inferType arg)
    let kernelLCtx ← Lean.instantiateLCtxMVars (← Lean.getLCtx)
    for decl in kernelLCtx do
      if decl.type.hasExprMVar || decl.type.hasLevelMVar then
        throwError "Instantiated kernel local type still has metavariables at {decl.userName}"
    if arg.hasExprMVar || arg.hasLevelMVar || domain.hasExprMVar || domain.hasLevelMVar ||
        argType.hasExprMVar || argType.hasLevelMVar then
      throwError "Instantiated kernel argument/types still have metavariables at {label}"
    app := Lean.mkApp app arg
  app ← Lean.instantiateMVars app
  let kernelLCtx ← Lean.instantiateLCtxMVars (← Lean.getLCtx)
  for decl in kernelLCtx do
    if decl.type.hasExprMVar || decl.type.hasLevelMVar then
      throwError "Final instantiated kernel context still has metavariables at {decl.userName}"
  if app.hasExprMVar || app.hasLevelMVar then
    throwError "Final instantiated quotient term still has metavariables"
  err.putStrLn "FINAL COMPLETE QUOTIENT KERNEL CHECK BEGIN"
  err.flush
  match Lean.Kernel.check (← Lean.getEnv) kernelLCtx app with
  | .ok type =>
    err.putStrLn ("FINAL COMPLETE QUOTIENT KERNEL CHECK RETURNED typeHash=" ++ toString (hash type))
    err.flush
  | .error ex => throwError "Kernel.check exception at complete exact original quotient application: {quotientKernelExceptionTag ex}"
  let inferred ← Lean.instantiateMVars (← Lean.Meta.inferType app)
  let targetStx ← `(term| (($c).X.presheaf.stalk
    ((meeting% actualRRPrimeMeetingImmersion) $c $p $q $z) ⧸
      ((meetingLocal% actualRRMeetingFirstStalkIdeal) $c $p $q $z ⊔
        (meetingTransport% actualRRMeetingSecondStalkIdeal) $c $p $q $z)) ≃+*
      ((meeting% actualRRPrimeMeeting) $c $p $q).presheaf.stalk $z)
  let declared ← Lean.Elab.Term.withoutErrToSorry do
    let value ← Lean.Elab.Term.elabTerm targetStx none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    Lean.instantiateMVars value
  unless inferred == declared do
    throwError "Exact original quotient target guard failed"
  err.putStrLn "EXACT ORIGINAL QUOTIENT TERM AND ORIGINAL RAW TARGET MATCH"
  err.flush
  let kernelLCtx ← Lean.instantiateLCtxMVars (← Lean.getLCtx)
  let mut xs : Array Lean.Expr := #[]
  for decl in kernelLCtx do
    if decl.type.hasExprMVar || decl.type.hasLevelMVar then
      throwError "Closure local has unresolved metavariables at {decl.userName}"
    if decl.isImplementationDetail then
      err.putStrLn ("OMITTED UNUSED IMPLEMENTATION LOCAL " ++ toString decl.userName)
      err.flush
    else
      xs := xs.push (Lean.mkFVar decl.fvarId)
  err.putStrLn ("ORIGINAL CLOSED LAMBDA PI BEGIN parameterCount=" ++ toString xs.size)
  err.flush
  let (closedValue, closedType) ← Lean.Meta.withLCtx kernelLCtx (← Lean.Meta.getLocalInstances) do
    let value ← Lean.Meta.mkLambdaFVars xs app
    let type ← Lean.Meta.mkForallFVars xs declared
    pure (value, type)
  if closedValue.hasFVar || closedValue.hasMVar || closedType.hasFVar || closedType.hasMVar then
    throwError "Exact closed declaration has free or metavariables"
  err.putStrLn "ORIGINAL CLOSED LAMBDA PI RETURNED"
  err.flush
  err.putStrLn "ORIGINAL CLOSED VALUE KERNEL CHECK BEGIN"
  err.flush
  match Lean.Kernel.check (← Lean.getEnv) {} closedValue with
  | .ok type =>
    err.putStrLn ("ORIGINAL CLOSED VALUE KERNEL CHECK RETURNED RAW TYPE MATCH=" ++ toString (type == closedType))
    err.flush
    unless type == closedType do
      throwError "Original closed kernel type differs from original declared Pi"
  | .error ex => throwError "Original closed value kernel exception: {quotientKernelExceptionTag ex}"
  unless xs.size == 7 do
    throwError "Original quotient export must have exactly its seven original parameters"
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Original quotient export requires ordinary kernel type checking"
  let publicName := `ArithCoh.Faltings.RiemannRochConstruction.actualRRPrimeMeeting_surfaceQuotientEquivStalk
  let levels := Lean.collectLevelParams (Lean.collectLevelParams {} closedType) closedValue
  err.putStrLn "SAFE ORIGINAL QUOTIENT ADD DECL BEGIN"
  err.flush
  Lean.addDecl <| Lean.Declaration.defnDecl {
    name := publicName
    levelParams := levels.params.toList
    type := closedType
    value := closedValue
    hints := Lean.ReducibilityHints.regular (Lean.getMaxHeight (← Lean.getEnv) closedValue + 1)
    safety := Lean.DefinitionSafety.safe
  }
  Lean.modifyEnv (Lean.addNoncomputable · publicName)
  let .defnInfo info ← Lean.getConstInfo publicName
    | throwError "Original quotient export did not produce a definition"
  unless info.safety == Lean.DefinitionSafety.safe do
    throwError "Original quotient export is not safe"
  unless info.type == closedType && info.value == closedValue do
    throwError "Original quotient export changed the exact checked type or value"
  unless Lean.isNoncomputable (← Lean.getEnv) publicName do
    throwError "Original quotient export was not marked noncomputable"
  let axioms ← Lean.collectAxioms publicName
  unless axioms.all (fun name => name == ``propext || name == ``Classical.choice || name == ``Quot.sound) do
    throwError "Unexpected axiom in original quotient: {axioms}"
  err.putStrLn "SAFE ORIGINAL QUOTIENT ADD DECL RETURNED EXACT TYPE VALUE STANDARD ONLY"
  err.flush
  return Lean.mkConst ``True.intro

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN SAFE ORIGINAL QUOTIENT EXPORT"
  err.flush : IO Unit)

-- A genuine command commits the safe declaration to the command environment.
-- Its independent True elaboration result is not the quotient theorem or audit.
variable (p q : ((meeting% actualRRPrime) C))
  (z : ((meeting% actualRRPrimeMeeting) C p q))
run_cmd Lean.Elab.Command.runTermElabM fun _ => do
  let stx ← `(term| originalQuotientCheckedExport)
  let _ ← Lean.Elab.Term.withoutErrToSorry do
    let value ← Lean.Elab.Term.elabTermEnsuringType stx (some (Lean.mkConst ``True))
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    pure value

#eval (do
  let err ← IO.getStderr
  err.putStrLn "SAFE ORIGINAL QUOTIENT EXPORT COMMAND RETURNED"
  err.flush : IO Unit)

end ArithCoh.Faltings.RiemannRochConstruction

#check @ArithCoh.Faltings.RiemannRochConstruction.actualRRPrimeMeeting_surfaceQuotientEquivStalk
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRPrimeMeeting_surfaceQuotientEquivStalk
open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.actualRRPrimeMeeting_surfaceQuotientEquivStalk
  let .defnInfo info ← Lean.getConstInfo name
    | throwError "The original quotient must be a kernel definition, not an axiom"
  unless info.safety == Lean.DefinitionSafety.safe do
    throwError "Unsafe original quotient declaration"
  let axioms ← Lean.collectAxioms name
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
