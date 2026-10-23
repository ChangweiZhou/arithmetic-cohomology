import FaltingsRRVerticalNativeIdealSquareReadback

/-! The actual native vertical insertion, followed by the existing fixed
positive tensor/unit comparison on the complex fibre. This is only the
original sheaf-arrow application, not a norm or full RR increment claim. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite
open TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Faltings.Calculus
open ArithCoh.Geom ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.Archimedean ArithCoh.Archimedean.OriginalTensorPullbackNormalization
open scoped TensorProduct
local macro "actualLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "nativePairing%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalNativeInversePairing
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalFactors%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalSignedFactors
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalUnit%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalComplexUnit
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "unitCore%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalNativeUnitArrowCore
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

local macro "matePrecomp%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalNativeMatePrecompSection
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

local macro "negativeData%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalNativeNegativeUnitDataApplication
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

local macro "negativePrevious%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalNativeNegativeUnitMateApplication
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

local macro "idealSquareReadback%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalNativeIdealSquareReadback
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)
  (N : C.X.Modules) (hN : LocallyRankOne N)

/- Same original application, one cached declaration boundary at a time. -/
local elab "originalNegativeSectionApplication" : term => do
  let err ← IO.getStderr
  let getLocalTerm (name : Lean.Name) : Lean.Elab.Term.TermElabM (Lean.TSyntax `term) := do
    let mut found : Option Lean.LocalDecl := none
    for decl in (← Lean.getLCtx) do
      if decl.userName.eraseMacroScopes == name then found := some decl
    let some decl := found | throwError "Missing exact original local {name}"
    Lean.Elab.Term.exprToSyntax (Lean.mkFVar decl.fvarId)
  let c ← getLocalTerm `C
  let pTerm ← getLocalTerm `p
  let hpTerm ← getLocalTerm `hp
  let sig ← getLocalTerm `σ
  let args : Array (String × Lean.Syntax) := #[
    ("square", ← `(term| (idealSquareReadback% verticalNativeFixedIdealIso_inclusion_readback) $c $pTerm $hpTerm))]
  let mut app ← Lean.Elab.Term.withoutErrToSorry do
    let value ← Lean.Elab.Term.elabTerm
      (← `(term| (negativePrevious% verticalNativeNegativeUnit_mateApplication) $c $pTerm $hpTerm $sig)) none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    Lean.instantiateMVars value
  let initialType ← Lean.Meta.inferType app
  err.putStrLn ("UNIT NEG: cached predecessor for square bound typeHash=" ++ toString (hash initialType))
  err.flush
  for (label, stx) in args do
    err.putStrLn ("UNIT NEG: argument begin " ++ label)
    err.flush
    let arg ← Lean.Elab.Term.withoutErrToSorry do
      let arg ← Lean.Elab.Term.elabTerm stx none
      Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
      Lean.instantiateMVars arg
    let argType ← Lean.Meta.inferType arg
    err.putStrLn ("UNIT NEG: argument elaborated " ++ label ++ " termHash=" ++ toString (hash arg) ++
      " typeHash=" ++ toString (hash argType) ++ " typeHead=" ++
      toString argType.getAppFn.constName?)
    err.flush
    app ← Lean.Meta.mkAppM' app #[arg]
    let appType ← Lean.Meta.inferType app
    err.putStrLn ("UNIT NEG: argument applied " ++ label ++ " appHash=" ++ toString (hash app) ++
      " typeHash=" ++ toString (hash appType) ++ " typeHead=" ++
      toString appType.getAppFn.constName?)
    err.flush
  err.putStrLn "UNIT NEG: returning exact square application with inferred result type"
  err.flush
  return app

#eval IO.eprintln "BEGIN verticalNativeNegativeUnit_squareApplication"

include C p hp in
/-- Apply only the original square argument(s) to the checked predecessor. -/
private def verticalNativeNegativeUnit_squareApplication (σ : K →+* ℂ) :=
  originalNegativeSectionApplication

run_cmd do
  (← IO.getStderr).putStrLn "UNIT NEG: verticalNativeNegativeUnit_squareApplication declaration boundary reached"
  (← IO.getStderr).flush

end ArithCoh.Faltings.RiemannRochConstruction

#check @ArithCoh.Faltings.RiemannRochConstruction.verticalNativeNegativeUnit_squareApplication
open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.verticalNativeNegativeUnit_squareApplication
  let axioms ← Lean.collectAxioms name
  logInfo m!"{name}: {axioms}"
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
#eval IO.eprintln "AUDIT COMPLETE FaltingsRRVerticalNativeNegativeUnitSquareApplication"
