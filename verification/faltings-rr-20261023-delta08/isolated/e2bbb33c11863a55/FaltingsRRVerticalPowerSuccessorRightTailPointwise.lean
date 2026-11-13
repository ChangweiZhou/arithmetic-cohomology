import FaltingsRRVerticalPowerSuccessorEvaluationPointwise
import FaltingsRRVerticalPowerSuccessorRightPointwise

/-! Exact finite A3c join of cached opaque actual equality constants. -/
noncomputable section
set_option autoImplicit false
set_option stderrAsMessages false
set_option Elab.async false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.DRR.HorizontalIteration
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open scoped Classical TensorProduct
local macro "powerChiLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "powerChiNorm%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "powerChiFactors%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalSignedFactors
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "powerChiNativeDivisor%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualNativeDivisorDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "powerChiDensity%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
section Power
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p : (powerChiLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)
  (N : C.X.Modules) (hN : LocallyRankOne N)
  (ν : ∀ w : InfinitePlace K, pointLambda C w.embedding (complexLine C w.embedding N) → ℝ)
  (hν : ∀ w (c : ℂ) x, ν w (c • x) = ‖c‖ * ν w x)
  (hνpos : ∀ w x, x ≠ 0 → 0 < ν w x)
local notation "Power" b:arg n:arg => (powerChiLines% actualRRPrimePower) C hregular hdim p b n
local notation "hPower" b:arg n:arg => (powerChiLines% actualRRPrimePower_locallyRankOne) C hregular hdim p b n
local notation "M" b:arg n:arg => sheafTensor (Power b n) N
local notation "hM" b:arg n:arg => sheafTensor_locallyRankOne (Power b n) N (hPower b n) hN
local notation "v" => (powerChiLines% actualRRVerticalPlace) C p hp
local notation "hx" => (powerChiLines% actualRRVerticalPlace_image) C p hp
local notation "χO" => originalVerticalComponent_anyLine_eulerDimension C p v hx
  (SheafOfModules.unit (Scheme.ringCatSheaf (originalVerticalComponentScheme C p v hx)))
  (originalUnit_locallyRankOne _)
local notation "logNv" => Real.log (Ideal.absNorm (IsDedekindDomain.HeightOneSpectrum.asIdeal (v)) : ℝ)
local notation "α" => actualRRNativePrimeRestrictionDegree C p hp hregular hdim p
local notation "dN" => actualRRNativeRestrictionDegree C p hp N hN
local notation "μ" b:arg n:arg => actualRRVerticalPowerTailNorm C hregular hdim p hp N hN ν b n
local notation "χN" => (powerChiDensity% originalPointNormHaarChi) C N hN ν
local notation "χM" b:arg n:arg => (powerChiDensity% originalPointNormHaarChi) C
  (M b n) (hM b n) (μ b n)


local macro "joinLeft%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalPowerSuccessorEvaluationPointwise
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "joinRight%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalPowerSuccessorRightPointwise
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

local elab "joinActualSuccessor%" leftSyntax:term "," rightSyntax:term : term =>
  Lean.Elab.Term.withoutErrToSorry do
    let leftName := Lean.mkPrivateNameCore `FaltingsRRVerticalPowerSuccessorEvaluationPointwise
      `ArithCoh.Faltings.RiemannRochConstruction.verticalPowerSuccessor_evaluation_pointwise
    let rightName := Lean.mkPrivateNameCore `FaltingsRRVerticalPowerSuccessorRightPointwise
      `ArithCoh.Faltings.RiemannRochConstruction.verticalPowerSuccessor_right_pointwise
    for name in [leftName,rightName] do
      match ← Lean.getConstInfo name with
      | .thmInfo _ => pure ()
      | _ => throwError "Actual join may use only a checked opaque theorem constant: {name}"
    let err ← IO.getStderr
    err.putStrLn "A3c LEFT OPAQUE APPLICATION BEGIN"
    err.flush
    let left ← Lean.Elab.Term.elabTerm leftSyntax none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let left ← Lean.instantiateMVars left
    err.putStrLn "A3c LEFT OPAQUE APPLICATION RETURNED; RIGHT BEGIN"
    err.flush
    let right ← Lean.Elab.Term.elabTerm rightSyntax none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    let right ← Lean.instantiateMVars right
    unless left.getAppFn.isConstOf leftName && right.getAppFn.isConstOf rightName do
      throwError "Actual join must retain the two opaque proof constants, not their bodies"
    let right ← Lean.Meta.mkAppM ``Eq.symm #[right]
    err.putStrLn "A3c BOTH OPAQUE APPLICATIONS RETURNED; EXACT TRANS BEGIN"
    err.flush
    let result ← Lean.Meta.mkAppM ``Eq.trans #[left,right]
    let result ← Lean.instantiateMVars result
    err.putStrLn "A3c EXACT BINARY TRANS RETURNED"
    err.flush
    return result

#eval IO.eprintln "BEGIN A3c ACTUAL OPAQUE BINARY JOIN"
private def verticalPowerSuccessor_rightTail_pointwise_value (positive : Bool) (n : ℕ)
    (w : InfinitePlace K)
    (x : pointLambda C w.embedding (complexLine C w.embedding (M positive (n+1)))) :=
  joinActualSuccessor%
    ((joinLeft% verticalPowerSuccessor_evaluation_pointwise) C hregular hdim p hp N hN ν positive n w x),
    ((joinRight% verticalPowerSuccessor_right_pointwise) C hregular hdim p hp N hN ν positive n w x)

#eval IO.eprintln "A3c ACTUAL INTERNAL JOIN DECLARATION RETURNED"
end «Power»
end ArithCoh.Faltings.RiemannRochConstruction

open Lean Elab Command
run_cmd do
  let valueName := Lean.mkPrivateNameCore `FaltingsRRVerticalPowerSuccessorRightTailPointwise
    `ArithCoh.Faltings.RiemannRochConstruction.verticalPowerSuccessor_rightTail_pointwise_value
  let cacheName := Lean.mkPrivateNameCore `FaltingsRRVerticalPowerSuccessorRightTailPointwise
    `ArithCoh.Faltings.RiemannRochConstruction.verticalPowerSuccessor_rightTail_pointwise
  let .defnInfo original ← Lean.getConstInfo valueName
    | throwError "Actual join must have an ordinary checked internal proof value"
  unless original.safety == Lean.DefinitionSafety.safe do
    throwError "Actual internal join must be safe"
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Actual opaque join requires ordinary kernel type checking"
  let value := Lean.mkConst valueName (original.levelParams.map Lean.Level.param)
  Lean.Elab.Command.liftCoreM <| Lean.addDecl <| Lean.Declaration.thmDecl {
    name := cacheName
    levelParams := original.levelParams
    type := original.type
    value := value
  }
  let .thmInfo theoremInfo ← Lean.getConstInfo cacheName
    | throwError "Actual exported join must be a kernel-opaque theorem"
  unless theoremInfo.type == original.type && theoremInfo.value == value do
    throwError "Actual opaque join changed the copied type or exact proof constant"
  for name in [valueName,cacheName] do
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in actual join {name}: {axioms}"
#eval IO.eprintln "A3c OPAQUE ACTUAL JOIN COMMITTED AND AUDITED"
