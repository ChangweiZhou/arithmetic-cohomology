import FaltingsRRVerticalPowerZeroPointwise
import FaltingsRRVerticalPowerZeroCoercionReadback

/-! Telescoping is along the literal signed power
and literal suffix used by finite06. No support ordering/descent theorem and
no universal divisor recurrence is imposed. -/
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


local macro "powerZeroPoint%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalPowerZeroPointwise
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

/- Only the measured545 witness/coercion difference is transported here.
Both actual endpoints must reproduce the original goal and cached558 exactly. -/
local elab "powerZeroPointwisePaste" : tactic => do
  Lean.Elab.Tactic.withMainContext do
    let exposeOuter (value : Lean.Expr) : Lean.MetaM Lean.Expr := do
      let mut value ← Lean.instantiateMVars value
      for _ in List.range 64 do
        value := value.consumeMData
        match value with
        | .letE _ _ localValue body _ => value := body.instantiate1 localValue
        | _ =>
          if value.isHeadBetaTarget then value := value.headBeta
          else return value
      throwError "Unexpected leading wrapper depth in original zero equality"
    let goal ← exposeOuter (← Lean.Elab.Tactic.getMainTarget)
    let mut found : Option Lean.LocalDecl := none
    for decl in (← Lean.getLCtx) do
      if decl.userName.eraseMacroScopes == `hpoint then found := some decl
    let some cachedDecl := found | throwError "Missing cached558 pointwise equality"
    let cached := Lean.mkFVar cachedDecl.fvarId
    let cachedType ← exposeOuter (← Lean.Meta.inferType cached)
    unless goal.getAppFn.isConstOf ``Eq && cachedType.getAppFn.isConstOf ``Eq do
      throwError "Expected the original zero pointwise and cached558 equalities"
    let normalize (value : Lean.Expr) : Lean.MetaM Lean.Expr := do
      let value ← Lean.Meta.zetaReduce value
      --573/577 established that this named Prop proof's literal body is
      --exactly the existing unit-sheaf HasSheafCompose witness on the other side.
      let aliasName := Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
        `ArithCoh.Faltings.RiemannRochConstruction.actualRRPrimePower._proof_1
      let powerName := Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
        `ArithCoh.Faltings.RiemannRochConstruction.actualRRPrimePower
      Lean.Core.transform value (pre := fun part => do
        --585 identified only the literal zero index in this hidden instance carrier.
        if part.getAppFn.isConstOf powerName && part.getAppArgs.size == 10 && !part.hasLooseBVars then
          let count ← Lean.Meta.whnfCore part.getAppArgs[9]!
          if count == Lean.mkNatLit 0 then
            let some expanded ← Lean.Meta.unfoldDefinition? part true |
              throwError "Cannot unfold the verified literal original Power zero"
            return .visit (← Lean.Meta.whnfCore expanded)
        if part.getAppFn.isConstOf aliasName then
          let info ← Lean.getConstInfo aliasName
          let some body := info.value? true | throwError "Original unit witness alias has no body"
          let body := body.instantiateLevelParams info.levelParams part.getAppFn.constLevels!
          return .visit (Lean.mkAppN body part.getAppArgs)
        return if part.isHeadBetaTarget then .visit part.headBeta else .continue)
    let left ← normalize goal.getAppArgs[1]!
    let right ← normalize cachedType.getAppArgs[1]!
    let goalRight ← normalize goal.getAppArgs[2]!
    let cachedRight ← normalize cachedType.getAppArgs[2]!
    unless goalRight == cachedRight do
      throwError "The cached558 right endpoint does not match the original unit norm"
    let atPath (value : Lean.Expr) (path : List Nat) : Lean.Elab.Tactic.TacticM Lean.Expr := do
      let mut value := value
      for index in path do
        unless index < value.getAppArgs.size do throwError "Unexpected original zero evaluation spine"
        value := value.getAppArgs[index]!
      return value
    let ld ← atPath left [1, 4]
    let rd ← atPath right [1, 4]
    unless ld.getAppFn.isConstOf ``determinantEquiv && rd.getAppFn.isConstOf ``determinantEquiv &&
        ld.getAppArgs.size == 6 && rd.getAppArgs.size == 6 do
      throwError "Expected only the two original determinant applications"
    let la := ld.getAppArgs
    let ra := rd.getAppArgs
    for index in ([0, 2, 3, 4, 5] : List Nat) do
      unless la[index]! == ra[index]! do
        throwError "Original determinant data changed at argument {index}"
    unless left.getAppFn == right.getAppFn && left.getAppArgs.size == 2 &&
        right.getAppArgs.size == 2 && left.getAppArgs[0]! == right.getAppArgs[0]! do
      throwError "Expected the same original norm and infinite place"
    let point ← atPath left [1, 5]
    unless point == (← atPath right [1, 5]) do throwError "Original section changed"
    let hLeft ← atPath left [1, 0, 10, 2, 0, 3, 5]
    let hRight ← atPath right [1, 0, 10, 2, 0, 3, 5]
    let normAtPlace := Lean.mkApp left.getAppFn left.getAppArgs[0]!
    let readback := Lean.mkAppN (Lean.mkConst ``verticalPowerZeroCoercion_hasExt_readback)
      #[la[0]!, la[1]!, ra[1]!, hLeft, hRight, la[2]!, la[3]!, la[4]!, la[5]!, normAtPlace, point]
    let result ← Lean.Meta.whnf (← Lean.Meta.inferType readback)
    unless result.getAppFn.isConstOf ``Eq && result.getAppArgs.size == 3 do
      throwError "Expected the checked single-map witness readback equality"
    let obtainedLeft ← normalize result.getAppArgs[1]!
    let obtainedRight ← normalize result.getAppArgs[2]!
    let err ← IO.getStderr
    err.putStrLn ("ZERO CHI EXACT ENDPOINT GUARDS left=" ++ toString (obtainedLeft == left) ++
      " right=" ++ toString (obtainedRight == right))
    err.flush
    unless obtainedLeft == left && obtainedRight == right do
      throwError "Single-map readback does not reproduce the exact original zero endpoints"
    let proof ← Lean.Meta.mkAppM ``Eq.trans #[readback, cached]
    Lean.Elab.Tactic.closeMainGoal `powerZeroPointwisePaste proof

#eval IO.eprintln "BEGIN ORIGINAL ZERO POWER HAAR ATTACHMENT"

include hν hνpos in
theorem actualRRVerticalPowerHaarChi_zero (positive : Bool) :
    (χM positive 0) = χN := by
  run_tac
    let powerName := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
      `ArithCoh.Faltings.RiemannRochConstruction.actualRRPrimePower)
    Lean.Elab.Tactic.evalTactic (← `(tactic| dsimp only [$powerName:ident]))
  have hunit := originalPointNormHaarChi_arithmeticIso C
    (sheafTensor (SheafOfModules.unit C.X.ringCatSheaf) N) N
    (hM positive 0) hN (sheafTensorLeftUnitIso N) ν hν hνpos
  refine (congrArg ((powerChiDensity% originalPointNormHaarChi) C
    (sheafTensor (SheafOfModules.unit C.X.ringCatSheaf) N) (hM positive 0)) ?_).trans hunit
  funext w x
  dsimp only [actualRRVerticalPowerTailNorm]
  run_tac
    let powerName := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
      `ArithCoh.Faltings.RiemannRochConstruction.actualRRPrimePower)
    Lean.Elab.Tactic.evalTactic (← `(tactic| dsimp only [$powerName:ident]))
  have hpoint := (powerZeroPoint% verticalPowerZero_norm_pointwise)
    C hregular hdim p hp N hN ν positive w x
  powerZeroPointwisePaste

#eval IO.eprintln "ORIGINAL ZERO POWER HAAR ATTACHMENT DECLARATION RETURNED"
end «Power»
end ArithCoh.Faltings.RiemannRochConstruction

open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalPowerHaarChi_zero
  let id := Lean.mkIdent name
  Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
  let axioms ← Lean.collectAxioms name
  logInfo m!"{name}: {axioms}"
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
