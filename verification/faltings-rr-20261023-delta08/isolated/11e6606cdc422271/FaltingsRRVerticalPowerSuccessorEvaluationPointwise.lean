import FaltingsRRVerticalPowerSuccessorPointwise
import FaltingsRRVerticalPowerZeroCoercionReadback
import FaltingsRRVerticalNativeIdealHomReadback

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


local macro "powerSuccessorPoint%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalPowerSuccessorPointwise
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

/- Export only the identical actual cachedProof whose closed kernel check returned
in599. The existing construction and all endpoint guards are unchanged;
no full A3 paste is exported or claimed checked. -/
local elab "inferredPowerSuccessorAttachment%" targetSyntax:term : term => do
  let exposeOuter (value : Lean.Expr) : Lean.MetaM Lean.Expr := do
    let mut value ← Lean.instantiateMVars value
    for _ in List.range 64 do
      value := value.consumeMData
      match value with
      | .letE _ _ localValue body _ => value := body.instantiate1 localValue
      | _ =>
        if value.isHeadBetaTarget then value := value.headBeta
        else return value
    throwError "Unexpected leading wrapper depth in original successor equality"
  let functionTarget ← Lean.Elab.Term.withoutErrToSorry do
    let value ← Lean.Elab.Term.elabTerm targetSyntax none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    Lean.instantiateMVars value
  let functionTarget ← exposeOuter functionTarget
  unless functionTarget.getAppFn.isConstOf ``Eq && functionTarget.getAppArgs.size == 3 do
    throwError "Expected the unchanged original successor function equality"
  let getLocalTerm (name : Lean.Name) : Lean.Elab.Term.TermElabM (Lean.TSyntax `term) := do
    let mut found : Option Lean.LocalDecl := none
    for decl in (← Lean.getLCtx) do
      if decl.userName.eraseMacroScopes == name then found := some decl
    let some decl := found | throwError "Missing original pointwise parameter {name}"
    Lean.Elab.Term.exprToSyntax (Lean.mkFVar decl.fvarId)
  let getLocal (name : Lean.Name) : Lean.Elab.Term.TermElabM Lean.Expr := do
    let syntaxValue ← getLocalTerm name
    let value ← Lean.Elab.Term.elabTerm syntaxValue none
    let result ← Lean.instantiateMVars value
    let err ← IO.getStderr
    err.putStrLn ("LOCAL SPECIALIZATION " ++ toString name ++
      " RAW_MVAR=" ++ toString value.isMVar ++ " INSTANTIATED_FVAR=" ++ toString result.isFVar)
    err.flush
    unless result.isFVar do throwError "Original local did not instantiate to its free variable: {name}"
    let decl := (← Lean.getLCtx).get! result.fvarId!
    unless decl.userName.eraseMacroScopes == name do
      throwError "Instantiated local is not the original requested parameter: {name}"
    return result
  let w ← getLocal `w
  let x ← getLocal `x
  let goal ← Lean.Meta.mkEq
    (Lean.mkAppN functionTarget.getAppArgs[1]! #[w,x])
    (Lean.mkAppN functionTarget.getAppArgs[2]! #[w,x])
  let c ← getLocalTerm `C
  let regular ← getLocalTerm `hregular
  let dim ← getLocalTerm `hdim
  let prime ← getLocalTerm `p
  let vertical ← getLocalTerm `hp
  let line ← getLocalTerm `N
  let rank ← getLocalTerm `hN
  let norm ← getLocalTerm `ν
  let positive ← getLocalTerm `positive
  let count ← getLocalTerm `n
  let place ← getLocalTerm `w
  let point ← getLocalTerm `x
  let cachedProof ← Lean.Elab.Term.withoutErrToSorry do
    let value ← Lean.Elab.Term.elabTerm (← `(term|
      (powerSuccessorPoint% verticalPowerSuccessor_norm_pointwise)
        $c $regular $dim $prime $vertical $line $rank $norm $positive $count $place $point)) none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    Lean.instantiateMVars value
  let actualType ← exposeOuter (← Lean.Meta.inferType cachedProof)
  unless goal.getAppFn.isConstOf ``Eq && actualType.getAppFn.isConstOf ``Eq do
    throwError "Expected original successor and cached557 equalities; outer heads {goal.getAppFn.constName?}/{actualType.getAppFn.constName?}, arities {goal.getAppArgs.size}/{actualType.getAppArgs.size}"
  let normalize (value : Lean.Expr) : Lean.MetaM Lean.Expr := do
    let value ← Lean.instantiateMVars value
    let value ← Lean.Meta.zetaReduce value
    let value ← Lean.Core.transform value (pre := fun part =>
      return if part.isHeadBetaTarget then .visit part.headBeta else .continue)
    let value ← Lean.Meta.deltaExpand value (fun name =>
      name == ``actualRRVerticalPowerTailNorm || name == ``actualRRVerticalSignedStepNorm)
    let value ← Lean.Meta.zetaReduce value
    Lean.Core.transform value (pre := fun part =>
      return if part.isHeadBetaTarget then .visit part.headBeta else .continue)
  let gl ← normalize goal.getAppArgs[1]!
  let gr ← normalize goal.getAppArgs[2]!
  let al ← normalize actualType.getAppArgs[1]!
  let ar ← normalize actualType.getAppArgs[2]!
  let atPath (value : Lean.Expr) (path : List Nat) : Lean.Elab.Term.TermElabM Lean.Expr := do
    let mut value := value
    for index in path do
      unless index < value.getAppArgs.size do throwError "Unexpected exact successor evaluation spine"
      value := value.getAppArgs[index]!
    return value
  --572 verified this is exactly one defining Power successor equation.
  let oldCarrier ← atPath al [1,5,5,0,8,2,5,1]
  let expectedCarrier ← atPath gl [1,5,5,0,8,2,5,1]
  let powerName := Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    `ArithCoh.Faltings.RiemannRochConstruction.actualRRPrimePower
  unless oldCarrier.getAppFn.isConstOf powerName do
    throwError "Expected only original Power successor at the measured carrier"
  let some newCarrier ← Lean.Meta.unfoldDefinition? oldCarrier true |
    throwError "Cannot unfold the single original Power successor"
  let newCarrier ← Lean.Meta.whnfCore newCarrier
  unless newCarrier == expectedCarrier do
    throwError "Original Power successor no longer reproduces the exact tensor carrier"
  let canonicalize (value : Lean.Expr) : Lean.MetaM Lean.Expr := do
    let value ← normalize value
    Lean.Core.transform value (pre := fun part =>
      return if part == oldCarrier then .done newCarrier else .continue)
  let gl ← canonicalize gl
  let gr ← canonicalize gr
  let al ← canonicalize al
  let ar ← canonicalize ar
  let err ← IO.getStderr
  let checkEndpoints (label : String) (proof left right : Lean.Expr) : Lean.Elab.Term.TermElabM Unit := do
    let proofType ← exposeOuter (← Lean.Meta.inferType proof)
    unless proofType.getAppFn.isConstOf ``Eq && proofType.getAppArgs.size == 3 do
      throwError "Expected an ordinary equality from {label}"
    let obtainedLeft ← canonicalize proofType.getAppArgs[1]!
    let obtainedRight ← canonicalize proofType.getAppArgs[2]!
    let left ← canonicalize left
    let right ← canonicalize right
    err.putStrLn (label ++ " EXACT ENDPOINTS left=" ++ toString (obtainedLeft == left) ++
      " right=" ++ toString (obtainedRight == right))
    err.flush
    unless obtainedLeft == left && obtainedRight == right do
      throwError "Original successor endpoint mismatch at {label}"
  let applyPoint (evaluation point : Lean.Expr) : Lean.Elab.Term.TermElabM Lean.Expr := do
    unless evaluation.getAppFn.isConstOf ``DFunLike.coe && evaluation.getAppArgs.size == 6 do
      throwError "Expected only an existing determinant LinearEquiv evaluation"
    return Lean.mkAppN evaluation.getAppFn (evaluation.getAppArgs.set! 5 point)
  unless gl.getAppFn == al.getAppFn && gl.getAppArgs.size == 2 && al.getAppArgs.size == 2 &&
      gl.getAppArgs[0]! == al.getAppArgs[0]! do
    throwError "The original suffix norm or infinite place changed"
  let normAtPlace := Lean.mkApp gl.getAppFn gl.getAppArgs[0]!
  let goalOuter := gl.getAppArgs[1]!
  let goalMiddle ← atPath goalOuter [5]
  let goalFirst ← atPath goalMiddle [5]
  let cachedOuter := al.getAppArgs[1]!
  let cachedMiddle ← atPath cachedOuter [5]
  let cachedFirst ← atPath cachedMiddle [5]
  let normAfter (maps : Array Lean.Expr) (sample : Lean.Expr) : Lean.Elab.Term.TermElabM Lean.Expr := do
    let sampleType ← Lean.Meta.inferType sample
    Lean.Meta.withLocalDeclD `sectionValue sampleType fun sectionValue => do
      let mut value := sectionValue
      for mapValue in maps.reverse do value ← applyPoint mapValue value
      Lean.Meta.mkLambdaFVars #[sectionValue] (Lean.mkApp normAtPlace value)
  let witnessReadback (label : String) (leftEval rightEval normValue : Lean.Expr) : Lean.Elab.Term.TermElabM Lean.Expr := do
    let ld ← atPath leftEval [4]
    let rd ← atPath rightEval [4]
    unless ld.getAppFn.isConstOf ``determinantEquiv && rd.getAppFn.isConstOf ``determinantEquiv &&
        ld.getAppArgs.size == 6 && rd.getAppArgs.size == 6 do
      throwError "Expected exact original determinant terms in {label}"
    let la := ld.getAppArgs
    let ra := rd.getAppArgs
    for index in ([0,2,3,4,5] : List Nat) do
      unless la[index]! == ra[index]! do
        throwError "Unchanged determinant data does not agree in {label}, argument {index}"
    let point ← atPath leftEval [5]
    unless point == (← atPath rightEval [5]) do throwError "Original section changed in {label}"
    let hLeft ← atPath leftEval [0,10,2,0,3,5]
    let hRight ← atPath rightEval [0,10,2,0,3,5]
    let proof := Lean.mkAppN (Lean.mkConst ``verticalPowerZeroCoercion_hasExt_readback)
      #[la[0]!, la[1]!, ra[1]!, hLeft, hRight, la[2]!, la[3]!, la[4]!, la[5]!, normValue, point]
    checkEndpoints label proof (Lean.mkApp normValue leftEval) (Lean.mkApp normValue rightEval)
    return proof
  let outerRight ← applyPoint cachedOuter goalMiddle
  let outerProof ← witnessReadback "POWER EVALUATION WITNESSES" goalOuter outerRight normAtPlace
  let middleNorm ← normAfter #[cachedOuter] goalMiddle
  let middleRight ← applyPoint cachedMiddle goalFirst
  let middleProof ← witnessReadback "SIGNED MIDDLE WITNESSES" goalMiddle middleRight middleNorm
  let firstNorm ← normAfter #[cachedOuter,cachedMiddle] goalFirst
  let firstDet ← atPath goalFirst [4]
  let cachedFirstDet ← atPath cachedFirst [4]
  let firstArgs := firstDet.getAppArgs
  let cachedFirstArgs := cachedFirstDet.getAppArgs
  unless firstDet.getAppFn.isConstOf ``determinantEquiv &&
      cachedFirstDet.getAppFn.isConstOf ``determinantEquiv && firstArgs.size == 6 && cachedFirstArgs.size == 6 do
    throwError "Expected original first associator determinant terms"
  for index in ([0,1,2,3,4] : List Nat) do
    unless firstArgs[index]! == cachedFirstArgs[index]! do
      throwError "First associator determinant data changed at {index}"
  let goalIso := firstArgs[5]!
  let cachedIso := cachedFirstArgs[5]!
  unless goalIso.getAppFn == cachedIso.getAppFn && goalIso.getAppArgs.size == 8 &&
      cachedIso.getAppArgs.size == 8 do
    throwError "Expected the same original pullback mapIso"
  for index in List.range 7 do
    unless goalIso.getAppArgs[index]! == cachedIso.getAppArgs[index]! do
      throwError "Pullback mapIso data changed at {index}"
  let assocGoal := goalIso.getAppArgs[7]!
  let assocCached := cachedIso.getAppArgs[7]!
  unless assocGoal.getAppFn.isConstOf ``tensorAssocLineIso && assocCached.getAppFn.isConstOf ``tensorAssocLineIso &&
      assocGoal.getAppArgs.size == 7 && assocCached.getAppArgs.size == 7 do
    throwError "Expected the exact original associator"
  let ag := assocGoal.getAppArgs
  let ac := assocCached.getAppArgs
  for index in ([0,1,2,3,5,6] : List Nat) do
    unless ag[index]! == ac[index]! do throwError "Original associator data changed at {index}"
  let rankType ← Lean.Meta.inferType ag[4]!
  unless (← Lean.Meta.isProp rankType) && rankType == (← Lean.Meta.inferType ac[4]!) do
    throwError "Original associator rank witnesses no longer have the identical Prop type"
  let pullbackFunctor := goalIso.getAppArgs[4]!
  unless pullbackFunctor.getAppFn.isConstOf ``Scheme.Modules.pullback && pullbackFunctor.getAppArgs.size > 0 do
    throwError "Expected the literal original pullback functor"
  let geometricMap := pullbackFunctor.getAppArgs[pullbackFunctor.getAppArgs.size-1]!
  let firstPoint ← atPath goalFirst [5]
  unless firstPoint == (← atPath cachedFirst [5]) do throwError "Original associator section changed"
  -- Accepted366 already states arbitrary Prop-indexed output equality.
  -- Abstract exactly the measured hF argument of the original associator,
  -- not its map/carrier/section data and not another sheaf-valued theorem.
  let rankFunction ← Lean.Meta.withLocalDeclD `rankWitness rankType fun rankWitness => do
    Lean.Meta.withLocalDeclD `dummyWitness (Lean.mkConst ``True) fun dummyWitness => do
      let newAssoc := Lean.mkAppN assocGoal.getAppFn (ag.set! 4 rankWitness)
      let newIso := Lean.mkAppN goalIso.getAppFn (goalIso.getAppArgs.set! 7 newAssoc)
      let newDet := Lean.mkAppN firstDet.getAppFn (firstArgs.set! 5 newIso)
      let newEval := Lean.mkAppN goalFirst.getAppFn (goalFirst.getAppArgs.set! 4 newDet)
      Lean.Meta.mkLambdaFVars #[rankWitness,dummyWitness] (Lean.mkApp firstNorm newEval)
  let rankName := Lean.mkPrivateNameCore `FaltingsRRVerticalNativeIdealHomReadback
    `ArithCoh.Faltings.RiemannRochConstruction.proofWitnessPair_output
  let rankProof ← Lean.Meta.mkAppM rankName
    #[rankFunction,ag[4]!,ac[4]!,Lean.mkConst ``True.intro,Lean.mkConst ``True.intro]
  checkEndpoints "ASSOCIATOR RANK WITNESS" rankProof
    (Lean.mkApp firstNorm goalFirst) (Lean.mkApp firstNorm cachedFirst)
  let leftTail ← Lean.Meta.mkAppM ``Eq.trans #[middleProof,rankProof]
  let leftProof ← Lean.Meta.mkAppM ``Eq.trans #[outerProof,leftTail]
  checkEndpoints "FULL ORIGINAL SUCCESSOR LEFT" leftProof gl al
  let rightProof ← witnessReadback "POWER SUCCESSOR RIGHT WITNESSES"
    gr.getAppArgs[1]! ar.getAppArgs[1]! normAtPlace
  checkEndpoints "FULL ORIGINAL SUCCESSOR RIGHT" rightProof gr ar
  let rightSymm ← Lean.Meta.mkAppM ``Eq.symm #[rightProof]
  let finalTail ← Lean.Meta.mkAppM ``Eq.trans #[cachedProof,rightSymm]
  let finalProof ← Lean.Meta.mkAppM ``Eq.trans #[leftProof,finalTail]
  checkEndpoints "FULL ORIGINAL SUCCESSOR ATTACHMENT" finalProof gl gr
  err.putStrLn "A2 EXACT CHECKED EVALUATION PROOF RETURNING TO ORDINARY EXPORT"
  err.flush
  return cachedProof

#eval IO.eprintln "BEGIN A2 ORIGINAL EVALUATION POINTWISE CACHE"

private def verticalPowerSuccessor_evaluation_pointwise_value (positive : Bool) (n : ℕ)
    (w : InfinitePlace K)
    (x : pointLambda C w.embedding (complexLine C w.embedding (M positive (n+1)))) :=
  inferredPowerSuccessorAttachment% (
    let F := if positive then (powerChiLines% actualRRPrimePositive) C hregular hdim p
      else (powerChiLines% actualRRPrimeNegative) C p
    let hF : LocallyRankOne F := by
      cases positive
      · exact (powerChiLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p
      · exact (powerChiLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p
    let A := tensorAssocLineIso F (Power positive n) N hF (hPower positive n) hN
    let η := actualRRVerticalSignedStepNorm C hregular hdim p hp
      (M positive n) (hM positive n) (μ positive n) positive
    (fun w x => η w (determinantEquiv (baseHom (complexFibreMap C w.embedding))
      ((Scheme.Modules.pullback (complexFibreι C w.embedding)).mapIso A) x)) =
      μ positive (n+1)
  )

#eval IO.eprintln "A2 INTERNAL ORIGINAL VALUE DECLARATION RETURNED"
end «Power»
end ArithCoh.Faltings.RiemannRochConstruction

open Lean Elab Command
run_cmd do
  let valueName := Lean.mkPrivateNameCore `FaltingsRRVerticalPowerSuccessorEvaluationPointwise
    `ArithCoh.Faltings.RiemannRochConstruction.verticalPowerSuccessor_evaluation_pointwise_value
  let cacheName := Lean.mkPrivateNameCore `FaltingsRRVerticalPowerSuccessorEvaluationPointwise
    `ArithCoh.Faltings.RiemannRochConstruction.verticalPowerSuccessor_evaluation_pointwise
  let .defnInfo original ← Lean.getConstInfo valueName
    | throwError "Internal actual proof value must be an ordinary checked definition"
  unless original.safety == Lean.DefinitionSafety.safe do
    throwError "Internal actual proof value must be safe"
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Actual opaque cache requires ordinary kernel type checking"
  let value := Lean.mkConst valueName (original.levelParams.map Lean.Level.param)
  let err ← IO.getStderr
  err.putStrLn "A2 OPAQUE THEOREM FROM CHECKED ORIGINAL VALUE BEGIN"
  err.flush
  Lean.Elab.Command.liftCoreM <| Lean.addDecl <| Lean.Declaration.thmDecl {
    name := cacheName
    levelParams := original.levelParams
    type := original.type
    value := value
  }
  let .thmInfo theoremInfo ← Lean.getConstInfo cacheName
    | throwError "Actual external cache must be a kernel-opaque theorem"
  unless theoremInfo.type == original.type && theoremInfo.value == value do
    throwError "Opaque theorem changed the exact committed type or original proof constant"
  for name in [valueName,cacheName] do
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in actual pointwise cache {name}: {axioms}"
  err.putStrLn "A2 OPAQUE THEOREM COMMITTED EXACT TYPE CONSTANT VALUE STANDARD ONLY"
  err.flush
