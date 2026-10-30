import Lean.Util.FoldConsts
import RequestProject.Deligne.ArithmeticNegativeInsertionModelCoherence

#print axioms ArithCoh.Deligne.arithmeticLineModel
#check ArithCoh.Deligne.arithmeticLineModel
#print axioms ArithCoh.Deligne.arithmeticLambdaLineOfModel
#check ArithCoh.Deligne.arithmeticLambdaLineOfModel
#print axioms ArithCoh.Deligne.arithmeticLambdaModelComparison
#check ArithCoh.Deligne.arithmeticLambdaModelComparison
#print axioms ArithCoh.Deligne.arithmeticInsertionOnModels
#check ArithCoh.Deligne.arithmeticInsertionOnModels
#print axioms ArithCoh.Deligne.arithmeticInsertionOnModels_squareStatement
#check ArithCoh.Deligne.arithmeticInsertionOnModels_squareStatement
#print axioms ArithCoh.Deligne.arithmeticInsertionOnModels_square
#check ArithCoh.Deligne.arithmeticInsertionOnModels_square
#print axioms ArithCoh.Deligne.arithmeticLambdaAlongModels
#check ArithCoh.Deligne.arithmeticLambdaAlongModels
#print axioms ArithCoh.Deligne.arithmeticLambdaAlongModels_squareStatement
#check ArithCoh.Deligne.arithmeticLambdaAlongModels_squareStatement
#print axioms ArithCoh.Deligne.arithmeticLambdaAlongModels_square
#check ArithCoh.Deligne.arithmeticLambdaAlongModels_square
#print axioms ArithCoh.Deligne.arithmeticBalancedTwistAlongModels
#check ArithCoh.Deligne.arithmeticBalancedTwistAlongModels
#print axioms ArithCoh.Deligne.arithmeticBalancedTwistAlongModels_squareStatement
#check ArithCoh.Deligne.arithmeticBalancedTwistAlongModels_squareStatement
#print axioms ArithCoh.Deligne.arithmeticBalancedTwistAlongModels_square
#check ArithCoh.Deligne.arithmeticBalancedTwistAlongModels_square
#print axioms ArithCoh.Deligne.arithmeticBalancedInsertionOnModels
#check ArithCoh.Deligne.arithmeticBalancedInsertionOnModels
#print axioms ArithCoh.Deligne.arithmeticBalancedInsertionOnModels_squareStatement
#check ArithCoh.Deligne.arithmeticBalancedInsertionOnModels_squareStatement
#print axioms ArithCoh.Deligne.arithmeticBalancedInsertionOnModels_square
#check ArithCoh.Deligne.arithmeticBalancedInsertionOnModels_square
#print axioms ArithCoh.Deligne.arithmeticInsertionOnModels_conjugateStatement
#check ArithCoh.Deligne.arithmeticInsertionOnModels_conjugateStatement
#print axioms ArithCoh.Deligne.arithmeticInsertionOnModels_conjugate
#check ArithCoh.Deligne.arithmeticInsertionOnModels_conjugate
#print axioms ArithCoh.Deligne.arithmeticNegativeCrossEffectOnModels
#check ArithCoh.Deligne.arithmeticNegativeCrossEffectOnModels
#print axioms ArithCoh.Deligne.arithmeticNegativeCrossEffectModelComparison
#check ArithCoh.Deligne.arithmeticNegativeCrossEffectModelComparison
#print axioms ArithCoh.Deligne.arithmeticNegativeCrossEffectOnModelsSquare
#check ArithCoh.Deligne.arithmeticNegativeCrossEffectOnModelsSquare
#print axioms ArithCoh.Deligne.arithmeticNegativeCrossEffectOnModels_square
#check ArithCoh.Deligne.arithmeticNegativeCrossEffectOnModels_square
#print axioms ArithCoh.Deligne.arithmeticNegativeCrossEffectOnModels_defaultStatement
#check ArithCoh.Deligne.arithmeticNegativeCrossEffectOnModels_defaultStatement
#print axioms ArithCoh.Deligne.arithmeticNegativeCrossEffectOnModels_default
#check ArithCoh.Deligne.arithmeticNegativeCrossEffectOnModels_default
run_cmd Lean.Elab.Command.liftTermElabM do
  for (n,k) in [
    (``ArithCoh.Deligne.arithmeticLineModel,5),
    (``ArithCoh.Deligne.arithmeticLambdaLineOfModel,6),
    (``ArithCoh.Deligne.arithmeticLambdaModelComparison,7),
    (``ArithCoh.Deligne.arithmeticInsertionOnModels,9),
    (``ArithCoh.Deligne.arithmeticInsertionOnModels_squareStatement,11),
    (``ArithCoh.Deligne.arithmeticInsertionOnModels_square,11),
    (``ArithCoh.Deligne.arithmeticLambdaAlongModels,9),
    (``ArithCoh.Deligne.arithmeticLambdaAlongModels_squareStatement,11),
    (``ArithCoh.Deligne.arithmeticLambdaAlongModels_square,11),
    (``ArithCoh.Deligne.arithmeticBalancedTwistAlongModels,11),
    (``ArithCoh.Deligne.arithmeticBalancedTwistAlongModels_squareStatement,13),
    (``ArithCoh.Deligne.arithmeticBalancedTwistAlongModels_square,13),
    (``ArithCoh.Deligne.arithmeticBalancedInsertionOnModels,12),
    (``ArithCoh.Deligne.arithmeticBalancedInsertionOnModels_squareStatement,15),
    (``ArithCoh.Deligne.arithmeticBalancedInsertionOnModels_square,15),
    (``ArithCoh.Deligne.arithmeticInsertionOnModels_conjugateStatement,11),
    (``ArithCoh.Deligne.arithmeticInsertionOnModels_conjugate,11),
    (``ArithCoh.Deligne.arithmeticNegativeCrossEffectOnModels,11),
    (``ArithCoh.Deligne.arithmeticNegativeCrossEffectModelComparison,14),
    (``ArithCoh.Deligne.arithmeticNegativeCrossEffectOnModelsSquare,15),
    (``ArithCoh.Deligne.arithmeticNegativeCrossEffectOnModels_square,15),
    (``ArithCoh.Deligne.arithmeticNegativeCrossEffectOnModels_defaultStatement,7),
    (``ArithCoh.Deligne.arithmeticNegativeCrossEffectOnModels_default,7)] do
    let ci ← Lean.getConstInfo n
    unless ci.type.getNumHeadForalls == k do
      throwError "{n}: expected{k} original parameters, got{ci.type.getNumHeadForalls}; no extra comparison/square/endpoint premise allowed"
  let requireBody (n : Lean.Name) (required : List Lean.Name) := do
    let ci ← Lean.getConstInfo n
    let value ← match ci with
      | .defnInfo d => pure d.value
      | .thmInfo d => pure d.value
      | _ => throwError "{n}: must be produced/proved, not assumed"
    let mut deps := value.getUsedConstantsAsSet
    let mut todo := deps.toList
    let mut seen : Lean.NameSet := {}
    for _ in [:6] do
      let mut next := []
      for q in todo do
        if !seen.contains q && ((q.toString.startsWith "_private." &&
            (q.toString.splitOn ".").contains "ArithmeticNegativeInsertionModelCoherence") ||
            q.toString.startsWith "ArithCoh.Deligne.arithmeticLambdaAlongModels.") then
          seen := seen.insert q
          let qi ← Lean.getConstInfo q
          let v? := match qi with
            | .defnInfo d => some d.value
            | .thmInfo d => some d.value
            | _ => none
          if let some v := v? then
            for z in v.getUsedConstantsAsSet.toList do
              deps := deps.insert z
              next := z :: next
      todo := next
    for q in required do
      unless deps.contains q do
        throwError "{n}: lost actual producer{q}"
  requireBody ``ArithCoh.Deligne.arithmeticLineModel
    [``ArithCoh.FiniteProjectiveModel, ``ArithCoh.SerreLambda.commonCechTruncation]
  requireBody ``ArithCoh.Deligne.arithmeticLambdaLineOfModel
    [``ArithCoh.SerreLambda.LambdaLine, ``ArithCoh.SerreLambda.integralDeterminantData]
  requireBody ``ArithCoh.Deligne.arithmeticLambdaModelComparison
    [``ArithCoh.SerreLambda.modelDeterminantComparison]
  requireBody ``ArithCoh.Deligne.arithmeticInsertionOnModels
    [``ArithCoh.DRR.Divisor.curveInsertionToModel]
  requireBody ``ArithCoh.Deligne.arithmeticInsertionOnModels_square
    [``ArithCoh.DRR.Divisor.curveInsertionToModel_targetChange,
     ``ArithCoh.DRR.InsertionMaps.ExtensionModel.KernelComparison.publishedInsertion_sourceChange]
  requireBody ``ArithCoh.Deligne.arithmeticLambdaAlongModels
    [``ArithCoh.SerreLambda.modelDeterminantAlong,
     ``ArithCoh.SerreLambda.commonCechTruncationMap,
     ``ArithCoh.SerreLambda.commonCechTruncationMap_isQuasiIso]
  requireBody ``ArithCoh.Deligne.arithmeticBalancedTwistAlongModels
    [``ArithCoh.Deligne.arithmeticBalancedNegativeTwist, ``ArithCoh.Deligne.arithmeticLambdaAlongModels]
  requireBody ``ArithCoh.Deligne.arithmeticBalancedInsertionOnModels
    [``ArithCoh.Deligne.arithmeticBalancedTwistAlongModels, ``ArithCoh.Deligne.arithmeticInsertionOnModels]
  requireBody ``ArithCoh.Deligne.arithmeticBalancedInsertionOnModels_square
    [``ArithCoh.Deligne.arithmeticBalancedTwistAlongModels,
     ``ArithCoh.Deligne.arithmeticInsertionOnModels]
  requireBody ``ArithCoh.Deligne.arithmeticNegativeCrossEffectOnModels
    [``ArithCoh.DRR.PairingMaps.crossEffect, ``ArithCoh.Deligne.arithmeticInsertionOnModels]
  requireBody ``ArithCoh.Deligne.arithmeticNegativeCrossEffectOnModels_square
    [``ArithCoh.Deligne.arithmeticInsertionOnModels, ``ArithCoh.Deligne.arithmeticLambdaModelComparison]
  for (n,k) in [
    (``ArithCoh.Deligne.arithmeticInsertionOnModels_square,11),
    (``ArithCoh.Deligne.arithmeticLambdaAlongModels_square,11),
    (``ArithCoh.Deligne.arithmeticBalancedTwistAlongModels_square,13),
    (``ArithCoh.Deligne.arithmeticBalancedInsertionOnModels_square,15),
    (``ArithCoh.Deligne.arithmeticInsertionOnModels_conjugate,11),
    (``ArithCoh.Deligne.arithmeticNegativeCrossEffectOnModels_square,15),
    (``ArithCoh.Deligne.arithmeticNegativeCrossEffectOnModels_default,7)] do
    let ci ← Lean.getConstInfo n
    let expanded ← Lean.Meta.deltaExpand ci.type (fun q => (q.toString.startsWith "ArithCoh.Deligne.arithmetic" &&
        q.toString.endsWith "Statement") ||
        q == ``ArithCoh.Deligne.arithmeticNegativeCrossEffectOnModelsSquare ||
        q.toString.endsWith ".fixedCrossEffectStatementNative")
    Lean.Meta.forallTelescopeReducing expanded fun xs body => do
      unless xs.size == k && body.getAppFn.isConstOf ``Eq do
        throwError "{n}: UNFOLDED COUNT{xs.size} expected{k}; HEAD{body.getAppFn}; BODY{body}"
      Lean.logInfo m!"FULLY UNFOLDED ACTUAL SQUARE {n}:\n{body}"
  let sq ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticNegativeCrossEffectOnModels_square
  unless (← Lean.Meta.isProp sq.type) do
    throwError "negative square is not a proof of a Prop"
  let expandedSq ← Lean.Meta.deltaExpand sq.type (fun q => (q.toString.startsWith "ArithCoh.Deligne.arithmetic" &&
        q.toString.endsWith "Statement") ||
        q == ``ArithCoh.Deligne.arithmeticNegativeCrossEffectOnModelsSquare ||
        q.toString.endsWith ".fixedCrossEffectStatementNative")
  Lean.Meta.forallTelescopeReducing expandedSq fun xs body => do
    unless xs.size == 15 && body.getAppFn.isConstOf ``Eq do
      throwError "fully unfolded negative square gained premises or lost WHOLE equivalence equality"
    for q in [``ArithCoh.Deligne.arithmeticInsertionOnModels,
        ``ArithCoh.Deligne.arithmeticLambdaModelComparison,
        ``ArithCoh.DRR.PairingMaps.crossEffect, ``TensorProduct.congr,
        ``LinearEquiv.dualMap, ``LinearEquiv.trans] do
      unless body.getUsedConstantsAsSet.contains q do
        throwError "fully unfolded negative square lost SAME actual map/factor{q}"
    Lean.logInfo m!"FULLY UNFOLDED WHOLE ACTUAL NEGATIVE PAIRING MODEL SQUARE:\n{body}"
  let df ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticNegativeCrossEffectOnModels_default
  let expandedDefault ← Lean.Meta.deltaExpand df.type (fun q => (q.toString.startsWith "ArithCoh.Deligne.arithmetic" &&
        q.toString.endsWith "Statement") ||
        q == ``ArithCoh.Deligne.arithmeticNegativeCrossEffectOnModelsSquare ||
        q.toString.endsWith ".fixedCrossEffectStatementNative")
  Lean.Meta.forallTelescopeReducing expandedDefault fun _ body => do
    unless body.getUsedConstantsAsSet.contains ``ArithCoh.DRR.Divisor.arithmeticNegativeInsertionCrossEffect &&
        body.getUsedConstantsAsSet.contains ``ArithCoh.Deligne.arithmeticNegativeCrossEffectOnModels do
      throwError "canonical default lost SAME published original arithmetic map"
  Lean.logInfo m!"SAME PUBLISHED ORIGINAL MAP:\n{df.type}"
