import Lean.Util.FoldConsts
import RequestProject.Deligne.ArithmeticNegativeCrossEffectCubeModelCoherence

#print axioms ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourceModelChange
#check ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourceModelChange
#print axioms ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourceModelChangeStatement
#check ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourceModelChangeStatement
#print axioms ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourceModelChange_eq
#check ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourceModelChange_eq
#print axioms ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourceModelChangeInverseStatement
#check ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourceModelChangeInverseStatement
#print axioms ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourceModelChangeInverse_eq
#check ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourceModelChangeInverse_eq
#print axioms ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_targetModelChange
#check ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_targetModelChange
#print axioms ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_targetModelChangeStatement
#check ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_targetModelChangeStatement
#print axioms ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_targetModelChange_eq
#check ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_targetModelChange_eq
#print axioms ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_targetModelChangeInverseStatement
#check ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_targetModelChangeInverseStatement
#print axioms ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_targetModelChangeInverse_eq
#check ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_targetModelChangeInverse_eq
#print axioms ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_modelSquare
#check ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_modelSquare
#print axioms ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_natural
#check ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_natural

run_cmd Lean.Elab.Command.liftTermElabM do
  let owner := "ArithmeticNegativeCrossEffectCubeModelCoherence"
  let own (n : Lean.Name) := n.toString.startsWith "_private." &&
    (n.toString.splitOn ".").contains owner
  let exactOld (owner suffix : String) := do
    let foundNames := (← Lean.getEnv).constants.toList.filterMap fun (n,_) =>
      if n.toString.startsWith "_private." && (n.toString.splitOn ".").contains owner &&
          n.toString.endsWith suffix then some n else none
    unless foundNames.length == 1 do throwError "missing/ambiguous source-bound declaration {owner}/{suffix}"
    pure foundNames.head!
  let findOwned := exactOld owner
  let ownDeps (value : Lean.Expr) := do
    let mut deps := value.getUsedConstantsAsSet
    let mut todo := deps.toList
    let mut seen : Lean.NameSet := {}
    for _ in [:24] do
      let mut next := []
      for q in todo do
        if own q && !seen.contains q then
          seen := seen.insert q
          let ci ← Lean.getConstInfo q
          let value? := match ci with
            | .defnInfo d => some d.value
            | .thmInfo d => some d.value
            | _ => none
          if let some v := value? then
            for z in v.getUsedConstantsAsSet.toList do
              deps := deps.insert z
              next := z :: next
      todo := next
    pure deps
  let ci ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourceModelChange
  unless ci.type.getNumHeadForalls == 19 do
    throwError "arithmeticNegativeCrossEffectCube_sourceModelChange: gained supplied action/cube/coherence/metric input"
  let ci ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourceModelChangeStatement
  unless ci.type.getNumHeadForalls == 19 do
    throwError "arithmeticNegativeCrossEffectCube_sourceModelChangeStatement: gained supplied action/cube/coherence/metric input"
  let ci ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourceModelChange_eq
  unless ci.type.getNumHeadForalls == 19 do
    throwError "arithmeticNegativeCrossEffectCube_sourceModelChange_eq: gained supplied action/cube/coherence/metric input"
  let ci ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourceModelChangeInverseStatement
  unless ci.type.getNumHeadForalls == 19 do
    throwError "arithmeticNegativeCrossEffectCube_sourceModelChangeInverseStatement: gained supplied action/cube/coherence/metric input"
  let ci ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourceModelChangeInverse_eq
  unless ci.type.getNumHeadForalls == 19 do
    throwError "arithmeticNegativeCrossEffectCube_sourceModelChangeInverse_eq: gained supplied action/cube/coherence/metric input"
  let ci ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_targetModelChange
  unless ci.type.getNumHeadForalls == 19 do
    throwError "arithmeticNegativeCrossEffectCube_targetModelChange: gained supplied action/cube/coherence/metric input"
  let ci ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_targetModelChangeStatement
  unless ci.type.getNumHeadForalls == 19 do
    throwError "arithmeticNegativeCrossEffectCube_targetModelChangeStatement: gained supplied action/cube/coherence/metric input"
  let ci ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_targetModelChange_eq
  unless ci.type.getNumHeadForalls == 19 do
    throwError "arithmeticNegativeCrossEffectCube_targetModelChange_eq: gained supplied action/cube/coherence/metric input"
  let ci ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_targetModelChangeInverseStatement
  unless ci.type.getNumHeadForalls == 19 do
    throwError "arithmeticNegativeCrossEffectCube_targetModelChangeInverseStatement: gained supplied action/cube/coherence/metric input"
  let ci ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_targetModelChangeInverse_eq
  unless ci.type.getNumHeadForalls == 19 do
    throwError "arithmeticNegativeCrossEffectCube_targetModelChangeInverse_eq: gained supplied action/cube/coherence/metric input"
  let ci ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_modelSquare
  unless ci.type.getNumHeadForalls == 19 do
    throwError "arithmeticNegativeCrossEffectCube_modelSquare: gained supplied action/cube/coherence/metric input"
  let ci ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_natural
  unless ci.type.getNumHeadForalls == 19 do
    throwError "arithmeticNegativeCrossEffectCube_natural: gained supplied action/cube/coherence/metric input"

  let ci ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_natural
  let .thmInfo whole := ci | throwError "actual whole cube law must be a theorem"
  let deps ← ownDeps whole.value
  for suffix in [".CubeModelCoherence.sourceModelSquare", ".CubeModelCoherence.targetModelSquare",
      ".CubeWholeNativeModel.nativeModelSquare", ".CubeWholeModelAssembly.wholeModelSquare",
      ".CubeComparisonNormalization.aAtCubes", ".CubeComparisonNormalization.bAtCubes",
      ".DeligneTensorActionNormalization.tensor_function_heq"] do
    let q ← findOwned suffix
    unless deps.contains q do throwError "whole cube lost produced exact model/natural map {q}"
  for q in [``ArithCoh.Deligne.arithmeticNegativeHomCubeOfModels_natural,
      ``Module.ext', ``LinearMap.ext, ``congr_heq] do
    unless deps.contains q do throwError "whole cube lost original native law/produced scalar proof {q}"
  for suffix in [".originalHomCubePointwise", ".DeligneCrossEffectCubeTransport.natural"] do
    let q ← exactOld "ArithmeticNegativeCrossEffectCubeModels" suffix
    unless deps.contains q do throwError "whole cube lost SAME accepted native/transport constructor {q}"
  for suffix in ["hSource", "hTarget", "jSource", "jTarget", "aSource", "aTarget", "bSource", "bTarget"] do
    let q ← findOwned (".CubeWholeCoherence." ++ suffix ++ "Equality")
    let ci ← Lean.getConstInfo q
    unless ci.type.getNumHeadForalls == 19 do throwError "same-action equality gained supplied premise"
    let .defnInfo d := ci | throwError "actual scalar equality must be produced"
    let ds ← ownDeps d.value
    for k in [``Module.ext', ``Eq.refl] do
      unless ds.contains k do throwError "actual scalar equality lost pointwise rfl proof {q}/{k}"
  let normalize ← findOwned ".CubeComparisonNormalization.normalizeBoth"
  let .defnInfo d ← Lean.getConstInfo normalize | throwError "normalization must be produced"
  unless d.value.getUsedConstantsAsSet.contains ``Eq.casesOn ||
      d.value.getUsedConstantsAsSet.contains ``Eq.rec || d.value.getUsedConstantsAsSet.contains ``Eq.ndrec do
    throwError "model normalization is not equality-only"
  let canonical ← exactOld "ArithmeticNegativeCrossEffectCubeModels" ".arithmeticPairingModelsChange"
  let laws := [
    (``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourceModelChange_eq, ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourceModelChangeStatement, ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourceModelChange, false),
    (``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourceModelChangeInverse_eq, ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourceModelChangeInverseStatement, ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourceModelChange, true),
    (``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_targetModelChange_eq, ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_targetModelChangeStatement, ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_targetModelChange, false),
    (``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_targetModelChangeInverse_eq, ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_targetModelChangeInverseStatement, ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_targetModelChange, true)]
  for (proof,spec,actual,inv) in laws do
    let ci ← Lean.getConstInfo proof
    let expanded ← Lean.Meta.deltaExpand ci.type (fun n => n == spec)
    Lean.Meta.forallTelescopeReducing expanded fun xs body => do
      unless xs.size == 20 && body.getAppFn.isConstOf ``Eq do
        throwError "normalization lost EVERY-vector Eq or gained supplied endpoint"
      let body ← Lean.Meta.deltaExpand body (fun n => own n && n.toString.endsWith ".carrierChange")
      let ds := body.getUsedConstantsAsSet
      for q in [actual,canonical] do
        unless ds.contains q do throwError "model comparison lost SAME actual/canonical map {q}"
      if inv && !ds.contains ``LinearEquiv.symm then throwError "inverse normalization lost actual inverse"
      Lean.logInfo m!"CHECKED EVERY-VECTOR ACTUAL MODEL COMPARISON {proof} ({xs.size} exact binders):\n{body}"
  let expanded ← Lean.Meta.deltaExpand whole.type
    (fun n => n == ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_modelSquare)
  Lean.Meta.forallTelescopeReducing expanded fun xs body => do
    unless xs.size == 20 && body.getAppFn.isConstOf ``Eq do
      throwError "whole cube lost exact EVERY-vector equality/5-model scope"
    let ds := body.getUsedConstantsAsSet
    for q in [``ArithCoh.Deligne.arithmeticNegativeCrossEffectCubeOfModels,
        ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourceModelChange,
        ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_targetModelChange,
        ``TensorProduct.congr, ``LinearEquiv.refl] do
      unless ds.contains q do throwError "whole cube lost SAME actual constructor {q}"
    for idx in [9,10] do
      unless (body.find? (fun e => e.isAppOf ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCubeOfModels &&
          e.getAppNumArgs == 14 && e.getAppArgs[9]! == xs[idx]!)).isSome do
        throwError "whole square lost OLD/NEW actual five-model cube"
    Lean.logInfo m!"CHECKED WHOLE ORIGINAL CUBE FIVE-MODEL SQUARE ({xs.size} exact binders):\n{body}"
