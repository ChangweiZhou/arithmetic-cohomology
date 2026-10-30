import Lean.Util.FoldConsts
import RequestProject.Deligne.ArithmeticNegativeCrossEffectCubeModels

#print axioms ArithCoh.Deligne.arithmeticNegativeCrossEffectCubeOfModels
#check ArithCoh.Deligne.arithmeticNegativeCrossEffectCubeOfModels
#print axioms ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_squareStatement
#check ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_squareStatement
#print axioms ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_square
#check ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_square
#print axioms ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourceStatement
#check ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourceStatement
#print axioms ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_source
#check ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_source
#print axioms ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourceInverseStatement
#check ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourceInverseStatement
#print axioms ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourceInverse
#check ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourceInverse
#print axioms ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_targetStatement
#check ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_targetStatement
#print axioms ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_target
#check ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_target
#print axioms ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_targetInverseStatement
#check ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_targetInverseStatement
#print axioms ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_targetInverse
#check ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_targetInverse
#print axioms ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourcePureStatement
#check ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourcePureStatement
#print axioms ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourcePure
#check ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourcePure

run_cmd Lean.Elab.Command.liftTermElabM do
  let owner := "ArithmeticNegativeCrossEffectCubeModels"
  let own (n : Lean.Name) := n.toString.startsWith "_private." &&
    (n.toString.splitOn ".").contains owner
  let findOwned (suffix : String) := do
    let foundNames := (← Lean.getEnv).constants.toList.filterMap fun (n, _) =>
      if own n && n.toString.endsWith suffix then some n else none
    unless foundNames.length == 1 do throwError "ambiguous/missing exact owned declaration {suffix}"
    pure foundNames.head!
  let ownDeps (value : Lean.Expr) := do
    let mut deps := value.getUsedConstantsAsSet
    let mut todo := deps.toList
    let mut seen : Lean.NameSet := {}
    for _ in [:12] do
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
  let ci ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCubeOfModels
  unless ci.type.getNumHeadForalls == 14 do
    throwError "arithmeticNegativeCrossEffectCubeOfModels: gained supplied cube/action/comparison/metric input"
  let ci ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_squareStatement
  unless ci.type.getNumHeadForalls == 14 do
    throwError "arithmeticNegativeCrossEffectCube_squareStatement: gained supplied cube/action/comparison/metric input"
  let ci ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_square
  unless ci.type.getNumHeadForalls == 14 do
    throwError "arithmeticNegativeCrossEffectCube_square: gained supplied cube/action/comparison/metric input"
  let ci ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourceStatement
  unless ci.type.getNumHeadForalls == 14 do
    throwError "arithmeticNegativeCrossEffectCube_sourceStatement: gained supplied cube/action/comparison/metric input"
  let ci ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_source
  unless ci.type.getNumHeadForalls == 14 do
    throwError "arithmeticNegativeCrossEffectCube_source: gained supplied cube/action/comparison/metric input"
  let ci ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourceInverseStatement
  unless ci.type.getNumHeadForalls == 14 do
    throwError "arithmeticNegativeCrossEffectCube_sourceInverseStatement: gained supplied cube/action/comparison/metric input"
  let ci ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourceInverse
  unless ci.type.getNumHeadForalls == 14 do
    throwError "arithmeticNegativeCrossEffectCube_sourceInverse: gained supplied cube/action/comparison/metric input"
  let ci ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_targetStatement
  unless ci.type.getNumHeadForalls == 14 do
    throwError "arithmeticNegativeCrossEffectCube_targetStatement: gained supplied cube/action/comparison/metric input"
  let ci ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_target
  unless ci.type.getNumHeadForalls == 14 do
    throwError "arithmeticNegativeCrossEffectCube_target: gained supplied cube/action/comparison/metric input"
  let ci ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_targetInverseStatement
  unless ci.type.getNumHeadForalls == 14 do
    throwError "arithmeticNegativeCrossEffectCube_targetInverseStatement: gained supplied cube/action/comparison/metric input"
  let ci ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_targetInverse
  unless ci.type.getNumHeadForalls == 14 do
    throwError "arithmeticNegativeCrossEffectCube_targetInverse: gained supplied cube/action/comparison/metric input"
  let ci ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourcePureStatement
  unless ci.type.getNumHeadForalls == 14 do
    throwError "arithmeticNegativeCrossEffectCube_sourcePureStatement: gained supplied cube/action/comparison/metric input"
  let ci ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourcePure
  unless ci.type.getNumHeadForalls == 14 do
    throwError "arithmeticNegativeCrossEffectCube_sourcePure: gained supplied cube/action/comparison/metric input"

  let cube ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCubeOfModels
  let .defnInfo cd := cube | throwError "actual cube must be constructed"
  let deps ← ownDeps cd.value
  for q in [``ArithCoh.Deligne.arithmeticNegativeHomCubeOfModels,
      ``ArithCoh.Deligne.homInvEquiv, ``Module.ext', ``LinearMap.ext] do
    unless deps.contains q do throwError "cube lost SAME actual map/canonical identification/scalar proof {q}"
  let source ← findOwned ".sourcePairingAtCube"
  let target ← findOwned ".targetPairingAtCube"
  let canonical ← findOwned ".arithmeticPairingModelsToHom"
  let fromHom ← findOwned ".fromHom"
  let normalize ← findOwned ".normalize"
  let native ← findOwned ".originalHomCubePointwise"
  for q in [source,target,fromHom,normalize,native] do
    unless deps.contains q do throwError "cube lost exact produced attachment {q}"
  for suffix in [".actualCubeSourceModuleEquality",".actualCubeTargetModuleEquality"] do
    let q ← findOwned suffix
    let ci ← Lean.getConstInfo q
    unless ci.type.getNumHeadForalls == 14 do
      throwError "native scalar equality gained an action/compatibility premise"
    let .defnInfo d := ci | throwError "same native scalar action must be proved"
    let ds ← ownDeps d.value
    for k in [``Module.ext', ``LinearMap.ext, ``Eq.refl] do
      unless ds.contains k do throwError "same-action proof lost pointwise scalar rfl {k}"
  let normalization ← Lean.getConstInfo normalize
  let .defnInfo nd := normalization | throwError "dictionary normalization must be constructed"
  unless nd.value.getUsedConstantsAsSet.contains ``Eq.rec ||
      nd.value.getUsedConstantsAsSet.contains ``Eq.casesOn ||
      nd.value.getUsedConstantsAsSet.contains ``Eq.ndrec do
    throwError "normalization is not equality-only"
  let specs := [
    (``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_square,
      ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_squareStatement,15,0),
    (``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_source,
      ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourceStatement,15,1),
    (``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourceInverse,
      ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourceInverseStatement,15,2),
    (``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_target,
      ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_targetStatement,15,3),
    (``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_targetInverse,
      ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_targetInverseStatement,15,4),
    (``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourcePure,
      ``ArithCoh.Deligne.arithmeticNegativeCrossEffectCube_sourcePureStatement,20,5)]
  for (proof,spec,cap,kind) in specs do
    let ci ← Lean.getConstInfo proof
    let .thmInfo th := ci | throwError "actual original map law must be a theorem"
    unless (← Lean.Meta.isProp ci.type) do throwError "actual map law is not a proposition"
    let expanded ← Lean.Meta.deltaExpand ci.type (fun n => n == spec)
    Lean.Meta.forallTelescopeReducing expanded fun xs body => do
      unless xs.size == cap && body.getAppFn.isConstOf ``Eq do
        throwError "actual whole-vector law lost exact Eq/vector scope or gained endpoint inputs"
      let ds := body.getUsedConstantsAsSet
      let which := if kind == 3 || kind == 4 then target else source
      unless ds.contains which do throwError "law lost SAME actual normalized carrier map"
      if kind == 0 then
        for q in [``ArithCoh.Deligne.arithmeticNegativeCrossEffectCubeOfModels,
            native,source,target,``TensorProduct.congr] do
          unless ds.contains q do throwError "native square lost SAME actual map {q}"
      else if kind == 5 then
        unless ds.contains ``TensorProduct.tmul do throwError "pure-vector law lost original tensor generators"
        unless ds.contains ``HSMul.hSMul || ds.contains ``SMul.smul do
          throwError "pure-vector law lost exact coefficient evaluations"
        let ps ← ownDeps th.value
        let raw ← findOwned ".pairingHom_pure"
        unless ps.contains raw do throwError "actual pure law lost SAME canonical homInvEquiv pure formula"
      else
        unless ds.contains canonical do throwError "normalization lost original canonical map on EVERY vector"
        if kind == 2 || kind == 4 then
          unless ds.contains ``LinearEquiv.symm do throwError "normalization lost EVERY inverse vector"
      Lean.logInfo m!"CHECKED ORIGINAL WHOLE MAP/PURE LAW {proof} ({xs.size} exact binders):\n{body}"
