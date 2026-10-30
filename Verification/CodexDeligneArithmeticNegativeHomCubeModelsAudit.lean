import Lean.Util.FoldConsts
import RequestProject.Deligne.ArithmeticNegativeHomCubeModels

#print axioms ArithCoh.Deligne.arithmeticNativeCubeHomContraction
#check ArithCoh.Deligne.arithmeticNativeCubeHomContraction
#print axioms ArithCoh.Deligne.arithmeticNegativeHomCubeOfModels
#check ArithCoh.Deligne.arithmeticNegativeHomCubeOfModels
#print axioms ArithCoh.Deligne.arithmeticNegativeHomCubeModelSquare
#check ArithCoh.Deligne.arithmeticNegativeHomCubeModelSquare
#print axioms ArithCoh.Deligne.arithmeticNegativeHomCubeOfModels_natural
#check ArithCoh.Deligne.arithmeticNegativeHomCubeOfModels_natural

run_cmd Lean.Elab.Command.liftTermElabM do
  for (n,k) in [
    (``ArithCoh.Deligne.arithmeticNativeCubeHomContraction,9),
    (``ArithCoh.Deligne.arithmeticNegativeHomCubeOfModels,14),
    (``ArithCoh.Deligne.arithmeticNegativeHomCubeModelSquare,19),
    (``ArithCoh.Deligne.arithmeticNegativeHomCubeOfModels_natural,19)] do
    let ci ← Lean.getConstInfo n
    unless ci.type.getNumHeadForalls == k do
      throwError "{n}: gained cube/contraction/compatibility/metric inputs; expected{k},got{ci.type.getNumHeadForalls}"
  let ownDeps (value : Lean.Expr) := do
    let mut deps := value.getUsedConstantsAsSet
    let mut todo := deps.toList
    let mut seen : Lean.NameSet := {}
    for _ in [:8] do
      let mut next := []
      for q in todo do
        if !seen.contains q && q.toString.startsWith "_private." &&
            (q.toString.splitOn ".").contains "ArithmeticNegativeHomCubeModels" then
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
    pure deps
  let ci ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticNativeCubeHomContraction
  let .defnInfo cd := ci | throwError "actual contraction must be produced"
  let deps ← ownDeps cd.value
  for q in [``ArithCoh.Deligne.arithmeticCartierNativeDeterminantTensorEquiv,
      ``ArithCoh.Deligne.arithmeticPairingNegativeHomNorm] do
    unless deps.contains q do
      throwError "actual contraction lost SAME original native norm/negative pairing{q}"
  let cube ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticNegativeHomCubeOfModels
  let .defnInfo vd := cube | throwError "actual cube must be constructed"
  for q in [``ArithCoh.Deligne.arithmeticNegativeCubeModelHead,
      ``ArithCoh.Deligne.arithmeticNativeCubeHomContraction] do
    unless vd.value.getUsedConstantsAsSet.contains q do
      throwError "actual cube replaced SAME actual head/contraction{q}"
  let some neg := vd.value.getUsedConstantsAsSet.toList.find?
      (fun n => n.toString.endsWith ".assemblyNegative") |
    throwError "cube lost normalized literal tensor-unit assembly"
  let ng ← Lean.getConstInfo neg
  let .defnInfo nd := ng | throwError "unit assembly must be constructed"
  for q in [``TensorProduct.rid, ``TensorProduct.assoc, ``TensorProduct.congr,
      ``LinearEquiv.symm] do
    unless nd.value.getUsedConstantsAsSet.contains q do
      throwError "cube assembly lost literal normalized unit/inverse maps{q}"
  let cubeDeps ← ownDeps vd.value
  unless cubeDeps.contains ``LinearMap.module do
    throwError "native Hom module alias lost existing canonical pointwise Module constructor"
  let nat ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticNegativeHomCubeOfModels_natural
  let .thmInfo nt := nat | throwError "whole actual cube square must be proved"
  let natDeps ← ownDeps nt.value
  unless natDeps.contains ``ArithCoh.Deligne.arithmeticNegativeCubeModelHead_natural do
    throwError "cube model square lost PRODUCED public original head coherence"
  let expanded ← Lean.Meta.deltaExpand nat.type (fun n =>
    n == ``ArithCoh.Deligne.arithmeticNegativeHomCubeModelSquare ||
    n.toString.endsWith ".assemblyNegativeStatement")
  Lean.Meta.forallTelescopeReducing expanded fun xs body => do
    unless xs.size == 20 && body.getAppFn.isConstOf ``Eq do
      throwError "FULLY unfolded actual cube lost EVERY original vector/whole Eq or gained endpoint premises"
    let domain ← Lean.Meta.inferType xs.back!
    for q in [``ArithCoh.SerreLambda.arithmeticLambdaLine,
        ``ArithCoh.Deligne.arithmeticLambdaLineOfModel, ``SheafOfModules.unit] do
      unless domain.getUsedConstantsAsSet.contains q do
        throwError "cube source substituted original determinant-Hom vector{q}"
    for q in [neg, ``ArithCoh.Deligne.arithmeticNegativeCubeModelHead,
        ``ArithCoh.Deligne.arithmeticNativeCubeHomContraction,
        ``ArithCoh.Deligne.arithmeticNegativeCubeHomChange, ``TensorProduct.congr] do
      unless body.getUsedConstantsAsSet.contains q do
        throwError "WHOLE cube square lost SAME actual map/comparison{q}"
    Lean.logInfo m!"EVERY ORIGINAL NEGATIVE HOM VECTOR:\n{domain}"
    Lean.logInfo m!"WHOLE ACTUAL ORIGINAL MODEL CUBE SQUARE:\n{body}"
