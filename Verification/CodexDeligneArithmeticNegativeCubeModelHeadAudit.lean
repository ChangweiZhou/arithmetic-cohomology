import Lean.Util.FoldConsts
import RequestProject.Deligne.ArithmeticNegativeCubeModelHead

#print axioms ArithCoh.Deligne.arithmeticNegativeCubeModelHead
#check ArithCoh.Deligne.arithmeticNegativeCubeModelHead
#print axioms ArithCoh.Deligne.arithmeticNegativeCubeHomChange
#check ArithCoh.Deligne.arithmeticNegativeCubeHomChange
#print axioms ArithCoh.Deligne.arithmeticNegativeCubeNormHom
#check ArithCoh.Deligne.arithmeticNegativeCubeNormHom
#print axioms ArithCoh.Deligne.arithmeticNegativeCubeModelHeadSquare
#check ArithCoh.Deligne.arithmeticNegativeCubeModelHeadSquare
#print axioms ArithCoh.Deligne.arithmeticNegativeCubeModelHead_natural
#check ArithCoh.Deligne.arithmeticNegativeCubeModelHead_natural

run_cmd Lean.Elab.Command.liftTermElabM do
  for (n,k) in [
    (``ArithCoh.Deligne.arithmeticNegativeCubeModelHead,14),
    (``ArithCoh.Deligne.arithmeticNegativeCubeHomChange,12),
    (``ArithCoh.Deligne.arithmeticNegativeCubeNormHom,9),
    (``ArithCoh.Deligne.arithmeticNegativeCubeModelHeadSquare,19),
    (``ArithCoh.Deligne.arithmeticNegativeCubeModelHead_natural,19)] do
    let ci ← Lean.getConstInfo n
    unless ci.type.getNumHeadForalls == k do
      throwError "{n}: original parameter cap{k} changed to{ci.type.getNumHeadForalls}; no supplied maps/squares/metric endpoint allowed"
  let ctor ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticNegativeCubeModelHead
  let .defnInfo cd := ctor | throwError "actual cube head must be produced"
  for n in [``ArithCoh.Deligne.arithmeticInsertionOnModels,
      ``ArithCoh.Deligne.arithmeticBalancedInsertionOnModels] do
    unless cd.value.getUsedConstantsAsSet.contains n do
      throwError "actual head lost SAME original insertion{n}"
  let some interior := cd.value.getUsedConstantsAsSet.toList.find?
      (fun n => n.toString.endsWith ".modelCubeInsertion") |
    throwError "actual head lost normalized unit-free cube constructor"
  let ni ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticNegativeCubeNormHom
  let .defnInfo nd := ni | throwError "native norm-Hom carrier must be actual"
  unless nd.value.getUsedConstantsAsSet.contains ``ArithCoh.DRR.Divisor.curveAcyclicQuotientData &&
      nd.value.getUsedConstantsAsSet.contains ``ArithCoh.RelativeCanonical.sheafTensor do
    throwError "native norm-Hom replaced SAME original N/LN supported determinant lattices"
  let natural ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticNegativeCubeModelHead_natural
  unless (← Lean.Meta.isProp natural.type) && natural.type.getUsedConstantsAsSet.contains
      ``ArithCoh.Deligne.arithmeticNegativeCubeModelHeadSquare do
    throwError "head theorem lost its closed ACTUAL WHOLE specification"
  let .thmInfo nt := natural | throwError "head coherence must be PROVED"
  let mut deps := nt.value.getUsedConstantsAsSet
  let mut todo := deps.toList
  let mut seen : Lean.NameSet := {}
  for _ in [:7] do
    let mut next := []
    for q in todo do
      if !seen.contains q && q.toString.startsWith "_private." &&
          (q.toString.splitOn ".").contains "ArithmeticNegativeCubeModelHead" then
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
  for q in [``ArithCoh.Deligne.arithmeticInsertionOnModels_square,
      ``ArithCoh.Deligne.arithmeticBalancedInsertionOnModels_square] do
    unless deps.contains q do
      throwError "whole head lost PRODUCED original lower square{q}"
  let expanded ← Lean.Meta.deltaExpand natural.type (fun n =>
    n == ``ArithCoh.Deligne.arithmeticNegativeCubeModelHeadSquare ||
    n.toString.endsWith ".modelCubeInsertionStatement")
  Lean.Meta.forallTelescopeReducing expanded fun xs body => do
    unless xs.size == 20 && body.getAppFn.isConstOf ``Eq do
      throwError "FULLY unfolded head must be20binders/EVERY original Hom vector/Eq,got{xs.size}:{body.getAppFn}"
    let domain ← Lean.Meta.inferType xs.back!
    for q in [``ArithCoh.SerreLambda.arithmeticLambdaLine,
        ``ArithCoh.Deligne.arithmeticLambdaLineOfModel, ``SheafOfModules.unit] do
      unless domain.getUsedConstantsAsSet.contains q do
        throwError "source vector replaced ORIGINAL determinant Hom carrier{q}"
    for q in [interior, ``ArithCoh.Deligne.arithmeticInsertionOnModels,
        ``ArithCoh.Deligne.arithmeticBalancedInsertionOnModels,
        ``ArithCoh.Deligne.arithmeticLambdaModelComparison,
        ``LinearEquiv.arrowCongr, ``TensorProduct.congr] do
      unless body.getUsedConstantsAsSet.contains q do
        throwError "FULLY unfolded head lost SAME actual map/comparison{q}"
    Lean.logInfo m!"EVERY ORIGINAL HOM VECTOR DOMAIN:\n{domain}"
    Lean.logInfo m!"WHOLE ACTUAL FIVE-MODEL CUBE HEAD SQUARE:\n{body}"
