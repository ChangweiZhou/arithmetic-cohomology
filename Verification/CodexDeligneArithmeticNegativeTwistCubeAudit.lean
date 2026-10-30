import Lean.Util.FoldConsts
import RequestProject.Deligne.ArithmeticNegativeTwistCube

#print axioms ArithCoh.Deligne.arithmeticNegativeTwistCube
#check ArithCoh.Deligne.arithmeticNegativeTwistCube
#print axioms ArithCoh.Deligne.arithmeticNegativeTwistCube_square
#check ArithCoh.Deligne.arithmeticNegativeTwistCube_square

run_cmd Lean.Elab.Command.liftTermElabM do
  let ci ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticNegativeTwistCube
  unless ci.type.getNumHeadForalls == 9 do
    throwError "actual cube gained model/frame/cube/Serre/RR endpoint parameters"
  unless ci.type.getUsedConstantsAsSet.contains ``ArithCoh.SerreLambda.arithmeticLambdaLine &&
    ci.type.getUsedConstantsAsSet.contains ``ArithCoh.DRR.Divisor.twistDown &&
    ci.type.getUsedConstantsAsSet.contains ``ArithCoh.RelativeCanonical.sheafTensor &&
    ci.type.getUsedConstantsAsSet.contains ``ArithCoh.DRR.PairingMaps.CrossEffectLine do
    throwError "actual cube lost ORIGINAL lambda/pairing/tensor/negative-twist carriers"
  let .defnInfo d := ci | throwError "actual cube must be constructed"
  let cs := d.value.getUsedConstantsAsSet.toList
  let some un := cs.find? (fun n => n.toString.endsWith ".actualNegativeCubeInsertion") |
    throwError "actual cube lost original insertion cross-effect"
  let some cn := cs.find? (fun n => n.toString.endsWith ".actualNegativeCubeContraction") |
    throwError "actual cube lost native norm contraction"
  unless cs.any (fun n => n.toString.endsWith ".cubeNegative") do
    throwError "actual cube lost literal unit/contraction construction"
  let ui ← Lean.getConstInfo un
  let .defnInfo ud := ui | throwError "actual insertion must be produced"
  unless ui.type.getNumHeadForalls == 9 do
    throwError "insertion cross-effect gained independent bundle/compatibility data"
  let ucs := ud.value.getUsedConstantsAsSet.toList
  let some bn := ucs.find? (fun n => n.toString.endsWith ".actualBalancedCubeInsertionHom") |
    throwError "actual insertion lost normalized balanced insertion slot"
  unless ucs.any (fun n => n.toString.endsWith ".actualPairingToHom") do
    throwError "actual insertion lost original CrossEffectLine order"
  let bi ← Lean.getConstInfo bn
  let .defnInfo bd := bi | throwError "balanced insertion must be produced"
  unless bd.value.getUsedConstantsAsSet.contains ``ArithCoh.DRR.Divisor.arithmeticInsertion &&
    bd.value.getUsedConstantsAsSet.contains ``ArithCoh.Deligne.arithmeticBalancedNegativeInsertion do
    throwError "cube is not using SAME actual nonacyclic/balanced insertion arrows"
  let ni ← Lean.getConstInfo cn
  let .defnInfo nd := ni | throwError "native contraction must be produced"
  unless ni.type.getNumHeadForalls == 9 &&
    nd.value.getUsedConstantsAsSet.contains
      ``ArithCoh.Deligne.arithmeticCartierNativeDeterminantTensorEquiv &&
    nd.value.getUsedConstantsAsSet.contains
      ``ArithCoh.Deligne.arithmeticPairingNegativeHomNorm &&
    ni.type.getUsedConstantsAsSet.contains ``ArithCoh.DRR.Divisor.curveAcyclicQuotientData do
    throwError "cube contraction lost SAME geometric native norm/actual support"
  let sq ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticNegativeTwistCube_square
  unless sq.type.getNumHeadForalls == 10 && (← Lean.Meta.isProp sq.type) do
    throwError "whole cube normalization lost EVERY original vector or gained a premise"
  unless sq.type.getUsedConstantsAsSet.contains un && sq.type.getUsedConstantsAsSet.contains cn do
    throwError "whole square lost SAME original insertion/native contraction"
  let .defnInfo sd := sq | throwError "whole square must be a produced proof"
  unless sd.value.getUsedConstantsAsSet.contains un && sd.value.getUsedConstantsAsSet.contains cn &&
    sd.value.getUsedConstantsAsSet.toList.any (fun n => n.toString.endsWith ".cubeNegative_square") do
    throwError "whole square does not use the exact constructed cube inputs"
  Lean.Meta.forallTelescopeReducing sq.type fun _ body => do
    unless body.getAppFn.isConstOf ``Eq do
      throwError "whole cube normalization is not equality"
    let rhs := body.getAppArgs[2]!
    unless rhs.getUsedConstantsAsSet.contains ``TensorProduct.assoc &&
      rhs.getUsedConstantsAsSet.contains ``TensorProduct.tmul &&
      rhs.getUsedConstantsAsSet.contains cn do
      throwError "whole cube square lost fixed tensor order/SAME inverse native contraction"
    if rhs.getUsedConstantsAsSet.contains ``SMul.smul ||
      rhs.getUsedConstantsAsSet.contains ``HMul.hMul ||
      rhs.getUsedConstantsAsSet.contains ``LinearEquiv.smulOfUnit then
      throwError "whole cube normalization gained a correcting scalar"
  Lean.logInfo m!"ACTUAL ORIGINAL ORDINARY NEGATIVE-TWIST CUBE:\n{ci.type}"
  Lean.logInfo m!"WHOLE ORIGINAL INSERTION / SAME NATIVE CONTRACTION SQUARE:\n{sq.type}"
  Lean.logInfo m!"ACTUAL NONACYCLIC INSERTION SLOT:\n{ui.type}"
  Lean.logInfo m!"ACTUAL NATIVE NORM CONTRACTION SLOT:\n{ni.type}"
