import Lean.Util.FoldConsts
import RequestProject.Deligne.ArithmeticCartierNativePairingTensor

#print axioms ArithCoh.Deligne.arithmeticSupportedDeterminantRank
#check ArithCoh.Deligne.arithmeticSupportedDeterminantRank

#print axioms ArithCoh.Deligne.arithmeticSupportedExteriorCommonDegree
#check ArithCoh.Deligne.arithmeticSupportedExteriorCommonDegree

#print axioms ArithCoh.Deligne.arithmeticPairingNegativeCommonExteriorNorm
#check ArithCoh.Deligne.arithmeticPairingNegativeCommonExteriorNorm

#print axioms ArithCoh.Deligne.arithmeticSupportedNativeDetToCommonExterior
#check ArithCoh.Deligne.arithmeticSupportedNativeDetToCommonExterior

#print axioms ArithCoh.Deligne.arithmeticCartierNativeDeterminantTensorEquiv
#check ArithCoh.Deligne.arithmeticCartierNativeDeterminantTensorEquiv

#print axioms ArithCoh.Deligne.arithmeticCartierNativeDeterminantTensor_square
#check ArithCoh.Deligne.arithmeticCartierNativeDeterminantTensor_square

run_cmd Lean.Elab.Command.liftTermElabM do
  let i ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticCartierNativeDeterminantTensor_square
  unless ← Lean.Meta.isProp i.type do
    throwError "native determinant-data square must export a proposition"
  unless i.type.getNumHeadForalls == 10 do
    throwError "native determinant square gained a comparison/model premise"
  Lean.Meta.forallTelescope i.type fun xs body => do
    unless body.getAppFn.isConstOf ``Eq && body.getAppArgs.size == 3 do
      throwError "native determinant-data square must hold on EVERY vector"
    let domain ← Lean.Meta.inferType xs.back!
    unless domain.getUsedConstantsAsSet.contains
        ``ArithCoh.DRR.Divisor.curveAcyclicQuotientData do
      throwError "native tensor domain lost actual curveAcyclicQuotientData"
    unless body.getAppArgs[2]!.getUsedConstantsAsSet.contains
        ``ArithCoh.Deligne.arithmeticCartierNormSupportedExteriorEquiv do
      throwError "native tensor square lost SAME canonical supported exterior norm"
  Lean.logInfo m!"WHOLE ORIGINAL NATIVE DETERMINANT TENSOR SQUARE:\n{i.type}"
  let info ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticCartierNativeDeterminantTensorEquiv
  unless info.type.getNumHeadForalls == 9 do
    throwError "actual tensor map gained an extra premise"
  let .defnInfo d := info | throwError "actual native tensor map must be constructed"
  let cs := d.value.getUsedConstantsAsSet.toList
  unless d.value.getUsedConstantsAsSet.contains
      ``ArithCoh.Deligne.arithmeticCartierNormSupportedExteriorEquiv &&
      cs.any (fun n => n.toString.endsWith ".nativeTensorSource") &&
      cs.any (fun n => n.toString.endsWith ".nativeTensorTarget") &&
      d.value.getUsedConstantsAsSet.contains ``LinearEquiv.trans &&
      d.value.getUsedConstantsAsSet.contains ``LinearEquiv.symm do
    throwError "actual tensor map lost exact native-reference/exterior conjugation"
  let .defnInfo c ← Lean.getConstInfo
      ``ArithCoh.Deligne.arithmeticSupportedNativeDetToCommonExterior |
    throwError "native coordinate map must be constructed"
  unless c.value.getUsedConstantsAsSet.contains
      ``ArithCoh.Deligne.arithmeticSupportedExteriorDetEquiv &&
      c.value.getUsedConstantsAsSet.contains
      ``ArithCoh.Deligne.arithmeticSupportedExteriorCommonDegree do
    throwError "actual native determinant reference transport lost original wedge/degree maps"
