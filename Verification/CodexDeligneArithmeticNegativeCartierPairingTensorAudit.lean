import Lean.Util.FoldConsts
import RequestProject.Deligne.ArithmeticNegativeCartierPairingTensor

#print axioms ArithCoh.Deligne.arithmeticNegativeCartierNativeHomSplit
#check ArithCoh.Deligne.arithmeticNegativeCartierNativeHomSplit

#print axioms ArithCoh.Deligne.arithmeticNegativeCartierNativeHomSplit_eval
#check ArithCoh.Deligne.arithmeticNegativeCartierNativeHomSplit_eval

#print axioms ArithCoh.Deligne.arithmeticNegativeCartierPairingTensor
#check ArithCoh.Deligne.arithmeticNegativeCartierPairingTensor

#print axioms ArithCoh.Deligne.arithmeticNegativeCartierPairingTensor_square
#check ArithCoh.Deligne.arithmeticNegativeCartierPairingTensor_square

#print axioms ArithCoh.Deligne.homTensorLine
#check ArithCoh.Deligne.homTensorLine

#print axioms ArithCoh.Deligne.homTensorLine_tmul
#check ArithCoh.Deligne.homTensorLine_tmul

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticNegativeCartierPairingTensor
  unless info.type.getNumHeadForalls == 9 do
    throwError "actual pairing tensor gained a rank/model/tensor/Serre premise"
  unless info.type.getUsedConstantsAsSet.contains ``ArithCoh.Deligne.arithmeticPairingLine &&
      info.type.getUsedConstantsAsSet.contains ``ArithCoh.DRR.Divisor.twistDown &&
      info.type.getUsedConstantsAsSet.contains ``ArithCoh.RelativeCanonical.sheafTensor do
    throwError "pairing tensor lost its ORIGINAL negative-Cartier/unit/tensor carriers"
  let .defnInfo d := info | throwError "pairing tensor must be explicitly produced"
  let cs := d.value.getUsedConstantsAsSet.toList
  unless d.value.getUsedConstantsAsSet.contains
      ``ArithCoh.Deligne.arithmeticPairingNegativeHomNorm &&
      d.value.getUsedConstantsAsSet.contains
      ``ArithCoh.Deligne.arithmeticNegativeCartierNativeHomSplit &&
      cs.any (fun n => n.toString.endsWith ".actualNegativePairingTensorTarget") do
    throwError "pairing tensor lost actual original insertion/native tensor conjugation"
  let si ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticNegativeCartierPairingTensor_square
  unless ← Lean.Meta.isProp si.type do
    throwError "whole actual pairing/native-Hom square must export a proposition"
  Lean.Meta.forallTelescopeReducing si.type fun xs body => do
    unless xs.size == 10 && body.getAppFn.isConstOf ``Eq do
      throwError "pairing square lost its exact interface/EVERY native pairing vector"
    let domain ← Lean.Meta.inferType xs.back!
    unless domain.getUsedConstantsAsSet.contains ``ArithCoh.Deligne.arithmeticPairingLine do
      throwError "pairing square domain is not the ORIGINAL actual arithmetic pairing"
    unless body.getAppArgs[2]!.getUsedConstantsAsSet.contains
        ``ArithCoh.Deligne.arithmeticNegativeCartierNativeHomSplit do
      throwError "pairing square lost SAME native split"
  Lean.logInfo m!"WHOLE ORIGINAL PAIRING TENSOR/NATIVE-HOM SQUARE:\n{si.type}"
  let ev ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticNegativeCartierNativeHomSplit_eval
  unless ← Lean.Meta.isProp ev.type do
    throwError "native split evaluation must export a proposition"
  Lean.Meta.forallTelescopeReducing ev.type fun xs body => do
    unless xs.size == 12 && body.getAppFn.isConstOf ``Eq do
      throwError "native evaluation lost EVERY original f,t,o or gained a premise"
    let lhs := body.getAppArgs[1]!
    let rhs := body.getAppArgs[2]!
    unless lhs.getUsedConstantsAsSet.contains
        ``ArithCoh.Deligne.arithmeticCartierNativeDeterminantTensorEquiv do
      throwError "native evaluation lost SAME original determinant-data tensor arrow"
    let args := rhs.getAppArgs
    unless rhs.getAppFn.isConstOf ``TensorProduct.tmul && args.size >= 2 &&
        args[args.size-2]! == xs[11]! && args.back!.getAppArgs.back! == xs[10]! &&
        args.back!.getAppArgs.any (fun e => e == xs[9]!) do
      throwError "native evaluation must retain exact order o tensor f(t),with no correcting scalar"
    let domain ← Lean.Meta.inferType xs[9]!
    unless domain.getUsedConstantsAsSet.contains
        ``ArithCoh.DRR.Divisor.curveAcyclicQuotientData do
      throwError "native evaluation domain lost actual original determinant data"
  Lean.logInfo m!"WHOLE ORIGINAL NATIVE EVALUATION ORDER/PHASE CONTRACT:\n{ev.type}"
