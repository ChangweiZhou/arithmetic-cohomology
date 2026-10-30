import Lean.Util.FoldConsts
import RequestProject.Deligne.ArithmeticBalancedNegativeTwist

#print axioms ArithCoh.Deligne.arithmeticBalancedNegativeTwist
#check ArithCoh.Deligne.arithmeticBalancedNegativeTwist
#print axioms ArithCoh.Deligne.arithmeticBalancedNegativeTwist_kernel_square
#check ArithCoh.Deligne.arithmeticBalancedNegativeTwist_kernel_square
#print axioms ArithCoh.Deligne.arithmeticBalancedNegativeTwist_section
#check ArithCoh.Deligne.arithmeticBalancedNegativeTwist_section
#print axioms ArithCoh.Deligne.arithmeticBalancedNegativeTwist_unique
#check ArithCoh.Deligne.arithmeticBalancedNegativeTwist_unique
#print axioms ArithCoh.Deligne.arithmeticBalancedNegativeTwistLambda
#check ArithCoh.Deligne.arithmeticBalancedNegativeTwistLambda
#print axioms ArithCoh.Deligne.arithmeticBalancedNegativeInsertion
#check ArithCoh.Deligne.arithmeticBalancedNegativeInsertion

run_cmd Lean.Elab.Command.liftTermElabM do
  for n in [``ArithCoh.Deligne.arithmeticBalancedNegativeTwist,
    ``ArithCoh.Deligne.arithmeticBalancedNegativeTwistLambda,
    ``ArithCoh.Deligne.arithmeticBalancedNegativeInsertion] do
    let ci ← Lean.getConstInfo n
    unless ci.type.getNumHeadForalls == 9 do
      throwError "{n}: extra frame/model/compatibility/endpoint premise"
    unless ci.type.getUsedConstantsAsSet.contains
        ``ArithCoh.RelativeCanonical.sheafTensor &&
      ci.type.getUsedConstantsAsSet.contains ``ArithCoh.DRR.Divisor.twistDown do
      throwError "{n}: lost SAME original negative-twist/tensor carriers"
  let ci ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticBalancedNegativeTwist
  let .defnInfo d := ci | throwError "balanced map must be constructed"
  unless d.value.getUsedConstantsAsSet.contains ``Classical.choose &&
    d.value.getUsedConstantsAsSet.toList.any
      (fun n => n.toString.endsWith ".arithmeticBalanced_exists") do
    throwError "balanced map lost produced original-frame construction"
  for (n,k) in [(``ArithCoh.Deligne.arithmeticBalancedNegativeTwist_kernel_square,9),
    (``ArithCoh.Deligne.arithmeticBalancedNegativeTwist_section,13),
    (``ArithCoh.Deligne.arithmeticBalancedNegativeTwist_unique,11)] do
    let ci ← Lean.getConstInfo n
    unless ci.type.getNumHeadForalls == k && (← Lean.Meta.isProp ci.type) do
      throwError "{n}: lost normalized proposition/every original section/uniqueness interface"
    unless ci.type.getUsedConstantsAsSet.contains
      ``ArithCoh.Deligne.arithmeticBalancedNegativeTwist do
      throwError "{n}: normalization does not concern SAME constructed map"
  let sq ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticBalancedNegativeTwist_kernel_square
  unless sq.type.getUsedConstantsAsSet.contains ``ArithCoh.DRR.Divisor.insertionSequence &&
    sq.type.getUsedConstantsAsSet.contains ``ArithCoh.RelativeCanonical.sheafTensorMap do
    throwError "kernel square lost literal ORIGINAL kernel inclusion/tensor map"
  let sec ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticBalancedNegativeTwist_section
  unless sec.type.getUsedConstantsAsSet.contains ``ArithCoh.DRR.Divisor.twistDownTensorIso &&
    sec.type.getUsedConstantsAsSet.contains ``ArithCoh.SerreLambda.sheafTensorSection do
    throwError "section formula lost original multiplication/sheafification unit"
  let lam ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticBalancedNegativeTwistLambda
  let .defnInfo dl := lam | throwError "lambda transport must be produced"
  unless dl.value.getUsedConstantsAsSet.contains ``ArithCoh.SerreLambda.arithmeticLambdaIsoMap &&
    dl.value.getUsedConstantsAsSet.contains ``ArithCoh.Deligne.arithmeticBalancedNegativeTwist do
    throwError "lambda transport lost SAME original coefficient-induced map"
  let ins ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticBalancedNegativeInsertion
  let .defnInfo di := ins | throwError "balanced insertion must be produced"
  unless di.value.getUsedConstantsAsSet.contains ``ArithCoh.DRR.Divisor.arithmeticInsertion &&
    di.value.getUsedConstantsAsSet.contains ``ArithCoh.Deligne.arithmeticBalancedNegativeTwistLambda &&
    ins.type.getUsedConstantsAsSet.contains ``ArithCoh.DRR.Divisor.curveAcyclicQuotientData do
    throwError "balanced insertion lost original nonacyclic insertion/native supported term"
  Lean.logInfo m!"WHOLE ORIGINAL BALANCED KERNEL SQUARE:\n{sq.type}"
  Lean.logInfo m!"EVERY ORIGINAL PURE SECTION/SAME MULTIPLICATION:\n{sec.type}"
  Lean.logInfo m!"ORIGINAL BALANCED NONACYCLIC INSERTION:\n{ins.type}"
