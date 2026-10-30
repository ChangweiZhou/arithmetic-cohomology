import Lean.Util.FoldConsts
import RequestProject.Deligne.ArithmeticNegativeTwistCubeGrading

#print axioms ArithCoh.Deligne.arithmeticLambdaModelDegree
#check ArithCoh.Deligne.arithmeticLambdaModelDegree
#print axioms ArithCoh.Deligne.arithmeticLambdaModelDegree_iso
#check ArithCoh.Deligne.arithmeticLambdaModelDegree_iso
#print axioms ArithCoh.Deligne.arithmeticLambdaModelDegree_insertion
#check ArithCoh.Deligne.arithmeticLambdaModelDegree_insertion
#print axioms ArithCoh.Deligne.arithmeticPairingModelDegree
#check ArithCoh.Deligne.arithmeticPairingModelDegree
#print axioms ArithCoh.Deligne.arithmeticNegativePairingModelDegree_zero
#check ArithCoh.Deligne.arithmeticNegativePairingModelDegree_zero
#print axioms ArithCoh.Deligne.arithmeticNegativeTwistCube_degree
#check ArithCoh.Deligne.arithmeticNegativeTwistCube_degree
#print axioms ArithCoh.Deligne.arithmeticLambdaModelDegree_stalk
#check ArithCoh.Deligne.arithmeticLambdaModelDegree_stalk
#print axioms ArithCoh.Deligne.arithmeticModelGradedLambda
#check ArithCoh.Deligne.arithmeticModelGradedLambda
#print axioms ArithCoh.Deligne.arithmeticModelGradedPairing
#check ArithCoh.Deligne.arithmeticModelGradedPairing
#print axioms ArithCoh.Deligne.arithmeticModelGradedPairing_degree
#check ArithCoh.Deligne.arithmeticModelGradedPairing_degree
#print axioms ArithCoh.Deligne.arithmeticModelGradedNegativeTwistCube
#check ArithCoh.Deligne.arithmeticModelGradedNegativeTwistCube
#print axioms ArithCoh.Deligne.arithmeticModelGradedNegativeTwistCubeUnderlying
#check ArithCoh.Deligne.arithmeticModelGradedNegativeTwistCubeUnderlying
#print axioms ArithCoh.Deligne.arithmeticModelGradedNegativeTwistCube_underlying
#check ArithCoh.Deligne.arithmeticModelGradedNegativeTwistCube_underlying
#print axioms ArithCoh.Deligne.arithmeticNegativeModelGradedPairing_degree_zero
#check ArithCoh.Deligne.arithmeticNegativeModelGradedPairing_degree_zero
#print axioms ArithCoh.Deligne.arithmeticNegativeTwistCube_output_braid
#check ArithCoh.Deligne.arithmeticNegativeTwistCube_output_braid

run_cmd Lean.Elab.Command.liftTermElabM do
  for (n,k) in [
    (``ArithCoh.Deligne.arithmeticLambdaModelDegree,6),
    (``ArithCoh.Deligne.arithmeticLambdaModelDegree_iso,9),
    (``ArithCoh.Deligne.arithmeticLambdaModelDegree_insertion,7),
    (``ArithCoh.Deligne.arithmeticPairingModelDegree,8),
    (``ArithCoh.Deligne.arithmeticNegativePairingModelDegree_zero,7),
    (``ArithCoh.Deligne.arithmeticNegativeTwistCube_degree,9),
    (``ArithCoh.Deligne.arithmeticLambdaModelDegree_stalk,7),
    (``ArithCoh.Deligne.arithmeticModelGradedLambda,6),
    (``ArithCoh.Deligne.arithmeticModelGradedPairing,8),
    (``ArithCoh.Deligne.arithmeticModelGradedPairing_degree,8),
    (``ArithCoh.Deligne.arithmeticModelGradedNegativeTwistCube,9),
    (``ArithCoh.Deligne.arithmeticModelGradedNegativeTwistCubeUnderlying,9),
    (``ArithCoh.Deligne.arithmeticModelGradedNegativeTwistCube_underlying,9),
    (``ArithCoh.Deligne.arithmeticNegativeModelGradedPairing_degree_zero,7),
    (``ArithCoh.Deligne.arithmeticNegativeTwistCube_output_braid,9)] do
    let ci ← Lean.getConstInfo n
    unless ci.type.getNumHeadForalls == k do
      throwError "{n}: gained model/rank/degree/coherence/cube endpoint inputs"
  let st ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticLambdaModelDegree_stalk
  unless st.type.getUsedConstantsAsSet.contains ``Module.rankAtStalk &&
    st.type.getUsedConstantsAsSet.contains ``ArithCoh.SerreLambda.commonCechFiniteModel &&
    st.type.getUsedConstantsAsSet.contains ``ArithCoh.Deligne.arithmeticLambdaModelDegree do
    throwError "grading lost EVERY original arithmetic prime/actual finite-projective TERMS"
  let ins ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticLambdaModelDegree_insertion
  unless ins.type.getUsedConstantsAsSet.contains ``ArithCoh.DRR.Divisor.curveAcyclicQuotientData &&
    ins.type.getUsedConstantsAsSet.contains ``ArithCoh.DRR.Divisor.twistDown do
    throwError "insertion degree lost actual supported rank or original kernel"
  let gl ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticModelGradedLambda
  let .defnInfo gd := gl | throwError "original graded lambda must be produced"
  unless gd.value.getUsedConstantsAsSet.contains ``ArithCoh.SerreLambda.arithmeticLambdaLine &&
    gd.value.getUsedConstantsAsSet.contains ``ArithCoh.Deligne.arithmeticLambdaModelDegree do
    throwError "graded lambda replaced ORIGINAL lambda or assigned an arbitrary degree"
  let gp ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticModelGradedPairing
  let .defnInfo pd := gp | throwError "original graded pairing must be produced"
  unless pd.value.getUsedConstantsAsSet.contains ``ArithCoh.Deligne.arithmeticModelGradedLambda &&
    pd.value.getUsedConstantsAsSet.contains ``ArithCoh.Deligne.GrLine.dual do
    throwError "graded pairing lost original lambda/dual tensor factors"
  let gc ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticModelGradedNegativeTwistCube
  let .defnInfo cd := gc | throwError "graded cube must be produced"
  let cs := cd.value.getUsedConstantsAsSet.toList
  let some mn := cs.find? (fun n => n.toString.endsWith ".actualNegativeTwistCubeModuleIso") |
    throwError "graded cube lost produced SAME ordinary module map"
  -- Lean hoists the constructor's degree proof into a generated local
  -- theorem. Inspect that proof body as well,not just direct constants.
  let mut degreeDeps := cd.value.getUsedConstantsAsSet
  for n in cd.value.getUsedConstantsAsSet.toList do
    if n.toString.startsWith "ArithCoh.Deligne.arithmeticModelGradedNegativeTwistCube." ||
        (n.toString.startsWith "_private." &&
          (n.toString.splitOn ".").contains "ArithmeticNegativeTwistCubeGrading") then
      let ci ← Lean.getConstInfo n
      let v? := match ci with
        | .defnInfo d => some d.value
        | .thmInfo d => some d.value
        | _ => none
      if let some v := v? then
        for q in v.getUsedConstantsAsSet.toList do
          degreeDeps := degreeDeps.insert q
  unless cd.value.getUsedConstantsAsSet.contains ``ArithCoh.Deligne.GrLine.mkIso &&
    degreeDeps.contains ``ArithCoh.Deligne.arithmeticNegativeTwistCube_degree do
    throwError "graded cube lost PRODUCED actual degree equality (including generated proof body)"
  let mi ← Lean.getConstInfo mn
  let .defnInfo md := mi | throwError "underlying module map must be produced"
  unless mi.type.getNumHeadForalls == 9 && md.value.getUsedConstantsAsSet.contains
    ``ArithCoh.Deligne.arithmeticNegativeTwistCube do
    throwError "graded map gained a comparison premise or replaced actual ordinary cube"
  let un ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticModelGradedNegativeTwistCube_underlying
  unless (← Lean.Meta.isProp un.type) && un.type.getUsedConstantsAsSet.contains
    ``ArithCoh.Deligne.arithmeticModelGradedNegativeTwistCubeUnderlying do
    throwError "underlying theorem lost the closed actual EVERY-vector specification"
  let sp ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticModelGradedNegativeTwistCubeUnderlying
  let .defnInfo sd := sp | throwError "comparison specification must be explicitly defined"
  unless sd.value.getUsedConstantsAsSet.contains ``ArithCoh.Deligne.arithmeticNegativeTwistCube &&
    sd.value.getUsedConstantsAsSet.contains ``ArithCoh.Deligne.arithmeticModelGradedNegativeTwistCube &&
    sd.value.getUsedConstantsAsSet.contains ``ArithCoh.Deligne.arithmeticModelGradedPairing do
    throwError "closed specification lost SAME produced maps/original bundled carriers"
  Lean.Meta.forallTelescopeReducing un.type fun xs body => do
    unless xs.size == 10 && body.getAppFn.isConstOf ``Eq do
      throwError "FULLY UNFOLDED comparison lost EVERY original vector/equality or gained a premise"
    let domain ← Lean.Meta.inferType xs.back!
    unless domain.getUsedConstantsAsSet.contains ``ArithCoh.Deligne.arithmeticModelGradedPairing &&
      domain.getUsedConstantsAsSet.contains ``ArithCoh.DRR.Divisor.twistDown do
      throwError "unfolded comparison has a substitute source vector"
    unless body.getUsedConstantsAsSet.contains ``ArithCoh.Deligne.arithmeticNegativeTwistCube &&
      body.getUsedConstantsAsSet.contains ``ArithCoh.Deligne.arithmeticModelGradedNegativeTwistCube do
      throwError "fully unfolded equality lost SAME original graded/ordinary maps"
    Lean.logInfo m!"FULLY UNFOLDED EVERY ORIGINAL VECTOR COMPARISON:\n{body}"
  let br ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticNegativeTwistCube_output_braid
  unless (← Lean.Meta.isProp br.type) &&
    br.type.getUsedConstantsAsSet.contains ``ArithCoh.Deligne.GrLine.braidIso &&
    br.type.getUsedConstantsAsSet.contains ``TensorProduct.comm do
    throwError "actual output Koszul comparison lost WHOLE braid/ordinary commutation"
  let .thmInfo bd := br | throwError "output braid must be a proved theorem"
  unless bd.value.getUsedConstantsAsSet.contains
    ``ArithCoh.Deligne.arithmeticNegativeModelGradedPairing_degree_zero do
    throwError "output braid no longer uses PRODUCED actual degree zero"
  Lean.logInfo m!"EVERY ORIGINAL PRIME/FINITE-TERM DEGREE:\n{st.type}"
  Lean.logInfo m!"ACTUAL DEGREE-COMPATIBLE GRADED CUBE:\n{gc.type}"
  Lean.logInfo m!"WHOLE SAME ORIGINAL UNDERLYING LINEAR MAP:\n{un.type}"
  Lean.logInfo m!"ACTUAL WHOLE OUTPUT KOSZUL COMPARISON:\n{br.type}"
