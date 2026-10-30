import Lean.Meta.Tactic.Delta
import Lean.Util.FoldConsts
import RequestProject.Deligne.ArithmeticCartierNormDescent

#print axioms ArithCoh.Deligne.arithmeticCartierNormNativeExteriorEquiv
#check ArithCoh.Deligne.arithmeticCartierNormNativeExteriorEquiv

#print axioms ArithCoh.Deligne.arithmeticCartierNormNativeExteriorSource
#check ArithCoh.Deligne.arithmeticCartierNormNativeExteriorSource

#print axioms ArithCoh.Deligne.arithmeticCartierNormNativeExteriorTarget
#check ArithCoh.Deligne.arithmeticCartierNormNativeExteriorTarget

#print axioms ArithCoh.Deligne.arithmeticCartierNormNativeExterior_square
#check ArithCoh.Deligne.arithmeticCartierNormNativeExterior_square

#print axioms ArithCoh.Deligne.arithmeticCartierNormSupportedExteriorSource
#check ArithCoh.Deligne.arithmeticCartierNormSupportedExteriorSource

#print axioms ArithCoh.Deligne.arithmeticCartierNormSupportedExteriorEquiv
#check ArithCoh.Deligne.arithmeticCartierNormSupportedExteriorEquiv

#print axioms ArithCoh.Deligne.arithmeticCartierNormNativeExterior_generic
#check ArithCoh.Deligne.arithmeticCartierNormNativeExterior_generic

#print axioms ArithCoh.Deligne.arithmeticCartierNormSupportedExterior_square
#check ArithCoh.Deligne.arithmeticCartierNormSupportedExterior_square

#print axioms ArithCoh.Deligne.arithmeticCartierNormSupportedExterior_generic
#check ArithCoh.Deligne.arithmeticCartierNormSupportedExterior_generic

run_cmd Lean.Elab.Command.liftTermElabM do
  for n in [``ArithCoh.Deligne.arithmeticCartierNormNativeExterior_square,
      ``ArithCoh.Deligne.arithmeticCartierNormNativeExterior_generic,
      ``ArithCoh.Deligne.arithmeticCartierNormSupportedExterior_square,
      ``ArithCoh.Deligne.arithmeticCartierNormSupportedExterior_generic] do
    let info ← Lean.getConstInfo n
    unless ← Lean.Meta.isProp info.type do
      throwError "exterior square must export a proposition: {n}"
  for n in [``ArithCoh.Deligne.arithmeticCartierNormNativeExterior_generic,
      ``ArithCoh.Deligne.arithmeticCartierNormSupportedExterior_generic] do
    let info ← Lean.getConstInfo n
    unless info.type.getNumHeadForalls == 10 do
      throwError "whole exterior triangle gained a parameter: {info.type}"
    Lean.Meta.forallTelescope info.type fun xs body => do
      unless body.getAppFn.isConstOf ``Eq && body.getAppArgs.size == 3 do
        throwError "exterior triangle must be an equality on EVERY vector"
      let lhs := body.getAppArgs[1]!
      let rhs := body.getAppArgs[2]!
      unless lhs.getUsedConstantsAsSet.contains
          ``ArithCoh.Deligne.arithmeticCartierNormNativeExteriorTarget do
        throwError "triangle lost the actual exterior target"
      unless rhs.getUsedConstantsAsSet.contains
          ``ArithCoh.Deligne.arithmeticCartierGenericNormSquare do
        throwError "triangle lost the SAME canonical generic norm"
      let d ← Lean.Meta.inferType xs.back!
      unless d.getUsedConstantsAsSet.contains ``ArithCoh.Curves.HR do
        throwError "triangle lost the literal native supported HR0 domain"
      Lean.logInfo m!"EXTERIOR WHOLE TRIANGLE CONTRACT:\n{info.type}"

-- The supported arrow is EXACTLY the data-first generic precomposition.
-- Inspect only the private wrapper and constructor, never geometric bases.
run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticCartierNormSupportedExteriorEquiv
  let .defnInfo d := info | throwError "supported arrow must be an actual definition"
  unless info.type.getNumHeadForalls == 9 do
    throwError "supported arrow gained an unexpected premise"
  let ns := d.value.getUsedConstantsAsSet.toList.filter fun n =>
    n.toString.endsWith ".arithmeticCartierNormSupportedExteriorData"
  unless ns.length == 1 do
    throwError "supported arrow lost its unique actual data producer"
  let .defnInfo pd ← Lean.getConstInfo ns.head! |
    throwError "actual supported data must be constructed"
  let cs := pd.value.getUsedConstantsAsSet.toList
  unless cs.any (fun n => n.toString.endsWith ".nativeExteriorDataPrecompose") &&
      cs.any (fun n => n.toString.endsWith ".arithmeticCartierNormNativeExteriorData") &&
      pd.value.getUsedConstantsAsSet.contains
        ``ArithCoh.Deligne.arithmeticCartierNormSupportedExteriorSource do
    throwError "supported data lost the SAME native datum/canonical unit composition"
  Lean.logInfo m!"SUPPORTED ACTUAL MAP DATA CONTRACT: {ns.head!}"

  let pcs := cs.filter fun n => n.toString.endsWith ".nativeExteriorDataPrecompose"
  unless pcs.length == 1 do
    throwError "actual data lost its unique precomposition constructor"
  let .defnInfo pc ← Lean.getConstInfo pcs.head! |
    throwError "precomposition must be explicitly constructed"
  unless pc.value.getUsedConstantsAsSet.contains ``LinearEquiv.trans do
    throwError "actual supported arrow lost literal equivalence composition"
