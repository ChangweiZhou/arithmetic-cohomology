import Lean.Meta.Tactic.Delta
import Lean.Util.FoldConsts
import RequestProject.Deligne.ArithmeticCartierNormDescent
import RequestProject.Deligne.ArithmeticCartierNormUnit

#print axioms ArithCoh.Deligne.arithmeticCartierNativeGenericBasis
#check ArithCoh.Deligne.arithmeticCartierNativeGenericBasis
#print axioms ArithCoh.Deligne.arithmeticCartierNativeTensorGenericBasis
#check ArithCoh.Deligne.arithmeticCartierNativeTensorGenericBasis
#print axioms ArithCoh.Deligne.arithmeticCartierGenericAlgebraCancellation_fixedReference_detIdeal
#check ArithCoh.Deligne.arithmeticCartierGenericAlgebraCancellation_fixedReference_detIdeal
#print axioms ArithCoh.Deligne.arithmeticCartierLocalBasisAtGenericRank
#check ArithCoh.Deligne.arithmeticCartierLocalBasisAtGenericRank
#print axioms ArithCoh.Deligne.arithmeticCartierLocalCoefficientBasisAtGenericRank
#check ArithCoh.Deligne.arithmeticCartierLocalCoefficientBasisAtGenericRank
#print axioms ArithCoh.Deligne.arithmeticCartierLocalFieldBasis
#check ArithCoh.Deligne.arithmeticCartierLocalFieldBasis
#print axioms ArithCoh.Deligne.arithmeticCartierNativeDetIdeal_localGenerator
#check ArithCoh.Deligne.arithmeticCartierNativeDetIdeal_localGenerator
#print axioms ArithCoh.Deligne.arithmeticCartierLocalAlgebraFieldBasis
#check ArithCoh.Deligne.arithmeticCartierLocalAlgebraFieldBasis
#print axioms ArithCoh.Deligne.arithmeticCartierLocalTensorBasisAtGenericRank
#check ArithCoh.Deligne.arithmeticCartierLocalTensorBasisAtGenericRank
#print axioms ArithCoh.Deligne.arithmeticCartierLocalTensorFieldBasis
#check ArithCoh.Deligne.arithmeticCartierLocalTensorFieldBasis
#print axioms ArithCoh.Deligne.arithmeticCartierNativeTensorDetIdeal_localGenerator
#check ArithCoh.Deligne.arithmeticCartierNativeTensorDetIdeal_localGenerator
#print axioms ArithCoh.Deligne.arithmeticCartierNativeAlgebraDetIdeal_localGenerator
#check ArithCoh.Deligne.arithmeticCartierNativeAlgebraDetIdeal_localGenerator
#print axioms ArithCoh.Deligne.arithmeticCartierLocalFieldBasis_eq_frame
#check ArithCoh.Deligne.arithmeticCartierLocalFieldBasis_eq_frame
#print axioms ArithCoh.Deligne.arithmeticCartierLocalTensorFieldBasis_eq_product
#check ArithCoh.Deligne.arithmeticCartierLocalTensorFieldBasis_eq_product
#print axioms ArithCoh.Deligne.arithmeticCartierNormLineNativeLattice
#check ArithCoh.Deligne.arithmeticCartierNormLineNativeLattice
#print axioms ArithCoh.Deligne.arithmeticCartierNormTensorNativeLattice
#check ArithCoh.Deligne.arithmeticCartierNormTensorNativeLattice
#print axioms ArithCoh.Deligne.arithmeticCartierNormAlgebraNativeLattice
#check ArithCoh.Deligne.arithmeticCartierNormAlgebraNativeLattice
#print axioms ArithCoh.Deligne.arithmeticCartierNormNativeLattices_local
#check ArithCoh.Deligne.arithmeticCartierNormNativeLattices_local
#print axioms ArithCoh.Deligne.arithmeticCartierNormNativeLattices_global
#check ArithCoh.Deligne.arithmeticCartierNormNativeLattices_global
#print axioms ArithCoh.Deligne.arithmeticCartierNormNativeEquiv
#check ArithCoh.Deligne.arithmeticCartierNormNativeEquiv
#print axioms ArithCoh.Deligne.arithmeticCartierNormNativeEquiv_coe
#check ArithCoh.Deligne.arithmeticCartierNormNativeEquiv_coe
#print axioms ArithCoh.Deligne.arithmeticCartierNormNativeEquiv_generic
#check ArithCoh.Deligne.arithmeticCartierNormNativeEquiv_generic

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticCartierGenericAlgebraCancellation_fixedReference_detIdeal
  unless ← Lean.Meta.isProp info.type do
    throwError "inferred determinant assertion must export a proposition"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticCartierNativeDetIdeal_localGenerator
  unless ← Lean.Meta.isProp info.type do
    throwError "inferred determinant assertion must export a proposition"

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticCartierNativeTensorDetIdeal_localGenerator
  unless ← Lean.Meta.isProp info.type do
    throwError "inferred determinant assertion must export a proposition"

#print axioms ArithCoh.Mumford.canLattice_eq_span_integralBasis
#check ArithCoh.Mumford.canLattice_eq_span_integralBasis

#print axioms ArithCoh.Mumford.detIdeal_canLattice_integralBasis
#check ArithCoh.Mumford.detIdeal_canLattice_integralBasis

#print axioms ArithCoh.Mumford.detIdeal_canLattice_baseChangeBasis
#check ArithCoh.Mumford.detIdeal_canLattice_baseChangeBasis

#print axioms ArithCoh.Mumford.detIdeal_scalarExtension
#check ArithCoh.Mumford.detIdeal_scalarExtension

#print axioms ArithCoh.Mumford.detIdeal_span_rankTuple
#check ArithCoh.Mumford.detIdeal_span_rankTuple

run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticCartierNormNativeLattices_local
  unless ← Lean.Meta.isProp info.type do
    throwError "inferred actual local-product assertion must export a proposition"

#print axioms ArithCoh.Deligne.arithmeticCartierNormUnitH0ToAlgebra
#check ArithCoh.Deligne.arithmeticCartierNormUnitH0ToAlgebra

#print axioms ArithCoh.Deligne.arithmeticCartierNormUnitGeneric
#check ArithCoh.Deligne.arithmeticCartierNormUnitGeneric

#print axioms ArithCoh.Deligne.arithmeticCartierNormUnitGeneric_tmul
#check ArithCoh.Deligne.arithmeticCartierNormUnitGeneric_tmul

#print axioms ArithCoh.Deligne.arithmeticCartierNormUnitGeneric_canLattice
#check ArithCoh.Deligne.arithmeticCartierNormUnitGeneric_canLattice

#print axioms ArithCoh.Deligne.arithmeticCartierNormUnitGeneric_fixedReference_detIdeal
#check ArithCoh.Deligne.arithmeticCartierNormUnitGeneric_fixedReference_detIdeal

-- Independent contract guard for the inferred WHOLE every-vector triangle.
-- No supplied comparison/frame/rank parameter may appear in the interface.
run_cmd Lean.Elab.Command.liftTermElabM do
  let info ← Lean.getConstInfo ``ArithCoh.Deligne.arithmeticCartierNormNativeEquiv_generic
  unless ← Lean.Meta.isProp info.type do
    throwError "whole generic triangle must export a proposition"
  unless info.type.getNumHeadForalls == 10 do
    throwError "whole triangle interface gained an unexpected parameter: {info.type}"
  Lean.Meta.forallTelescope info.type fun xs body => do
    unless body.getAppFn.isConstOf ``Eq && body.getAppArgs.size == 3 do
      throwError "whole triangle must be an equality on every native vector"
    let lhs := body.getAppArgs[1]!
    let rhs := body.getAppArgs[2]!
    unless lhs.getUsedConstantsAsSet.contains
        ``ArithCoh.Deligne.arithmeticCartierNormNativeEquiv do
      throwError "triangle lost the SAME integral norm map"
    unless rhs.getUsedConstantsAsSet.contains
        ``ArithCoh.Deligne.arithmeticCartierGenericNormSquare do
      throwError "triangle lost the SAME canonical generic norm map"
    unless rhs.getUsedConstantsAsSet.contains
        ``ArithCoh.Mumford.FiniteNormSquare.tensorDetCoordinate &&
        rhs.getUsedConstantsAsSet.contains ``LinearEquiv.symm do
      throwError "triangle lost the exterior-coordinate/inverse-coordinate square"
    let domain ← Lean.Meta.inferType xs.back!
    unless domain.getUsedConstantsAsSet.contains
        ``ArithCoh.Deligne.arithmeticCartierNormTensorNativeLattice &&
        domain.getUsedConstantsAsSet.contains
        ``ArithCoh.Deligne.arithmeticCartierNormAlgebraNativeLattice do
      throwError "triangle domain is not the literal native tensor/algebra product"
  let unfolded ← Lean.Meta.deltaExpand info.type fun n =>
    n == ``ArithCoh.Deligne.arithmeticCartierNormTensorNativeLattice ||
    n == ``ArithCoh.Deligne.arithmeticCartierNormAlgebraNativeLattice ||
    n == ``ArithCoh.Deligne.arithmeticCartierNormLineNativeLattice
  Lean.logInfo m!"WHOLE GENERIC TRIANGLE UNFOLDED NATIVE CARRIERS:\n{unfolded}"
