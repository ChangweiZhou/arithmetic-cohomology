import RequestProject.Faltings.OriginalInsertionTorsionOrders
import RequestProject.Faltings.OriginalInsertionTorsionCokernel
import RequestProject.Faltings.ActualArithmeticChiBoundaryIndex
import Mathlib.LinearAlgebra.Quotient.Card

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-! SOURCE-ONLY actual finite-index cancellation. These are the original
insertion torsion maps, now attached to the retained middle/last map owners.
The two H1 torsion orders are kept. No Haar or index identity is supplied. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor
open scoped nonZeroDivisors TensorProduct
local macro "indicesMiddleDiagnostic%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "indicesMiddleActual%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "indicesLast%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionLastKernel
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "indicesOrders%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionTorsionOrders
    `ArithCoh.Faltings.RiemannRochConstruction.originalInsertion_torsion_orders)
local macro "indicesCokernel%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionTorsionCokernel
    `ArithCoh.Faltings.RiemannRochConstruction.originalInsertionTorCokernelEquiv)
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)
private instance originalInsertionLastSatAddGroup :
    AddGroup (ActualRR.saturatedBoundaries (originalLastFreeConnecting C E N hN)) :=
  (@Submodule.addCommGroup (𝓞 K) (originalLastAf C E N)
    inferInstance inferInstance inferInstance
      (ActualRR.saturatedBoundaries (originalLastFreeConnecting C E N hN))).toAddGroup

private instance originalInsertionFirstSatAddGroup :
    AddGroup (ActualRR.saturatedBoundaries
      ((indicesMiddleDiagnostic% originalInsertionRestriction) C E N 0)) :=
  (@Submodule.addCommGroup (𝓞 K) (HR (baseHom C.f) (restrictQuot E.ι N) 0)
    inferInstance inferInstance inferInstance (ActualRR.saturatedBoundaries
      ((indicesMiddleDiagnostic% originalInsertionRestriction) C E N 0))).toAddGroup

/-- Both integer saturation indices are the existing actual boundary
indices, applied to the original quotient and the original δ followed by
H1/torsion. This is the finite cancellation in the Haar increment. -/
theorem originalInsertion_boundary_indices_cancel :
    (ActualRR.integralBoundarySublattice
        (originalLastFreeConnecting C E N hN)).toAddSubgroup.index *
      Nat.card (originalLastTorA C E N) =
    (ActualRR.integralBoundarySublattice
        (((indicesMiddleDiagnostic% originalInsertionRestriction) C E N 0))).toAddSubgroup.index *
      Nat.card (originalLastTorB C N) := by
  rw [ActualRR.integralBoundary_index, ActualRR.integralBoundary_index,
    ← Nat.card_congr ((indicesCokernel%) C E N hN).toEquiv]
  exact (indicesOrders%) C E N hN


#print axioms originalInsertion_boundary_indices_cancel
end ArithCoh.Faltings.RiemannRochConstruction
