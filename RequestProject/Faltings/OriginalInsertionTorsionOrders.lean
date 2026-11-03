import RequestProject.Faltings.OriginalInsertionTorsionKernel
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
local macro "indicesKernel%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionTorsionKernel
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)
include hN in
/-- The finite-order cancellation required by the two saturation indices.
No torsion order is discarded, and no division or nonzero-order premise is
used at this algebraic stage. -/
private theorem originalInsertion_torsion_orders :
    Nat.card (originalLastTorB C N ⧸ LinearMap.range ((indicesKernel% originalInsertionTorArrow) C E N)) *
        Nat.card (originalLastTorA C E N) =
      Nat.card (Submodule.torsion (𝓞 K) ((indicesKernel% originalInsertionK) C E N)) *
        Nat.card (originalLastTorB C N) := by
  let A : Type := originalLastTorA C E N
  let B : Type := originalLastTorB C N
  let addA : AddCommGroup A := inferInstance
  let modA : Module (𝓞 K) A := inferInstance
  let addB : AddCommGroup B := inferInstance
  let modB : Module (𝓞 K) B := inferInstance
  letI : AddCommGroup A := addA
  letI : Module (𝓞 K) A := modA
  letI : AddCommGroup B := addB
  letI : Module (𝓞 K) B := modB
  let t : A →ₗ[𝓞 K] B := (indicesKernel% originalInsertionTorArrow) C E N
  letI : AddCommGroup (A ⧸ LinearMap.ker t) :=
    @Submodule.Quotient.addCommGroup (𝓞 K) A inferInstance addA modA (LinearMap.ker t)
  letI : AddCommMonoid (A ⧸ LinearMap.ker t) :=
    (@Submodule.Quotient.addCommGroup (𝓞 K) A inferInstance addA modA
      (LinearMap.ker t)).toAddCommMonoid
  letI : Module (𝓞 K) (A ⧸ LinearMap.ker t) :=
    @Submodule.Quotient.module (𝓞 K) A inferInstance addA modA (LinearMap.ker t)
  letI : AddCommGroup (B ⧸ LinearMap.range t) :=
    @Submodule.Quotient.addCommGroup (𝓞 K) B inferInstance addB modB (LinearMap.range t)
  letI : AddCommMonoid (B ⧸ LinearMap.range t) :=
    (@Submodule.Quotient.addCommGroup (𝓞 K) B inferInstance addB modB
      (LinearMap.range t)).toAddCommMonoid
  letI : Module (𝓞 K) (B ⧸ LinearMap.range t) :=
    @Submodule.Quotient.module (𝓞 K) B inferInstance addB modB (LinearMap.range t)
  have hA := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker t)
  have hB := Submodule.card_eq_card_quotient_mul_card (LinearMap.range t)
  let e := @LinearMap.quotKerEquivRange (𝓞 K) A B inferInstance addA addB modA modB t
  have hq := Nat.card_congr e.toEquiv
  have hk := Nat.card_congr ((indicesKernel% originalInsertionTorKEquiv) C E N hN).toEquiv
  rw [hq, ← hk] at hA
  rw [hA, hB]
  ring


#print axioms originalInsertion_torsion_orders
end ArithCoh.Faltings.RiemannRochConstruction
