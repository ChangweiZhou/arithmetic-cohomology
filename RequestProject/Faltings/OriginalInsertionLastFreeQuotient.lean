import RequestProject.Faltings.OriginalInsertionLastKernel

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-! Exact continuation at the actual last-row quotient boundary.
No independent quotient map, image frame or section is introduced. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda
open scoped nonZeroDivisors TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

-- These are exactly the inherited quotient structures, with their superclass
-- arguments explicit. No new additive operation or scalar action is installed.
private instance originalLastFreeSourceAdd :
    AddCommMonoid (ActualRR.integralH1Free (originalLastFreeConnecting C E N hN)) := by
  let d := originalLastFreeConnecting C E N hN
  let A : Type := originalLastAf C E N
  let addA : AddCommGroup A := inferInstance
  let modA : Module (𝓞 K) A := inferInstance
  let H : Type := ActualRR.integralH1 d
  let addH : AddCommGroup H :=
    @Submodule.Quotient.addCommGroup (𝓞 K) A inferInstance addA modA (LinearMap.range d)
  let modH : @Module (𝓞 K) H inferInstance addH.toAddCommMonoid :=
    @Submodule.Quotient.module (𝓞 K) A inferInstance addA modA (LinearMap.range d)
  exact (@Submodule.Quotient.addCommGroup (𝓞 K) H inferInstance addH modH
    (ActualRR.integralH1Torsion d)).toAddCommMonoid

private instance originalLastFreeSourceModule :
    @Module (𝓞 K) (ActualRR.integralH1Free (originalLastFreeConnecting C E N hN))
      inferInstance (originalLastFreeSourceAdd C E N hN) := by
  let d := originalLastFreeConnecting C E N hN
  let A : Type := originalLastAf C E N
  let addA : AddCommGroup A := inferInstance
  let modA : Module (𝓞 K) A := inferInstance
  let H : Type := ActualRR.integralH1 d
  let addH : AddCommGroup H :=
    @Submodule.Quotient.addCommGroup (𝓞 K) A inferInstance addA modA (LinearMap.range d)
  let modH : @Module (𝓞 K) H inferInstance addH.toAddCommMonoid :=
    @Submodule.Quotient.module (𝓞 K) A inferInstance addA modA (LinearMap.range d)
  exact @Submodule.Quotient.module (𝓞 K) H inferInstance addH modH
    (ActualRR.integralH1Torsion d)

private instance originalLastFreeMiddleAdd :
    AddCommMonoid (originalLastAf C E N ⧸ originalLastS C E N hN) :=
  (@Submodule.Quotient.addCommGroup (𝓞 K) (originalLastAf C E N)
    inferInstance inferInstance inferInstance (originalLastS C E N hN)).toAddCommMonoid

private instance originalLastFreeMiddleModule :
    @Module (𝓞 K) (originalLastAf C E N ⧸ originalLastS C E N hN)
      inferInstance (originalLastFreeMiddleAdd C E N hN) :=
  @Submodule.Quotient.module (𝓞 K) (originalLastAf C E N)
    inferInstance inferInstance inferInstance (originalLastS C E N hN)

private instance originalLastFreeTargetAdd : AddCommMonoid (originalLastBf C N) :=
  (@Submodule.Quotient.addCommGroup (𝓞 K) (HR (baseHom C.f) N 1)
    inferInstance inferInstance inferInstance (originalLastTorB C N)).toAddCommMonoid

private instance originalLastFreeTargetModule :
    @Module (𝓞 K) (originalLastBf C N) inferInstance (originalLastFreeTargetAdd C N) :=
  @Submodule.Quotient.module (𝓞 K) (HR (baseHom C.f) N 1)
    inferInstance inferInstance inferInstance (originalLastTorB C N)

/-- The checked saturated-boundary quotient, followed by the actual H1 map. -/
def originalLastFreeQuotientEquiv :
    ActualRR.integralH1Free (originalLastFreeConnecting C E N hN) ≃ₗ[𝓞 K]
      originalLastBf C N := by
  let u := originalLastSQuotientEquiv C E N hN
  let e := @ActualRR.saturatedBoundaryQuotientEquivFree (𝓞 K)
    (HR (baseHom C.f) (restrictQuot E.ι N) 0) (originalLastAf C E N)
    inferInstance inferInstance inferInstance inferInstance inferInstance
    (originalLastFreeConnecting C E N hN)
  exact e.symm.trans u

include hN in
@[simp] theorem originalLastFreeQuotientEquiv_projection (x : originalLastAf C E N) :
    originalLastFreeQuotientEquiv C E N hN
      (ActualRR.toIntegralH1Free (originalLastFreeConnecting C E N hN) x) =
      originalLastFreeArrow C E N x := by
  let d := originalLastFreeConnecting C E N hN
  let e := ActualRR.saturatedBoundaryQuotientEquivFree d
  have he : e ((originalLastS C E N hN).mkQ x) = ActualRR.toIntegralH1Free d x := by
    let f := ActualRR.toIntegralH1Free d
    have htransport (S : Submodule (𝓞 K) (originalLastAf C E N))
        (h : LinearMap.ker f = S) :
        (show (originalLastAf C E N ⧸ S) ≃ₗ[𝓞 K] ActualRR.integralH1Free d from by
          rw [← h]
          exact f.quotKerEquivOfSurjective (ActualRR.toIntegralH1Free_surjective d))
            (S.mkQ x) = f x := by
      subst S
      rfl
    exact htransport _ (ActualRR.toIntegralH1Free_ker d)
  change originalLastSQuotientEquiv C E N hN (e.symm (ActualRR.toIntegralH1Free d x)) = _
  rw [← he, e.symm_apply_apply]
  rfl

#print axioms originalLastFreeQuotientEquiv
#print axioms originalLastFreeQuotientEquiv_projection

end ArithCoh.Faltings.RiemannRochConstruction
