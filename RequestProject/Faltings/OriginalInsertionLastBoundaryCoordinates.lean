import RequestProject.Faltings.OriginalInsertionLastKernel
import RequestProject.Faltings.ActualArithmeticChiGenericBoundary

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-! SOURCE-ONLY actual last boundary coordinates. The middle Kfree lattice is
identified integrally with the image of the original connecting morphism in
H1/torsion. The last saturated-image basis is transported from that SAME frame. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor
open scoped TensorProduct nonZeroDivisors
local macro "lastBoundaryMiddle%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "lastBoundaryDiagnostic%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImageDiagnostic
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

private theorem originalLastRangeProjection_ker :
    LinearMap.ker (originalLastFreeConnecting C E N hN).rangeRestrict =
      ActualRR.saturatedBoundaries
        ((lastBoundaryDiagnostic% originalInsertionRestriction) C E N 0) := by
  let q := (lastBoundaryDiagnostic% originalInsertionRestriction) C E N 0
  let δ := (lastBoundaryMiddle% actualMiddleConnecting) C E N hN
  have hex := (lastBoundaryMiddle% actualMiddle_restriction_connecting_exact) C E N hN
  ext x
  change (originalLastFreeConnecting C E N hN).rangeRestrict x = 0 ↔ _
  rw [Subtype.ext_iff]
  change (originalLastTorA C E N).mkQ (δ x) = 0 ↔
    x ∈ ActualRR.saturatedBoundaries q
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · intro hx
    obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff (δ x)).mp hx
    change (r : 𝓞 K) • δ x = 0 at hr
    apply (ActualRR.mem_saturatedBoundaries q x).mpr
    refine ⟨r, ?_⟩
    exact (hex ((r : 𝓞 K) • x)).mp ((δ.map_smul (r : 𝓞 K) x).trans hr)
  · intro hx
    obtain ⟨r, b, hb⟩ := (ActualRR.mem_saturatedBoundaries q x).mp hx
    apply (Submodule.mem_torsion_iff (δ x)).mpr
    refine ⟨r, ?_⟩
    change (r : 𝓞 K) • δ x = 0
    calc
      _ = δ ((r : 𝓞 K) • x) := (δ.map_smul (r : 𝓞 K) x).symm
      _ = δ (q b) := congrArg δ hb.symm
      _ = 0 := hex.apply_apply_eq_zero b

-- Exact inherited structures on all four carriers in the actual composite.
private instance originalLastBoundarySourceAdd :
    AddCommMonoid (ActualRR.integralH1Free
      ((lastBoundaryDiagnostic% originalInsertionRestriction) C E N 0)) := by
  let q := (lastBoundaryDiagnostic% originalInsertionRestriction) C E N 0
  let Q : Type := HR (baseHom C.f) (restrictQuot E.ι N) 0
  let addQ : AddCommGroup Q := inferInstance
  let modQ : Module (𝓞 K) Q := inferInstance
  let H : Type := ActualRR.integralH1 q
  let addH : AddCommGroup H :=
    @Submodule.Quotient.addCommGroup (𝓞 K) Q inferInstance addQ modQ (LinearMap.range q)
  let modH : @Module (𝓞 K) H inferInstance addH.toAddCommMonoid :=
    @Submodule.Quotient.module (𝓞 K) Q inferInstance addQ modQ (LinearMap.range q)
  exact (@Submodule.Quotient.addCommGroup (𝓞 K) H inferInstance addH modH
    (ActualRR.integralH1Torsion q)).toAddCommMonoid

private instance originalLastBoundarySourceModule :
    @Module (𝓞 K) (ActualRR.integralH1Free
      ((lastBoundaryDiagnostic% originalInsertionRestriction) C E N 0))
      inferInstance (originalLastBoundarySourceAdd C E N) := by
  let q := (lastBoundaryDiagnostic% originalInsertionRestriction) C E N 0
  let Q : Type := HR (baseHom C.f) (restrictQuot E.ι N) 0
  let addQ : AddCommGroup Q := inferInstance
  let modQ : Module (𝓞 K) Q := inferInstance
  let H : Type := ActualRR.integralH1 q
  let addH : AddCommGroup H :=
    @Submodule.Quotient.addCommGroup (𝓞 K) Q inferInstance addQ modQ (LinearMap.range q)
  let modH : @Module (𝓞 K) H inferInstance addH.toAddCommMonoid :=
    @Submodule.Quotient.module (𝓞 K) Q inferInstance addQ modQ (LinearMap.range q)
  exact @Submodule.Quotient.module (𝓞 K) H inferInstance addH modH
    (ActualRR.integralH1Torsion q)

private instance originalLastBoundarySatAdd :
    AddCommMonoid (HR (baseHom C.f) (restrictQuot E.ι N) 0 ⧸
      ActualRR.saturatedBoundaries
        ((lastBoundaryDiagnostic% originalInsertionRestriction) C E N 0)) :=
  (@Submodule.Quotient.addCommGroup (𝓞 K) (HR (baseHom C.f) (restrictQuot E.ι N) 0)
    inferInstance inferInstance inferInstance (ActualRR.saturatedBoundaries
      ((lastBoundaryDiagnostic% originalInsertionRestriction) C E N 0))).toAddCommMonoid

private instance originalLastBoundarySatModule :
    @Module (𝓞 K) (HR (baseHom C.f) (restrictQuot E.ι N) 0 ⧸
      ActualRR.saturatedBoundaries
        ((lastBoundaryDiagnostic% originalInsertionRestriction) C E N 0))
      inferInstance (originalLastBoundarySatAdd C E N) :=
  @Submodule.Quotient.module (𝓞 K) (HR (baseHom C.f) (restrictQuot E.ι N) 0)
    inferInstance inferInstance inferInstance (ActualRR.saturatedBoundaries
      ((lastBoundaryDiagnostic% originalInsertionRestriction) C E N 0))

private instance originalLastBoundaryKerAdd :
    AddCommMonoid (HR (baseHom C.f) (restrictQuot E.ι N) 0 ⧸
      LinearMap.ker (originalLastFreeConnecting C E N hN).rangeRestrict) :=
  (@Submodule.Quotient.addCommGroup (𝓞 K) (HR (baseHom C.f) (restrictQuot E.ι N) 0)
    inferInstance inferInstance inferInstance
      (LinearMap.ker (originalLastFreeConnecting C E N hN).rangeRestrict)).toAddCommMonoid

private instance originalLastBoundaryKerModule :
    @Module (𝓞 K) (HR (baseHom C.f) (restrictQuot E.ι N) 0 ⧸
      LinearMap.ker (originalLastFreeConnecting C E N hN).rangeRestrict)
      inferInstance (originalLastBoundaryKerAdd C E N hN) :=
  @Submodule.Quotient.module (𝓞 K) (HR (baseHom C.f) (restrictQuot E.ι N) 0)
    inferInstance inferInstance inferInstance
      (LinearMap.ker (originalLastFreeConnecting C E N hN).rangeRestrict)

private instance originalLastBoundaryTargetAdd :
    AddCommMonoid (LinearMap.range (originalLastFreeConnecting C E N hN)) :=
  @Submodule.addCommMonoid (𝓞 K) (originalLastAf C E N)
    inferInstance inferInstance inferInstance (LinearMap.range (originalLastFreeConnecting C E N hN))

private instance originalLastBoundaryTargetModule :
    @Module (𝓞 K) (LinearMap.range (originalLastFreeConnecting C E N hN))
      inferInstance (originalLastBoundaryTargetAdd C E N hN) :=
  @Submodule.module (𝓞 K) (originalLastAf C E N)
    inferInstance inferInstance inferInstance (LinearMap.range (originalLastFreeConnecting C E N hN))

/-- The original middle Kfree is the literal last unsaturated image V. -/
def originalLastKfreeRangeEquiv :
    ActualRR.integralH1Free
        ((lastBoundaryDiagnostic% originalInsertionRestriction) C E N 0) ≃ₗ[𝓞 K]
      LinearMap.range (originalLastFreeConnecting C E N hN) := by
  let q := (lastBoundaryDiagnostic% originalInsertionRestriction) C E N 0
  let v := (originalLastFreeConnecting C E N hN).rangeRestrict
  let e := ActualRR.saturatedBoundaryQuotientEquivFree q
  let f := v.quotKerEquivOfSurjective
    (originalLastFreeConnecting C E N hN).surjective_rangeRestrict
  exact e.symm.trans ((Submodule.quotEquivOfEq _ _
    (originalLastRangeProjection_ker C E N hN).symm).trans f)

@[simp] theorem originalLastKfreeRangeEquiv_projection
    (x : HR (baseHom C.f) (restrictQuot E.ι N) 0) :
    originalLastKfreeRangeEquiv C E N hN
      (ActualRR.toIntegralH1Free
        ((lastBoundaryDiagnostic% originalInsertionRestriction) C E N 0) x) =
      (originalLastFreeConnecting C E N hN).rangeRestrict x := by
  let q := (lastBoundaryDiagnostic% originalInsertionRestriction) C E N 0
  let v := (originalLastFreeConnecting C E N hN).rangeRestrict
  let e := ActualRR.saturatedBoundaryQuotientEquivFree q
  have he : e ((ActualRR.saturatedBoundaries q).mkQ x) =
      ActualRR.toIntegralH1Free q x := by
    let f := ActualRR.toIntegralH1Free q
    have htransport (S : Submodule (𝓞 K) (HR (baseHom C.f) (restrictQuot E.ι N) 0))
        (h : LinearMap.ker f = S) :
        (show (HR (baseHom C.f) (restrictQuot E.ι N) 0 ⧸ S) ≃ₗ[𝓞 K]
            ActualRR.integralH1Free q from by
          rw [← h]
          exact f.quotKerEquivOfSurjective (ActualRR.toIntegralH1Free_surjective q))
            (S.mkQ x) = f x := by
      subst S
      rfl
    exact htransport _ (ActualRR.toIntegralH1Free_ker q)
  change ((Submodule.quotEquivOfEq _ _
    (originalLastRangeProjection_ker C E N hN).symm).trans
      (v.quotKerEquivOfSurjective
        (originalLastFreeConnecting C E N hN).surjective_rangeRestrict))
    (e.symm (ActualRR.toIntegralH1Free q x)) = _
  rw [← he, e.symm_apply_apply]
  rfl

/-- The last saturated-image frame is forced by the retained middle Kfree
frame and its actual integral map into V, followed by saturation. -/
def originalLastSameImageBasis :
    letI := (lastBoundaryMiddle% actualMiddleQ_finite) C E N hN
    letI := (lastBoundaryMiddle% actualMiddleQ_projective) C E N hN
    Basis (Fin ((lastBoundaryDiagnostic% originalMiddleKrank) C E N)) K
      (K ⊗[𝓞 K] originalLastS C E N hN) := by
  letI := (lastBoundaryMiddle% actualMiddleQ_finite) C E N hN
  letI := (lastBoundaryMiddle% actualMiddleQ_projective) C E N hN
  exact ((lastBoundaryDiagnostic% originalMiddleKbasis) C E N hN).map
    ((LinearEquiv.baseChange (𝓞 K) K _ _ (originalLastKfreeRangeEquiv C E N hN)).trans
      (ActualRR.genericActualBoundaryEquiv (originalLastFreeConnecting C E N hN) K))

#print axioms originalLastKfreeRangeEquiv_projection
#print axioms originalLastSameImageBasis
end ArithCoh.Faltings.RiemannRochConstruction
