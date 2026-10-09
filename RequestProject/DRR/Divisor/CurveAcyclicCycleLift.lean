module

public import RequestProject.DRR.Divisor.CurveInsertionH0Naturality
public import RequestProject.DRR.Divisor.CurveInsertionKernelCoherence
public import RequestProject.DRR.Divisor.CurveAcyclicModel

/-!
# An actual cycle-valued geometric lift on the acyclic insertion locus

The geometric H⁰ row supplies an integral section. The original H⁰-to-Čech
comparison turns it into a literal cycle lift in the ambient middle complex.
The finite extension block is zero because the chosen kernel model is its
actual H⁰ in degree zero, not because a generic rank or a conclusion is assumed.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000

namespace ArithCoh.DRR.Divisor
open InsertionMaps SerreLambda AcyclicModel

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)
  [Subsingleton (HR (baseHom C.f) (twistDown E.ι N) 1)]

/-- A genuine finite kernel model concentrated in its actual geometric H⁰. -/
def curveAcyclicKernelModel :
    FiniteProjectiveModel (𝓞 K) (commonCechTruncation C (twistDown E.ι N)) := by
  have hL := locallyRankOne_twistDown E.ι N E.cartier hN
  haveI := curve_HR_finite C (twistDown E.ι N) hL 0
  haveI := curveAcyclicH0_projective C (twistDown E.ι N) hL
  haveI : Subsingleton (TwoTermH1 (commonCechTruncation C (twistDown E.ι N))) :=
    (commonCechTruncationH1 C (twistDown E.ι N) hL).toEquiv.subsingleton
  exact concentratedModel (commonCechTruncationH0 C (twistDown E.ι N)).symm

/-- Pull the integral geometric row section back to actual ambient cycles. -/
def curveAcyclicCycleSection (s : (acyclicInsertionRow E N hN).Section) :
    TwoTermH0 (commonCechTruncation C (restrictQuot E.ι N)) →ₗ[𝓞 K]
      TwoTermH0 (commonCechTruncation C N) :=
  (commonCechTruncationH0 C N).symm.toLinearMap ∘ₗ s.val ∘ₗ
    (curveInsertionQuotientH0 C E N).toLinearMap

/-- Its projection is literally the original quotient cycle, over the integral base. -/
theorem curveAcyclicCycleSection_projection
    (s : (acyclicInsertionRow E N hN).Section)
    (q : TwoTermH0 (commonCechTruncation C (restrictQuot E.ι N))) :
    (ExtensionModel.ambientProjection (curveInsertionExact C E N hN)).H0map
      (curveAcyclicCycleSection C E N hN s q) = q := by
  apply (curveInsertionQuotientH0 C E N).injective
  rw [curveInsertionH0_projection]
  change acyclicInsertionRestriction E N
    (commonCechTruncationH0 C N
      ((commonCechTruncationH0 C N).symm (s.val (curveInsertionQuotientH0 C E N q)))) = _
  rw [LinearEquiv.apply_symm_apply]
  exact LinearMap.congr_fun s.property (curveInsertionQuotientH0 C E N q)

/-- A genuine compatible raw lift; its zero block follows from its cycle-valued image. -/
def curveAcyclicCompatibleLift (s : (acyclicInsertionRow E N hN).Section) :
    ExtensionModel.CompatibleLift (curveInsertionExact C E N hN)
      (curveAcyclicKernelModel C E N hN) where
  block := 0
  lift := (LinearMap.ker (commonCechTruncation C N)).subtype ∘ₗ
    curveAcyclicCycleSection C E N hN s
  quotient := by
    apply LinearMap.ext
    intro q
    exact congrArg Subtype.val (curveAcyclicCycleSection_projection C E N hN s q)
  square := by
    apply LinearMap.ext
    intro q
    change commonCechTruncation C N (curveAcyclicCycleSection C E N hN s q).val = _
    rw [(curveAcyclicCycleSection C E N hN s q).property]
    simp

/-- The actual geometric row splitting, with the original quotient-cycle coordinates. -/
def curveAcyclicMiddleH0Split (s : (acyclicInsertionRow E N hN).Section) :
    (HR (baseHom C.f) (twistDown E.ι N) 0 ×
      TwoTermH0 (commonCechTruncation C (restrictQuot E.ι N))) ≃ₗ[𝓞 K]
        HR (baseHom C.f) N 0 :=
  ((LinearEquiv.refl (𝓞 K) (HR (baseHom C.f) (twistDown E.ι N) 0)).prodCongr
    (curveInsertionQuotientH0 C E N)).trans ((acyclicInsertionRow E N hN).split s)

/-- The actual cycle augmentation of the split middle model is its geometric H⁰ split. -/
theorem curveAcyclicMiddleH0Split_augmentation
    (s : (acyclicInsertionRow E N hN).Section)
    (a : HR (baseHom C.f) (twistDown E.ι N) 0)
    (q : TwoTermH0 (commonCechTruncation C (restrictQuot E.ι N))) :
    commonCechTruncationH0 C N
      (((ExtensionModel.ambientInjection (curveInsertionExact C E N hN)).H0map
        ((commonCechTruncationH0 C (twistDown E.ι N)).symm a)) +
          curveAcyclicCycleSection C E N hN s q) =
    curveAcyclicMiddleH0Split C E N hN s (a,q) := by
  rw [map_add,curveInsertionH0_injection,LinearEquiv.apply_symm_apply]
  change acyclicInsertionInjection E N a +
    commonCechTruncationH0 C N
      ((commonCechTruncationH0 C N).symm (s.val (curveInsertionQuotientH0 C E N q))) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

end ArithCoh.DRR.Divisor
