module

public import RequestProject.DRR.Divisor.CurveAcyclicCycleLift
public import RequestProject.DRR.AcyclicTermTransport

/-!
# Actual geometric comparison of the acyclic finite extension with H⁰

The degree-zero term map is the actual integral geometric row splitting.
Its augmentation triangle is proved from actual Čech-to-sheaf naturality,
not installed as an equality of determinant maps or as a model hypothesis.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

namespace ArithCoh.DRR.Divisor
open InsertionMaps SerreLambda AcyclicModel

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)
  [Subsingleton (HR (baseHom C.f) (twistDown E.ι N) 1)]

/-- The genuine middle H⁰ model; its full H¹ vanishing follows from the geometric LES. -/
def curveAcyclicTargetModel : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C N) := by
  haveI := acyclicInsertionH1_subsingleton E N hN
  haveI := curve_HR_finite C N hN 0
  haveI := curveAcyclicH0_projective C N hN
  haveI : Subsingleton (TwoTermH1 (commonCechTruncation C N)) :=
    (commonCechTruncationH1 C N hN).toEquiv.subsingleton
  exact concentratedModel (commonCechTruncationH0 C N).symm

/-- The original raw finite-extension differential actually vanishes on this locus. -/
theorem curveAcyclicCompatibleLift_differential
    (s : (acyclicInsertionRow E N hN).Section) :
    (curveAcyclicCompatibleLift C E N hN s).differential = 0 := by
  apply LinearMap.ext
  intro z
  rfl

/-- A literal integral term isomorphism from the actual finite extension to geometric H⁰. -/
def curveAcyclicMiddleComparison (s : (acyclicInsertionRow E N hN).Section) :
    TwoTermHom
      (P0 := (curveAcyclicKernelModel C E N hN).P0 ×
        TwoTermH0 (commonCechTruncation C (restrictQuot E.ι N)))
      (P1 := (curveAcyclicKernelModel C E N hN).P1)
      (Q0 := (curveAcyclicTargetModel C E N hN).P0)
      (Q1 := (curveAcyclicTargetModel C E N hN).P1)
      (curveAcyclicCompatibleLift C E N hN s).differential
      (curveAcyclicTargetModel C E N hN).d where
  f0 := (curveAcyclicMiddleH0Split C E N hN s).toLinearMap
  f1 := LinearMap.id
  comm := by
    rw [curveAcyclicCompatibleLift_differential]
    apply LinearMap.ext
    intro z
    rfl

/-- Quasi-isomorphism follows from the actual bijections on terms, over the integral base. -/
theorem curveAcyclicMiddleComparison_isQuasiIso
    (s : (acyclicInsertionRow E N hN).Section) :
    IsQuasiIso (curveAcyclicMiddleComparison C E N hN s) :=
  isQuasiIso_of_bijective _ (curveAcyclicMiddleH0Split C E N hN s).bijective
    Function.bijective_id

/-- The original ambient augmentation triangle commutes strictly in both degrees. -/
theorem curveAcyclicMiddleComparison_augmentation
    (s : (acyclicInsertionRow E N hN).Section) :
    (curveAcyclicTargetModel C E N hN).toC.comp
      (curveAcyclicMiddleComparison C E N hN s) =
        (curveAcyclicCompatibleLift C E N hN s).toMiddle := by
  apply TwoTermHom.ext'
  · apply LinearMap.ext
    rintro ⟨a,q⟩
    have h := congrArg (fun x => ((commonCechTruncationH0 C N).symm x).val)
      (curveAcyclicMiddleH0Split_augmentation C E N hN s a q)
    dsimp only at h
    rw [LinearEquiv.symm_apply_apply] at h
    exact h.symm
  · apply LinearMap.ext
    intro z
    change (0 : _) = (curveInsertionExact C E N hN).row1.i 0
    exact (map_zero _).symm

/-- The independently normalized S6 comparison is induced by this actual geometric map. -/
theorem curveAcyclicMiddleComparison_normalized
    (s : (acyclicInsertionRow E N hN).Section)
    (b0 : IntegralDeterminantData (𝓞 K) K
      ((curveAcyclicKernelModel C E N hN).P0 ×
        TwoTermH0 (commonCechTruncation C (restrictQuot E.ι N))))
    (b1 : IntegralDeterminantData (𝓞 K) K (curveAcyclicKernelModel C E N hN).P1)
    (q0 : IntegralDeterminantData (𝓞 K) K (curveAcyclicTargetModel C E N hN).P0)
    (q1 : IntegralDeterminantData (𝓞 K) K (curveAcyclicTargetModel C E N hN).P1) :
    letI := curveInsertionQuotientH0_projective C E N hN
    letI := curveInsertionQuotientH0_finite C E N hN
    letI := curveInsertionQuotientH1_subsingleton C E N hN
    twoTermDetTransport b0 b1 q0 q1 (curveAcyclicMiddleComparison C E N hN s)
      (curveAcyclicMiddleComparison_isQuasiIso C E N hN s) =
    modelDeterminantComparison (curveAcyclicCompatibleLift C E N hN s).middleModel
      (curveAcyclicTargetModel C E N hN) b0 b1 q0 q1 := by
  haveI := curveInsertionQuotientH0_projective C E N hN
  haveI := curveInsertionQuotientH0_finite C E N hN
  haveI := curveInsertionQuotientH1_subsingleton C E N hN
  have H : TwoTermHomotopy ((curveAcyclicTargetModel C E N hN).toC.comp
      (curveAcyclicMiddleComparison C E N hN s))
        (curveAcyclicCompatibleLift C E N hN s).toMiddle := by
    rw [curveAcyclicMiddleComparison_augmentation]
    exact TwoTermHomotopy.refl _
  exact modelDeterminantComparison_unique
    (curveAcyclicCompatibleLift C E N hN s).middleModel
    (curveAcyclicTargetModel C E N hN) b0 b1 q0 q1
    (curveAcyclicMiddleComparison C E N hN s)
    (curveAcyclicMiddleComparison_isQuasiIso C E N hN s) H

end ArithCoh.DRR.Divisor
