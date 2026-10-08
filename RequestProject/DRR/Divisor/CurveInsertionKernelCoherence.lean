module

public import RequestProject.DRR.Divisor.CurveInsertionLiftCoherence
public import RequestProject.DRR.InsertionMaps.ExtensionKernelDeterminant

/-!
# Source and target finite-model coherence for actual geometric insertion

The exact sequence is the genuine common Čech sequence of the divisor
sheaves. Quotient projectivity, finiteness and full H¹ vanishing come from
the existing geometric producer. Kernel and middle H¹ remain unrestricted.
The new source-model comparison is an equality of integral maps, not classes.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open scoped TensorProduct
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

namespace ArithCoh.DRR.Divisor
open InsertionMaps SerreLambda

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)
  (M P : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C (twistDown E.ι N)))
  (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
  (p1 : IntegralDeterminantData (𝓞 K) K M.P1)
  (q0 : IntegralDeterminantData (𝓞 K) K P.P0)
  (q1 : IntegralDeterminantData (𝓞 K) K P.P1)
  (T U : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C N))
  (t0 : IntegralDeterminantData (𝓞 K) K T.P0)
  (t1 : IntegralDeterminantData (𝓞 K) K T.P1)
  (u0 : IntegralDeterminantData (𝓞 K) K U.P0)
  (u1 : IntegralDeterminantData (𝓞 K) K U.P1)

/-- Changing the actual finite kernel model commutes with insertion into
an independently chosen target model, on the original integral lines. -/
theorem curveInsertionToModel_sourceChange :
    curveInsertionToModel C E N hN M p0 p1 T t0 t1 =
    (TensorProduct.congr (modelDeterminantComparison M P p0 p1 q0 q1)
      (LinearEquiv.refl (𝓞 K) (curveAcyclicQuotientData C E N (hN := hN)).lattice)).trans
        (curveInsertionToModel C E N hN P q0 q1 T t0 t1) := by
  haveI := curveInsertionQuotientH0_projective C E N hN
  haveI := curveInsertionQuotientH0_finite C E N hN
  haveI := curveInsertionQuotientH1_subsingleton C E N hN
  exact ExtensionModel.KernelComparison.publishedInsertion_sourceChange
    p0 p1 q0 q1
    (integralDeterminantData (𝓞 K) K
      (M.P0 × TwoTermH0 (commonCechTruncation C (restrictQuot E.ι N))))
    (integralDeterminantData (𝓞 K) K
      (P.P0 × TwoTermH0 (commonCechTruncation C (restrictQuot E.ι N))))
    (curveInsertionQuotientData C E N hN) T t0 t1

/-- The complete source/target model square commutes for the same actual
divisor insertion, with the original S6 comparison normalizations. -/
theorem curveInsertionToModel_modelsChange :
    (curveInsertionToModel C E N hN M p0 p1 T t0 t1).trans
      (modelDeterminantComparison T U t0 t1 u0 u1) =
    (TensorProduct.congr (modelDeterminantComparison M P p0 p1 q0 q1)
      (LinearEquiv.refl (𝓞 K) (curveAcyclicQuotientData C E N (hN := hN)).lattice)).trans
        (curveInsertionToModel C E N hN P q0 q1 U u0 u1) := by
  calc
    _ = curveInsertionToModel C E N hN M p0 p1 U u0 u1 :=
      curveInsertionToModel_targetChange C E N hN M p0 p1 T U t0 t1 u0 u1
    _ = _ := curveInsertionToModel_sourceChange C E N hN M P p0 p1 q0 q1 U u0 u1

/-- Arbitrary actual auxiliary lifts and both finite models can change
together. Every required quotient-model property is a geometric theorem. -/
theorem curveInsertionFromLift_modelsChange
    (L : ExtensionModel.CompatibleLift (curveInsertionExact C E N hN) M)
    (L' : ExtensionModel.CompatibleLift (curveInsertionExact C E N hN) P) :
    (curveInsertionFromLift C E N hN M p0 p1 T t0 t1 L).trans
      (modelDeterminantComparison T U t0 t1 u0 u1) =
    (TensorProduct.congr (modelDeterminantComparison M P p0 p1 q0 q1)
      (LinearEquiv.refl (𝓞 K) (curveAcyclicQuotientData C E N (hN := hN)).lattice)).trans
        (curveInsertionFromLift C E N hN P q0 q1 U u0 u1 L') := by
  let e := TensorProduct.congr (modelDeterminantComparison M P p0 p1 q0 q1)
    (LinearEquiv.refl (𝓞 K) (curveAcyclicQuotientData C E N (hN := hN)).lattice)
  have h1 := curveInsertionFromLift_eq C E N hN M p0 p1 T t0 t1 L
  have h2 := curveInsertionFromLift_eq C E N hN P q0 q1 U u0 u1 L'
  exact (congrArg (fun i => i.trans (modelDeterminantComparison T U t0 t1 u0 u1)) h1).trans
    ((curveInsertionToModel_modelsChange C E N hN M P p0 p1 q0 q1 T U t0 t1 u0 u1).trans
      (congrArg (fun i => e.trans i) h2.symm))

end ArithCoh.DRR.Divisor

/- Exclude only optional theorem-search premise metadata for these large
geometric signatures. The exhaustive audit still checks every declaration. -/
run_cmd do
  Lean.modifyEnv fun env =>
    ["curveInsertionToModel_sourceChange", "curveInsertionToModel_modelsChange",
      "curveInsertionFromLift_modelsChange"].foldl
      (fun env name => Lean.LibrarySuggestions.nameDenyListExt.addEntry env name) env
