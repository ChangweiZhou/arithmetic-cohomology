module

public import RequestProject.DRR.Divisor.CurveAcyclicMiddleComparison

/-!
# Reduction of the actual nonacyclic insertion to actual geometric H⁰ models

On the full integral H¹-acyclic locus, the published nonacyclic construction
reduces to the genuine geometric row-section lift and concentrated H⁰ models.
All changes are original normalized S6 model comparisons. The final equality
with the older acyclic determinant frontend is a further coordinate theorem.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open scoped TensorProduct
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

namespace ArithCoh.DRR.Divisor
open InsertionMaps SerreLambda AcyclicModel

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)
  [Subsingleton (HR (baseHom C.f) (twistDown E.ι N) 1)]

/-- An equality of actual integral maps reducing arbitrary finite models to
geometric H⁰ models and the actual row-section lift. -/
theorem curveInsertionToModel_acyclicReduction
    (M : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C (twistDown E.ι N)))
    (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
    (p1 : IntegralDeterminantData (𝓞 K) K M.P1)
    (T : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C N))
    (t0 : IntegralDeterminantData (𝓞 K) K T.P0)
    (t1 : IntegralDeterminantData (𝓞 K) K T.P1)
    (s : (acyclicInsertionRow E N hN).Section) :
    curveInsertionToModel C E N hN M p0 p1 T t0 t1 =
    ((TensorProduct.congr
      (modelDeterminantComparison M (curveAcyclicKernelModel C E N hN) p0 p1
        (curveAcyclicKernelData C E N (hN := hN)) (zeroDeterminantData (R := 𝓞 K) (K := K)))
      (LinearEquiv.refl (𝓞 K) (curveAcyclicQuotientData C E N (hN := hN)).lattice)).trans
        (curveInsertionFromLift C E N hN (curveAcyclicKernelModel C E N hN)
          (curveAcyclicKernelData C E N (hN := hN)) (zeroDeterminantData (R := 𝓞 K) (K := K))
          (curveAcyclicTargetModel C E N hN) (curveAcyclicMiddleData C N (hN := hN))
          (zeroDeterminantData (R := 𝓞 K) (K := K))
          (curveAcyclicCompatibleLift C E N hN s))).trans
      (modelDeterminantComparison (curveAcyclicTargetModel C E N hN) T
        (curveAcyclicMiddleData C N (hN := hN)) (zeroDeterminantData (R := 𝓞 K) (K := K)) t0 t1) := by
  let e := TensorProduct.congr
    (modelDeterminantComparison M (curveAcyclicKernelModel C E N hN) p0 p1
      (curveAcyclicKernelData C E N (hN := hN)) (zeroDeterminantData (R := 𝓞 K) (K := K)))
    (LinearEquiv.refl (𝓞 K) (curveAcyclicQuotientData C E N (hN := hN)).lattice)
  have hs := curveInsertionToModel_sourceChange C E N hN M
    (curveAcyclicKernelModel C E N hN) p0 p1
    (curveAcyclicKernelData C E N (hN := hN)) (zeroDeterminantData (R := 𝓞 K) (K := K)) T t0 t1
  have ht := curveInsertionFromLift_targetChange C E N hN
    (curveAcyclicKernelModel C E N hN)
    (curveAcyclicKernelData C E N (hN := hN)) (zeroDeterminantData (R := 𝓞 K) (K := K))
    (curveAcyclicTargetModel C E N hN) (curveAcyclicMiddleData C N (hN := hN))
    (zeroDeterminantData (R := 𝓞 K) (K := K)) (curveAcyclicCompatibleLift C E N hN s) T t0 t1
  exact hs.trans ((congrArg (fun i => e.trans i) ht.symm).trans
    (LinearEquiv.trans_assoc _ _ _).symm)

end ArithCoh.DRR.Divisor

/- Only optional theorem-search premise metadata is excluded for this large
geometric signature. Its actual proof and exhaustive kernel/axiom audit remain. -/
run_cmd do
  Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env
    "curveInsertionToModel_acyclicReduction"
