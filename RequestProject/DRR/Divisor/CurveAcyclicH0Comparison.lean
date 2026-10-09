module

public import RequestProject.DRR.Divisor.CurveAcyclicReduction

/-! On the constructed geometric H⁰ models, the original normalized
model-to-H⁰ map deletes precisely the empty degree-one determinant. -/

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

/-- The original comparison on the actual geometric kernel model has no
residual scalar: its two models and determinant data are identical. -/
theorem curveAcyclicKernelModel_toH0 :
    curveModelToH0 C (twistDown E.ι N)
      (locallyRankOne_twistDown E.ι N E.cartier hN)
      (curveAcyclicKernelModel C E N hN)
      (curveAcyclicKernelData C E N (hN := hN))
      (zeroDeterminantData (R := 𝓞 K) (K := K)) =
    concentratedLambdaEquiv (curveAcyclicKernelData C E N (hN := hN)).lattice := by
  change (modelDeterminantComparison
    (curveAcyclicKernelModel C E N hN) (curveAcyclicKernelModel C E N hN)
    (curveAcyclicKernelData C E N (hN := hN)) (zeroDeterminantData (R := 𝓞 K) (K := K))
    (curveAcyclicKernelData C E N (hN := hN)) (zeroDeterminantData (R := 𝓞 K) (K := K))).trans
      (concentratedLambdaEquiv (curveAcyclicKernelData C E N (hN := hN)).lattice) = _
  rw [modelDeterminantComparison_refl, LinearEquiv.refl_trans]

/-- The same statement holds for the actual geometric middle model; its
full integral H¹ vanishing is supplied by the genuine insertion LES. -/
theorem curveAcyclicTargetModel_toH0 :
    letI := acyclicInsertionH1_subsingleton E N hN
    curveModelToH0 C N hN (curveAcyclicTargetModel C E N hN)
      (curveAcyclicMiddleData C N (hN := hN))
      (zeroDeterminantData (R := 𝓞 K) (K := K)) =
    concentratedLambdaEquiv (curveAcyclicMiddleData C N (hN := hN)).lattice := by
  haveI := acyclicInsertionH1_subsingleton E N hN
  change (modelDeterminantComparison
    (curveAcyclicTargetModel C E N hN) (curveAcyclicTargetModel C E N hN)
    (curveAcyclicMiddleData C N (hN := hN)) (zeroDeterminantData (R := 𝓞 K) (K := K))
    (curveAcyclicMiddleData C N (hN := hN)) (zeroDeterminantData (R := 𝓞 K) (K := K))).trans
      (concentratedLambdaEquiv (curveAcyclicMiddleData C N (hN := hN)).lattice) = _
  rw [modelDeterminantComparison_refl, LinearEquiv.refl_trans]

end ArithCoh.DRR.Divisor
