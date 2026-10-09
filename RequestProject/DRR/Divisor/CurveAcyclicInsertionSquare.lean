module

public import RequestProject.DRR.Divisor.CurveAcyclicDeterminantCoordinates
public import RequestProject.DRR.InsertionMaps.ConcentratedInsertionSquare

/-! Agreement of the actual product-row insertion with the actual geometric
row determinant, retaining the arbitrary intermediate determinant frame. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open scoped TensorProduct
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

/- Optional premise indexing only; the exhaustive kernel audit includes this declaration. -/
run_cmd do
  Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env
    "curveAcyclicInsertion_productSquare"

namespace ArithCoh.DRR.Divisor
open InsertionMaps SerreLambda AcyclicModel

attribute [local irreducible] IsQuasiIso

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)
  [Subsingleton (HR (baseHom C.f) (twistDown E.ι N) 1)]
  (s : (acyclicInsertionRow E N hN).Section)
  (m : IntegralDeterminantData (𝓞 K) K
    (HR (baseHom C.f) (twistDown E.ι N) 0 ×
      TwoTermH0 (commonCechTruncation C (restrictQuot E.ι N))))

/-- The original finite-product insertion and independently normalized
geometric middle transport recover the actual geometric row determinant. -/
theorem curveAcyclicInsertion_productSquare :
    letI := curveInsertionQuotientH0_projective C E N hN
    ((ExtensionModel.CompatibleLift.compatibleInsertion
      (curveAcyclicCompatibleLift C E N hN s)
      (curveAcyclicKernelData C E N (hN := hN))
      (zeroDeterminantData (R := 𝓞 K) (K := K)) m
      (curveInsertionQuotientData C E N hN)).trans
        (twoTermDetTransport m (zeroDeterminantData (R := 𝓞 K) (K := K))
          (curveAcyclicMiddleData C N (hN := hN))
          (zeroDeterminantData (R := 𝓞 K) (K := K))
          (curveAcyclicMiddleComparison C E N hN s)
          (curveAcyclicMiddleComparison_isQuasiIso C E N hN s))).trans
            (concentratedLambdaEquiv (curveAcyclicMiddleData C N (hN := hN)).lattice) =
    (TensorProduct.congr
      (concentratedLambdaEquiv (curveAcyclicKernelData C E N (hN := hN)).lattice)
      (LinearEquiv.refl (𝓞 K) (curveAcyclicQuotientData C E N (hN := hN)).lattice)).trans
        (curveAcyclicInsertionDeterminant C E N hN) := by
  haveI := curveInsertionQuotientH0_projective C E N hN
  haveI := curveInsertionQuotientH0_finite C E N hN
  haveI := curveInsertionQuotientH1_subsingleton C E N hN
  have hL := locallyRankOne_twistDown E.ι N E.cartier hN
  haveI := curve_HR_finite C (twistDown E.ι N) hL 0
  haveI := curveAcyclicH0_projective C (twistDown E.ι N) hL
  haveI : Subsingleton (TwoTermH1 (commonCechTruncation C (twistDown E.ι N))) :=
    (commonCechTruncationH1 C (twistDown E.ι N) hL).toEquiv.subsingleton
  have h := concentratedInsertion_square (R := 𝓞 K) (K := K)
    (commonCechTruncationH0 C (twistDown E.ι N)).symm
    (acyclicInsertionRow E N hN) (curveInsertionQuotientH0 C E N) s
    (curveAcyclicCompatibleLift C E N hN s)
    (curveAcyclicMiddleComparison C E N hN s)
    (curveAcyclicMiddleComparison_isQuasiIso C E N hN s)
    (curveAcyclicMiddleComparison_f0 C E N hN s)
    (curveAcyclicMiddleComparison_f1 C E N hN s)
    (curveAcyclicKernelData C E N (hN := hN)) m
    (curveAcyclicMiddleData C N (hN := hN))
    (curveAcyclicQuotientData C E N (hN := hN))
  have hr := congrArg (fun r =>
    (TensorProduct.congr
      (concentratedLambdaEquiv (curveAcyclicKernelData C E N (hN := hN)).lattice)
      (LinearEquiv.refl (𝓞 K) (curveAcyclicQuotientData C E N (hN := hN)).lattice)).trans r)
    (curveAcyclicInsertionDeterminant_eq_of_section C E N hN s).symm
  exact h.trans hr

end ArithCoh.DRR.Divisor
