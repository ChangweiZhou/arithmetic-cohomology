module

public import RequestProject.DRR.Divisor.CurveAcyclicInsertionSquare
public import RequestProject.DRR.Divisor.CurveAcyclicH0Comparison

/-! The actual nonacyclic finite-model insertion agrees with the
independently normalized geometric acyclic insertion on its explicit
full integral H¹-vanishing locus. No equality of line maps is an input. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open scoped TensorProduct
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

/- These large geometric signatures are omitted only from optional
theorem-search premise indexing; the exhaustive kernel audit includes them. -/
run_cmd do
  Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry
    (Lean.LibrarySuggestions.nameDenyListExt.addEntry
      (Lean.LibrarySuggestions.nameDenyListExt.addEntry env
        "curveInsertionFromLift_geometricH0")
      "curveInsertionToModel_geometricH0") "arithmeticInsertion_eq_acyclic"


namespace ArithCoh.DRR.Divisor
open InsertionMaps SerreLambda AcyclicModel

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)
  [Subsingleton (HR (baseHom C.f) (twistDown E.ι N) 1)]

/-- The actual geometric row-section lift, including original S6 middle
normalization, has the independently constructed geometric H⁰ determinant. -/
theorem curveInsertionFromLift_geometricH0
    (s : (acyclicInsertionRow E N hN).Section) :
    (curveInsertionFromLift C E N hN (curveAcyclicKernelModel C E N hN)
      (curveAcyclicKernelData C E N (hN := hN)) (zeroDeterminantData (R := 𝓞 K) (K := K))
      (curveAcyclicTargetModel C E N hN) (curveAcyclicMiddleData C N (hN := hN))
      (zeroDeterminantData (R := 𝓞 K) (K := K))
      (curveAcyclicCompatibleLift C E N hN s)).trans
        (concentratedLambdaEquiv (curveAcyclicMiddleData C N (hN := hN)).lattice) =
    (TensorProduct.congr
      (concentratedLambdaEquiv (curveAcyclicKernelData C E N (hN := hN)).lattice)
      (LinearEquiv.refl (𝓞 K) (curveAcyclicQuotientData C E N (hN := hN)).lattice)).trans
        (curveAcyclicInsertionDeterminant C E N hN) := by
  haveI := curveInsertionQuotientH0_projective C E N hN
  haveI := curveInsertionQuotientH0_finite C E N hN
  haveI := curveInsertionQuotientH1_subsingleton C E N hN
  let m := integralDeterminantData (𝓞 K) K
    ((curveAcyclicKernelModel C E N hN).P0 ×
      TwoTermH0 (commonCechTruncation C (restrictQuot E.ι N)))
  have hn := curveAcyclicMiddleComparison_normalized C E N hN s m
    (zeroDeterminantData (R := 𝓞 K) (K := K))
    (curveAcyclicMiddleData C N (hN := hN)) (zeroDeterminantData (R := 𝓞 K) (K := K))
  have hr := congrArg (fun t =>
    ((ExtensionModel.CompatibleLift.compatibleInsertion
      (curveAcyclicCompatibleLift C E N hN s)
      (curveAcyclicKernelData C E N (hN := hN))
      (zeroDeterminantData (R := 𝓞 K) (K := K)) m
      (curveInsertionQuotientData C E N hN)).trans t).trans
        (concentratedLambdaEquiv (curveAcyclicMiddleData C N (hN := hN)).lattice)) hn.symm
  have hs := curveAcyclicInsertion_productSquare C E N hN s m
  exact hr.trans hs

/-- Agreement in arbitrary independently chosen source/target finite models,
as actual integral line maps rather than Picard-class equalities. -/
theorem curveInsertionToModel_geometricH0
    (M : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C (twistDown E.ι N)))
    (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
    (p1 : IntegralDeterminantData (𝓞 K) K M.P1)
    (T : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C N))
    (t0 : IntegralDeterminantData (𝓞 K) K T.P0)
    (t1 : IntegralDeterminantData (𝓞 K) K T.P1) :
    letI := acyclicInsertionH1_subsingleton E N hN
    (curveInsertionToModel C E N hN M p0 p1 T t0 t1).trans
      (curveModelToH0 C N hN T t0 t1) =
    (TensorProduct.congr
      (curveModelToH0 C (twistDown E.ι N)
        (locallyRankOne_twistDown E.ι N E.cartier hN) M p0 p1)
      (LinearEquiv.refl (𝓞 K) (curveAcyclicQuotientData C E N (hN := hN)).lattice)).trans
        (curveAcyclicInsertionDeterminant C E N hN) := by
  haveI := acyclicInsertionH1_subsingleton E N hN
  haveI := curveAcyclicQuotient_projective C E N hN
  let s := (acyclicInsertionRow E N hN).chooseSection
  let k := modelDeterminantComparison M (curveAcyclicKernelModel C E N hN) p0 p1
    (curveAcyclicKernelData C E N (hN := hN)) (zeroDeterminantData (R := 𝓞 K) (K := K))
  let t := modelDeterminantComparison (curveAcyclicTargetModel C E N hN) T
    (curveAcyclicMiddleData C N (hN := hN)) (zeroDeterminantData (R := 𝓞 K) (K := K)) t0 t1
  let i₀ := curveInsertionFromLift C E N hN (curveAcyclicKernelModel C E N hN)
    (curveAcyclicKernelData C E N (hN := hN)) (zeroDeterminantData (R := 𝓞 K) (K := K))
    (curveAcyclicTargetModel C E N hN) (curveAcyclicMiddleData C N (hN := hN))
    (zeroDeterminantData (R := 𝓞 K) (K := K)) (curveAcyclicCompatibleLift C E N hN s)
  have hk := curveModelToH0_modelChange C (twistDown E.ι N)
    (locallyRankOne_twistDown E.ι N E.cartier hN) M
    (curveAcyclicKernelModel C E N hN) p0 p1
    (curveAcyclicKernelData C E N (hN := hN))
    (zeroDeterminantData (R := 𝓞 K) (K := K))
  have hk₀ := curveAcyclicKernelModel_toH0 C E N hN
  have hs := (congrArg (fun q => k.trans q) hk₀.symm).trans hk
  have ht := (curveModelToH0_modelChange C N hN
    (curveAcyclicTargetModel C E N hN) T
    (curveAcyclicMiddleData C N (hN := hN))
    (zeroDeterminantData (R := 𝓞 K) (K := K)) t0 t1).trans
      (curveAcyclicTargetModel_toH0 C E N hN)
  have h₀ := curveInsertionFromLift_geometricH0 C E N hN s
  have hr := curveInsertionToModel_acyclicReduction C E N hN M p0 p1 T t0 t1 s
  have h := insertionH0_transport_square k t
    (curveInsertionToModel C E N hN M p0 p1 T t0 t1) i₀
    (curveModelToH0 C (twistDown E.ι N)
      (locallyRankOne_twistDown E.ι N E.cartier hN) M p0 p1)
    (concentratedLambdaEquiv (curveAcyclicKernelData C E N (hN := hN)).lattice)
    (curveModelToH0 C N hN T t0 t1)
    (concentratedLambdaEquiv (curveAcyclicMiddleData C N (hN := hN)).lattice)
    (curveAcyclicInsertionDeterminant C E N hN) hr ht h₀ hs
  exact h

end ArithCoh.DRR.Divisor


namespace ArithCoh.DRR.Divisor
open InsertionMaps SerreLambda AcyclicModel

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)
  [Subsingleton (HR (baseHom C.f) (twistDown E.ι N) 1)]

/-- The two independently defined original arithmetic insertion maps agree
on the full integral acyclic locus. This does not assume their agreement. -/
theorem arithmeticInsertion_eq_acyclic :
    arithmeticInsertion C E N hN = arithmeticAcyclicInsertion C E N hN := by
  haveI := acyclicInsertionH1_subsingleton E N hN
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext'
  intro x y
  apply (arithmeticLambdaToH0 C N hN).injective
  have ha := arithmeticAcyclicInsertion_square C E N hN x y
  have h := curveInsertionToModel_geometricH0 C.toProjectiveFlatRelativeCurve E N hN
    (commonCechFiniteModel C.toProjectiveFlatRelativeCurve (twistDown E.ι N)
      (locallyRankOne_twistDown E.ι N E.cartier hN))
    (integralDeterminantData (𝓞 K) K
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve (twistDown E.ι N)
        (locallyRankOne_twistDown E.ι N E.cartier hN)).P0)
    (integralDeterminantData (𝓞 K) K
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve (twistDown E.ι N)
        (locallyRankOne_twistDown E.ι N E.cartier hN)).P1)
    (commonCechFiniteModel C.toProjectiveFlatRelativeCurve N hN)
    (integralDeterminantData (𝓞 K) K
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve N hN).P0)
    (integralDeterminantData (𝓞 K) K
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve N hN).P1)
  have hp := congrArg (fun e => e (x ⊗ₜ[𝓞 K] y)) h
  simpa only [LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply] using hp.trans ha.symm

end ArithCoh.DRR.Divisor
