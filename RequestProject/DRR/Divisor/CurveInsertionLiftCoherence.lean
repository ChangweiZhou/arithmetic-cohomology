module

public import RequestProject.DRR.Divisor.CurveInsertionMaps
public import RequestProject.DRR.InsertionMaps.ExtensionLiftDeterminant

/-!
# Auxiliary-lift independence on genuine geometric divisor insertion

Apply the constructed lift comparison to the actual common Čech sequence
of a projective flat arithmetic curve and a finite-flat Cartier divisor.
The quotient finiteness/projectivity and H¹ vanishing are geometric outputs.
No vanishing of the kernel or middle H¹ is imposed. The kernel model and
embedding are fixed; this is not a global Mumford or metric comparison.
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
  (M : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C (twistDown E.ι N)))
  (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
  (p1 : IntegralDeterminantData (𝓞 K) K M.P1)
  (T : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C N))
  (t0 : IntegralDeterminantData (𝓞 K) K T.P0)
  (t1 : IntegralDeterminantData (𝓞 K) K T.P1)
  (L : ExtensionModel.CompatibleLift (curveInsertionExact C E N hN) M)

/-- Actual geometric insertion using any supplied raw compatible lifts.
The geometric producer proves every quotient-model requirement. -/
def curveInsertionFromLift :
    (LambdaLine p0.lattice p1.lattice ⊗[𝓞 K]
      (curveAcyclicQuotientData C E N (hN := hN)).lattice) ≃ₗ[𝓞 K]
        LambdaLine t0.lattice t1.lattice := by
  haveI := curveInsertionQuotientH0_projective C E N hN
  haveI := curveInsertionQuotientH0_finite C E N hN
  haveI := curveInsertionQuotientH1_subsingleton C E N hN
  exact ExtensionModel.CompatibleLift.insertionToModel L p0 p1
    (integralDeterminantData (𝓞 K) K
      (M.P0 × TwoTermH0 (commonCechTruncation C (restrictQuot E.ι N))))
    (curveInsertionQuotientData C E N hN) T t0 t1

/-- Every actual geometric lift choice yields the original integral insertion
map, including the original quotient lattice and normalized S6 transport. -/
theorem curveInsertionFromLift_eq :
    curveInsertionFromLift C E N hN M p0 p1 T t0 t1 L =
      curveInsertionToModel C E N hN M p0 p1 T t0 t1 := by
  haveI := curveInsertionQuotientH0_projective C E N hN
  haveI := curveInsertionQuotientH0_finite C E N hN
  haveI := curveInsertionQuotientH1_subsingleton C E N hN
  exact ExtensionModel.CompatibleLift.insertionToModel_eq_published L p0 p1
    (integralDeterminantData (𝓞 K) K
      (M.P0 × TwoTermH0 (commonCechTruncation C (restrictQuot E.ι N))))
    (curveInsertionQuotientData C E N hN) T t0 t1

/-- Simultaneous lift change and independent target-model change commute. -/
theorem curveInsertionFromLift_targetChange
    (U : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C N))
    (u0 : IntegralDeterminantData (𝓞 K) K U.P0)
    (u1 : IntegralDeterminantData (𝓞 K) K U.P1) :
    (curveInsertionFromLift C E N hN M p0 p1 T t0 t1 L).trans
      (modelDeterminantComparison T U t0 t1 u0 u1) =
        curveInsertionToModel C E N hN M p0 p1 U u0 u1 := by
  rw [curveInsertionFromLift_eq]
  exact curveInsertionToModel_targetChange C E N hN M p0 p1 T U t0 t1 u0 u1

end ArithCoh.DRR.Divisor

namespace ArithCoh.DRR.Divisor
open InsertionMaps SerreLambda

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

/-- The same choice-independent map is the independently defined arithmetic
S6 insertion on its original finite models and determinant lattices. -/
theorem arithmeticInsertion_eq_of_lift
    (L : ExtensionModel.CompatibleLift
      (curveInsertionExact C.toProjectiveFlatRelativeCurve E N hN)
      (commonCechFiniteModel C.toProjectiveFlatRelativeCurve (twistDown E.ι N)
        (locallyRankOne_twistDown E.ι N E.cartier hN))) :
    curveInsertionFromLift C.toProjectiveFlatRelativeCurve E N hN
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
        (commonCechFiniteModel C.toProjectiveFlatRelativeCurve N hN).P1) L =
      arithmeticInsertion C E N hN :=
  curveInsertionFromLift_eq C.toProjectiveFlatRelativeCurve E N hN _ _ _ _ _ _ L

end ArithCoh.DRR.Divisor

/- The optional premise-index exporter expands these geometric signatures
past its fixed heartbeat budget. Exclude only their theorem-search metadata;
all three proofs still undergo the normal kernel check and exhaustive audit.
This is Lean's documented LibrarySuggestions deny-list interface. -/
run_cmd do
  Lean.modifyEnv fun env =>
    ["curveInsertionFromLift_eq", "curveInsertionFromLift_targetChange",
      "arithmeticInsertion_eq_of_lift"].foldl
      (fun env name => Lean.LibrarySuggestions.nameDenyListExt.addEntry env name) env
