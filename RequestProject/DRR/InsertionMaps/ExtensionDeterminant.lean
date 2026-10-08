module

public import RequestProject.DRR.InsertionMaps.ExtensionSequence

/-!
# Integral nonacyclic insertion on independently chosen middle determinants

A genuine compatible finite extension produces the insertion map. The
normalized cone comparison carries that map to any independently chosen
finite projective model of the original middle complex. Full integral H¹
and the extension block remain present, as do the degree-one dual and sign.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct
universe u v

namespace ArithCoh.DRR.InsertionMaps.ExtensionModel
open SerreLambda AcyclicModel

variable {R : Type u} {K : Type v}
  [CommRing R] [Field K] [Algebra R K] [FaithfulSMul R K]
  {A0 A1 B0 B1 C0 C1 : Type u}
  [AddCommGroup A0] [Module R A0] [AddCommGroup A1] [Module R A1]
  [AddCommGroup B0] [Module R B0] [AddCommGroup B1] [Module R B1]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  {dA : A0 →ₗ[R] A1} {dB : B0 →ₗ[R] B1} {dC : C0 →ₗ[R] C1}
  (E : ExactTwoTerm dA dB dC) (M : FiniteProjectiveModel R dA)
  [Module.Projective R (TwoTermH0 dC)]
  (p0 : IntegralDeterminantData R K M.P0) (p1 : IntegralDeterminantData R K M.P1)
  (b0 : IntegralDeterminantData R K (M.P0 × TwoTermH0 dC))
  (c0 : IntegralDeterminantData R K (TwoTermH0 dC))

/-- Delete only the empty degree-one term of the quotient determinant. -/
theorem concentrated_inverse_coordinate (a : (Submodule R K)ˣ) (y : (a : Submodule R K)) :
    (lambdaLatticeEquiv a (zeroDeterminantData (R := R) (K := K)).lattice
      ((concentratedLambdaEquiv a).symm y) : K) = (y : K) := by
  have h := congrArg Subtype.val ((concentratedLambdaEquiv a).apply_symm_apply y)
  exact h

/-- Actual integral insertion for the compatible finite middle complex. -/
def compatibleInsertion :
    (LambdaLine p0.lattice p1.lattice ⊗[R] (c0.lattice : Submodule R K)) ≃ₗ[R]
      LambdaLine b0.lattice p1.lattice :=
  (TensorProduct.congr (LinearEquiv.refl R (LambdaLine p0.lattice p1.lattice))
    (concentratedLambdaEquiv c0.lattice).symm).trans
      (canonicalInsertionMap p0 p1 b0 p1 c0 (zeroDeterminantData (R := R) (K := K))
        (finiteSequence E M))

/-- The actual coordinate formula retains the degree-one dual and graded sign. -/
theorem compatibleInsertion_coordinate
    (x : LambdaLine p0.lattice p1.lattice) (y : (c0.lattice : Submodule R K)) :
    (lambdaLatticeEquiv b0.lattice p1.lattice
      (compatibleInsertion E M p0 p1 b0 c0 (x ⊗ₜ[R] y)) : K) =
    (insertionScalar p0 p1 b0 p1 c0 (zeroDeterminantData (R := R) (K := K))
      (finiteSequence E M) (finiteSequence E M).row0.chooseSection
      (finiteSequence E M).row1.chooseSection * (-1 : K) ^ (p1.rank * c0.rank)) *
      ((lambdaLatticeEquiv p0.lattice p1.lattice x : K) * (y : K)) := by
  unfold compatibleInsertion canonicalInsertionMap
  rw [LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    twoTermInsertionMap_coordinate, concentrated_inverse_coordinate]

variable [Subsingleton (TwoTermH1 dC)] [Module.Finite R (TwoTermH0 dC)]
  (N : FiniteProjectiveModel R dB)
  (q0 : IntegralDeterminantData R K N.P0) (q1 : IntegralDeterminantData R K N.P1)

/-- Integral insertion into the independently chosen original middle model.
The comparison uses the genuine augmentation, not supplied cohomology ranks. -/
def insertionToModel :
    (LambdaLine p0.lattice p1.lattice ⊗[R] (c0.lattice : Submodule R K)) ≃ₗ[R]
      LambdaLine q0.lattice q1.lattice :=
  (compatibleInsertion E M p0 p1 b0 c0).trans
    (modelDeterminantComparison (middleModel E M) N b0 p1 q0 q1)

/-- Every genuine comparison over the original ambient middle gives the
same normalized target transport. -/
theorem insertionToModel_eq_of_comparison
    (f : TwoTermHom (differential E M) N.d) (hf : IsQuasiIso f)
    (H : TwoTermHomotopy (N.toC.comp f) (toMiddle E M)) :
    (compatibleInsertion E M p0 p1 b0 c0).trans
      (twoTermDetTransport b0 p1 q0 q1 f hf) =
        insertionToModel E M p0 p1 b0 c0 N q0 q1 := by
  rw [modelDeterminantComparison_unique (middleModel E M) N b0 p1 q0 q1 f hf H]
  rfl

/-- A change of independently chosen middle model commutes on actual integral
line maps, with all normalized cone and graded signs unchanged. -/
theorem insertionToModel_targetChange (T : FiniteProjectiveModel R dB)
    (s0 : IntegralDeterminantData R K T.P0) (s1 : IntegralDeterminantData R K T.P1) :
    (insertionToModel E M p0 p1 b0 c0 N q0 q1).trans
      (modelDeterminantComparison N T q0 q1 s0 s1) =
        insertionToModel E M p0 p1 b0 c0 T s0 s1 := by
  unfold insertionToModel
  rw [LinearEquiv.trans_assoc,
    modelDeterminantComparison_trans (middleModel E M) N T b0 p1 q0 q1 s0 s1]

end ArithCoh.DRR.InsertionMaps.ExtensionModel
