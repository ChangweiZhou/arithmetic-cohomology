module

public import RequestProject.DRR.InsertionMaps.ExtensionLiftComparison
public import RequestProject.DRR.InsertionMaps.TermIsomorphism

/-!
# Auxiliary-lift independence of normalized integral geometric insertion

The constructed integral shear has determinant one in arbitrary supplied
generic frames. Its original ambient augmentation commutes strictly, so S6
uniqueness identifies its normalized transport with the canonical comparison.
The resulting insertion maps are equal, including their degree-one dual and
graded signs. The finite kernel model and projective embedding remain fixed.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct
universe u v
namespace ArithCoh.DRR.InsertionMaps.ExtensionModel.CompatibleLift
open SerreLambda AcyclicModel

variable {R : Type u} {K : Type v}
  [CommRing R] [Field K] [Algebra R K] [FaithfulSMul R K]
  {A0 A1 B0 B1 C0 C1 : Type u}
  [AddCommGroup A0] [Module R A0] [AddCommGroup A1] [Module R A1]
  [AddCommGroup B0] [Module R B0] [AddCommGroup B1] [Module R B1]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  {dA : A0 →ₗ[R] A1} {dB : B0 →ₗ[R] B1} {dC : C0 →ₗ[R] C1}
  {E : ExactTwoTerm dA dB dC} {M : FiniteProjectiveModel R dA}
  [Module.Projective R (TwoTermH0 dC)]
  (L T : CompatibleLift E M)
  (p0 : IntegralDeterminantData R K M.P0) (p1 : IntegralDeterminantData R K M.P1)
  (b0 : IntegralDeterminantData R K (M.P0 × TwoTermH0 dC))
  (c0 : IntegralDeterminantData R K (TwoTermH0 dC))

include p0 c0 in
/-- Determinant-one shear equality in arbitrary actual integral frames. -/
theorem comparison_detTransport :
    twoTermDetTransport b0 p1 b0 p1 (comparison L T) (comparison_isQuasiIso L T) =
      LinearEquiv.refl R (LambdaLine b0.lattice p1.lattice) := by
  let e := upperShear (correction L T)
  have he : T.differential ∘ₗ e.toLinearMap = L.differential :=
    (comparison L T).comm
  exact termIsoDetTransport_identityOne e he b0 p1
    (baseChange_upperShear_det p0 c0 b0 (correction L T))

/-- Actual insertion on the compatible finite middle, retaining the original
canonical row normalization and its degree-one dual/sign. -/
def compatibleInsertion :
    (LambdaLine p0.lattice p1.lattice ⊗[R] (c0.lattice : Submodule R K)) ≃ₗ[R]
      LambdaLine b0.lattice p1.lattice :=
  (TensorProduct.congr (LinearEquiv.refl R (LambdaLine p0.lattice p1.lattice))
    (concentratedLambdaEquiv c0.lattice).symm).trans
      (canonicalInsertionMap p0 p1 b0 p1 c0 (zeroDeterminantData (R := R) (K := K))
        L.finiteSequence)

/-- The row determinant normalization literally agrees for every lift. -/
theorem compatibleInsertion_eq :
    compatibleInsertion L p0 p1 b0 c0 = ExtensionModel.compatibleInsertion E M p0 p1 b0 c0 := rfl

variable [Subsingleton (TwoTermH1 dC)] [Module.Finite R (TwoTermH0 dC)]

include p0 c0 in
/-- The independently normalized S6 comparison of lift models is the identity,
proved from the original augmentation and explicit shear determinant. -/
theorem modelComparison_identity :
    modelDeterminantComparison L.middleModel T.middleModel b0 p1 b0 p1 =
      LinearEquiv.refl R (LambdaLine b0.lattice p1.lattice) := by
  have H : TwoTermHomotopy (T.middleModel.toC.comp (comparison L T)) L.middleModel.toC := by
    change TwoTermHomotopy (T.toMiddle.comp (comparison L T)) L.toMiddle
    rw [comparison_augmentation]
    exact TwoTermHomotopy.refl _
  rw [← modelDeterminantComparison_unique L.middleModel T.middleModel b0 p1 b0 p1
    (comparison L T) (comparison_isQuasiIso L T) H]
  exact comparison_detTransport L T p0 p1 b0 c0

variable (N : FiniteProjectiveModel R dB)
  (q0 : IntegralDeterminantData R K N.P0) (q1 : IntegralDeterminantData R K N.P1)

/-- Transport the insertion from the genuinely augmented compatible model
into an independently chosen original middle model. -/
def insertionToModel :
    (LambdaLine p0.lattice p1.lattice ⊗[R] (c0.lattice : Submodule R K)) ≃ₗ[R]
      LambdaLine q0.lattice q1.lattice :=
  (compatibleInsertion L p0 p1 b0 c0).trans
    (modelDeterminantComparison L.middleModel N b0 p1 q0 q1)

/-- Independence of all actual quotient/block/boundary-correction lift
choices, as an equality of integral determinant-line maps. -/
theorem insertionToModel_independent :
    insertionToModel L p0 p1 b0 c0 N q0 q1 =
      insertionToModel T p0 p1 b0 c0 N q0 q1 := by
  have h := modelDeterminantComparison_trans L.middleModel T.middleModel N b0 p1 b0 p1 q0 q1
  rw [modelComparison_identity L T p0 p1 b0 c0, LinearEquiv.refl_trans] at h
  unfold insertionToModel
  rw [compatibleInsertion_eq, compatibleInsertion_eq, h]

/-- Literal agreement with the previously published construction. -/
theorem insertionToModel_chosen :
    insertionToModel (chosenLift E M) p0 p1 b0 c0 N q0 q1 =
      ExtensionModel.insertionToModel E M p0 p1 b0 c0 N q0 q1 := rfl

/-- Every genuine compatible lift gives the already constructed integral map. -/
theorem insertionToModel_eq_published :
    insertionToModel L p0 p1 b0 c0 N q0 q1 =
      ExtensionModel.insertionToModel E M p0 p1 b0 c0 N q0 q1 := by
  rw [insertionToModel_independent L (chosenLift E M) p0 p1 b0 c0 N q0 q1,
    insertionToModel_chosen]

end ArithCoh.DRR.InsertionMaps.ExtensionModel.CompatibleLift
