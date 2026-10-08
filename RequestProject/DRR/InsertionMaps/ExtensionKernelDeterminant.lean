module

public import RequestProject.DRR.InsertionMaps.ExtensionKernelCoordinates
public import RequestProject.DRR.InsertionMaps.ExtensionLiftDeterminant

/-!
# Independence of the actual finite kernel model in integral insertion

The actual constructed extension comparison and its actual integral cone
factorization imply a commuting determinant-line square. All original row
scalars, degree-one duals, cone normalizations and quotient exchange signs
are retained. S6 uniqueness then identifies both sides with the independently
normalized model comparisons over the original ambient complexes.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct
universe u v
namespace ArithCoh.DRR.InsertionMaps.ExtensionModel.KernelComparison
open SerreLambda AcyclicModel

section Coordinate
variable {R K U0 U1 V0 V1 : Type*}
  [CommRing R] [Field K] [Algebra R K] [FaithfulSMul R K]
  [AddCommGroup U0] [Module R U0] [AddCommGroup U1] [Module R U1]
  [AddCommGroup V0] [Module R V0] [AddCommGroup V1] [Module R V1]
  {dU : U0 →ₗ[R] U1} {dV : V0 →ₗ[R] V1} [Module.Projective R V1]

/-- Evaluate the section-free map using any actual integral cone section. -/
theorem transport_coordinate (f : TwoTermHom dU dV) (hf : IsQuasiIso f)
    (p0 : IntegralDeterminantData R K U0) (p1 : IntegralDeterminantData R K U1)
    (q0 : IntegralDeterminantData R K V0) (q1 : IntegralDeterminantData R K V1)
    (s : IntegralConeSection f) (x : LambdaLine p0.lattice p1.lattice) :
    (lambdaLatticeEquiv q0.lattice q1.lattice
      (twoTermDetTransport p0 p1 q0 q1 f hf x) : K) =
    ((-1 : K) ^ (p1.rank * (q1.rank + 1)) * integralConeScalar p0 p1 q0 q1 f hf s) *
      (lambdaLatticeEquiv p0.lattice p1.lattice x : K) := by
  unfold twoTermDetTransport
  rw [integralTwoTermDeterminantTransport_section_independent p0 p1 q0 q1 f hf s]
  exact integralTwoTermDeterminantTransport_coordinate p0 p1 q0 q1 f hf s x

end Coordinate

variable {R : Type u} {K : Type v}
  [CommRing R] [Field K] [Algebra R K] [FaithfulSMul R K]
  {A0 A1 B0 B1 C0 C1 : Type u}
  [AddCommGroup A0] [Module R A0] [AddCommGroup A1] [Module R A1]
  [AddCommGroup B0] [Module R B0] [AddCommGroup B1] [Module R B1]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  {dA : A0 →ₗ[R] A1} {dB : B0 →ₗ[R] B1} {dC : C0 →ₗ[R] C1}
  {E : ExactTwoTerm dA dB dC} {M P : FiniteProjectiveModel R dA}
  [Module.Projective R (TwoTermH0 dC)] [Subsingleton (TwoTermH1 dC)]
  (L : CompatibleLift E M) (T : CompatibleLift E P)
  (f : TwoTermHom M.d P.d) (H : TwoTermHomotopy (P.toC.comp f) M.toC)
  (hf : IsQuasiIso f)
  (p0 : IntegralDeterminantData R K M.P0) (p1 : IntegralDeterminantData R K M.P1)
  (q0 : IntegralDeterminantData R K P.P0) (q1 : IntegralDeterminantData R K P.P1)
  (b0 : IntegralDeterminantData R K (M.P0 × TwoTermH0 dC))
  (b0' : IntegralDeterminantData R K (P.P0 × TwoTermH0 dC))
  (c0 : IntegralDeterminantData R K (TwoTermH0 dC))

/-- Compute insertion in arbitrary middle frames using the actual product
row. The degree-one row is unchanged and contributes exactly one. -/
theorem compatibleInsertion_coordinate_product
    (x : LambdaLine p0.lattice p1.lattice) (y : (c0.lattice : Submodule R K)) :
    (lambdaLatticeEquiv b0.lattice p1.lattice
      (CompatibleLift.compatibleInsertion L p0 p1 b0 c0 (x ⊗ₜ[R] y)) : K) =
    (rowScalar p0 b0 c0 (finiteRow0 (dC := dC) M) (productSection M) *
      (-1 : K) ^ (p1.rank * c0.rank)) *
        ((lambdaLatticeEquiv p0.lattice p1.lattice x : K) * (y : K)) := by
  rw [CompatibleLift.compatibleInsertion_eq,compatibleInsertion_coordinate]
  unfold insertionScalar
  dsimp only [finiteSequence]
  rw [rowScalar_section_independent p0 b0 c0 (finiteRow0 (dC := dC) M)
    (productSection M) (finiteRow0 (dC := dC) M).chooseSection,
    rowScalar_section_independent p1 p1 (zeroDeterminantData (R := R) (K := K))
      (finiteRow1 M) (emptySection M) (finiteRow1 M).chooseSection,
    emptyRowScalar_one,inv_one,mul_one]

/-- Naturality under the constructed integral comparison, with every
row scalar and both block-exchange signs actually computed. -/
theorem insertion_transport_square :
    (CompatibleLift.compatibleInsertion L p0 p1 b0 c0).trans
      (twoTermDetTransport b0 p1 b0' q1 (comparison L T f H)
        (comparison_isQuasiIso L T f H)) =
    (TensorProduct.congr (twoTermDetTransport p0 p1 q0 q1 f hf)
      (LinearEquiv.refl R (c0.lattice : Submodule R K))).trans
        (CompatibleLift.compatibleInsertion T q0 q1 b0' c0) := by
  let s := chooseIntegralConeSection f hf
  let sg := coneSection L T f H s
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext'
  intro x y
  apply (lambdaLatticeEquiv b0'.lattice q1.lattice).injective
  apply Subtype.ext
  simp only [LinearEquiv.coe_toLinearMap,LinearEquiv.trans_apply,
    TensorProduct.congr_tmul,LinearEquiv.refl_apply]
  rw [transport_coordinate (comparison L T f H) (comparison_isQuasiIso L T f H)
      b0 p1 b0' q1 sg,
    compatibleInsertion_coordinate_product L p0 p1 b0 c0,
    compatibleInsertion_coordinate_product T q0 q1 b0' c0,
    transport_coordinate f hf p0 p1 q0 q1 s]
  have hc := cone_scalar_rows L T f H hf s p0 p1 q0 q1 b0 b0' c0
  have hs : (-1 : K) ^ (p1.rank * c0.rank) * (-1 : K) ^ (p1.rank * c0.rank) = 1 := by
    rw [← mul_pow]
    simp
  calc
    _ = ((-1 : K) ^ (p1.rank * (q1.rank + 1)) *
      (integralConeScalar b0 p1 b0' q1 (comparison L T f H)
        (comparison_isQuasiIso L T f H) sg *
        rowScalar p0 b0 c0 (finiteRow0 (dC := dC) M) (productSection M))) *
      ((-1 : K) ^ (p1.rank * c0.rank) *
        (lambdaLatticeEquiv p0.lattice p1.lattice x : K) * (y : K)) := by ring
    _ = _ := by
      rw [hc]
      rw [Nat.mul_comm c0.rank q1.rank]
      calc
        _ = ((-1 : K) ^ (p1.rank * c0.rank) * (-1 : K) ^ (p1.rank * c0.rank)) *
          ((rowScalar q0 b0' c0 (finiteRow0 (dC := dC) P) (productSection P) *
            (-1 : K) ^ (q1.rank * c0.rank)) *
            ((((-1 : K) ^ (p1.rank * (q1.rank + 1)) *
              integralConeScalar p0 p1 q0 q1 f hf s) *
              (lambdaLatticeEquiv p0.lattice p1.lattice x : K)) * (y : K))) := by ring
        _ = _ := by rw [hs,one_mul]

variable [Module.Finite R (TwoTermH0 dC)]

/-- The extension determinant comparison is the independently normalized
S6 map, because its original ambient augmentation homotopy was constructed. -/
theorem extensionComparison_normalized :
    twoTermDetTransport b0 p1 b0' q1 (comparison L T f H)
      (comparison_isQuasiIso L T f H) =
    modelDeterminantComparison L.middleModel T.middleModel b0 p1 b0' q1 :=
  modelDeterminantComparison_unique L.middleModel T.middleModel b0 p1 b0' q1
    (comparison L T f H) (comparison_isQuasiIso L T f H) (augmentationHomotopy L T f H)

/-- Arbitrary finite kernel models give a commuting integral insertion
square through the original S4/S6 comparisons, with arbitrary generic frames. -/
theorem insertion_modelChange :
    (CompatibleLift.compatibleInsertion L p0 p1 b0 c0).trans
      (modelDeterminantComparison L.middleModel T.middleModel b0 p1 b0' q1) =
    (TensorProduct.congr (modelDeterminantComparison M P p0 p1 q0 q1)
      (LinearEquiv.refl R (c0.lattice : Submodule R K))).trans
        (CompatibleLift.compatibleInsertion T q0 q1 b0' c0) := by
  have h := insertion_transport_square L T (projectiveModel_comparison M P)
    (projectiveModel_comparison_spec M P).some (projectiveModel_comparison_isQuasiIso M P)
    p0 p1 q0 q1 b0 b0' c0
  rw [extensionComparison_normalized] at h
  exact h

variable (N : FiniteProjectiveModel R dB)
  (n0 : IntegralDeterminantData R K N.P0) (n1 : IntegralDeterminantData R K N.P1)

/-- Full source-model independence of the insertion into an independently
chosen original middle model. Kernel and middle integral H¹ are retained. -/
theorem insertionToModel_sourceChange :
    CompatibleLift.insertionToModel L p0 p1 b0 c0 N n0 n1 =
    (TensorProduct.congr (modelDeterminantComparison M P p0 p1 q0 q1)
      (LinearEquiv.refl R (c0.lattice : Submodule R K))).trans
        (CompatibleLift.insertionToModel T q0 q1 b0' c0 N n0 n1) := by
  unfold CompatibleLift.insertionToModel
  rw [← modelDeterminantComparison_trans L.middleModel T.middleModel N b0 p1 b0' q1 n0 n1,
    ← LinearEquiv.trans_assoc,insertion_modelChange,LinearEquiv.trans_assoc]

/-- Literal source-model independence for the previously published maps. -/
theorem publishedInsertion_sourceChange :
    insertionToModel E M p0 p1 b0 c0 N n0 n1 =
    (TensorProduct.congr (modelDeterminantComparison M P p0 p1 q0 q1)
      (LinearEquiv.refl R (c0.lattice : Submodule R K))).trans
        (insertionToModel E P q0 q1 b0' c0 N n0 n1) := by
  exact insertionToModel_sourceChange (chosenLift E M) (chosenLift E P)
    p0 p1 q0 q1 b0 b0' c0 N n0 n1

end ArithCoh.DRR.InsertionMaps.ExtensionModel.KernelComparison
