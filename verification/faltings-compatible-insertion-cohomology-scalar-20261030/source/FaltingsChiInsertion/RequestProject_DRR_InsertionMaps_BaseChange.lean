module

public import RequestProject.DRR.InsertionMaps.TwoTerm
public import FaltingsChiInsertion.RequestProject_DRR_ComplexComparison_BaseChange

/-!
# Scalar extension of the actual integral insertion map

This is the algebraic interface for a later analytic realization. The map on
the tensor determinant line is the scalar extension of the constructed
integral insertion, not a separately chosen complex isomorphism. The source
coordinate includes the graded crossing sign. No Hermitian or Quillen metric
is assumed or inferred here.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.DRR.InsertionMaps
open SerreLambda ComplexComparison

variable {R K F : Type*} [CommRing R] [Field K] [Field F]
  [Algebra R K] [Algebra K F] [Algebra R F] [IsScalarTower R K F] [FaithfulSMul R K]
  {A0 A1 B0 B1 C0 C1 : Type*}
  [AddCommGroup A0] [Module R A0] [AddCommGroup A1] [Module R A1]
  [AddCommGroup B0] [Module R B0] [AddCommGroup B1] [Module R B1]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  {dA : A0 →ₗ[R] A1} {dB : B0 →ₗ[R] B1} {dC : C0 →ₗ[R] C1}
  (a0 : IntegralDeterminantData R K A0) (a1 : IntegralDeterminantData R K A1)
  (b0 : IntegralDeterminantData R K B0) (b1 : IntegralDeterminantData R K B1)
  (c0 : IntegralDeterminantData R K C0) (c1 : IntegralDeterminantData R K C1)
  (E : ExactTwoTerm dA dB dC)

def extensionInsertion (s0 : E.row0.Section) (s1 : E.row1.Section) :
    (F ⊗[R] (LambdaLine a0.lattice a1.lattice ⊗[R] LambdaLine c0.lattice c1.lattice)) ≃ₗ[F]
      F ⊗[R] LambdaLine b0.lattice b1.lattice :=
  TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl F F)
    (twoTermInsertionMap a0 a1 b0 b1 c0 c1 E s0 s1)

def insertionSourceCoordinate :
    F ⊗[R] (LambdaLine a0.lattice a1.lattice ⊗[R] LambdaLine c0.lattice c1.lattice) →ₗ[F] F :=
  (extensionCoordinate (F := F) (a0.lattice * c0.lattice) (a1.lattice * c1.lattice)).comp
    ((gradedTensorLambda a0.lattice a1.lattice c0.lattice c1.lattice
      a1.rank c0.rank).toLinearMap.baseChange F)

@[simp] theorem insertionSourceCoordinate_tmul (z : F)
    (x : LambdaLine a0.lattice a1.lattice) (y : LambdaLine c0.lattice c1.lattice) :
    insertionSourceCoordinate (F := F) a0 a1 c0 c1 (z ⊗ₜ[R] (x ⊗ₜ[R] y)) =
      z * ((-1 : F) ^ (a1.rank * c0.rank) *
        (algebraMap K F (lambdaLatticeEquiv a0.lattice a1.lattice x : K) *
          algebraMap K F (lambdaLatticeEquiv c0.lattice c1.lattice y : K))) := by
  simp only [insertionSourceCoordinate, LinearMap.comp_apply,
    LinearMap.baseChange_tmul, extensionCoordinate_tmul, LinearEquiv.coe_toLinearMap]
  rw [gradedTensorLambda_coordinate a0.lattice a1.lattice c0.lattice c1.lattice
    a1.rank c0.rank x y, map_mul, map_mul, map_pow, map_neg, map_one]

/-- Commuting square of actual scalar-extended integral linear maps, on every
vector of the source. Degree-one inversion and the crossing sign are retained. -/
theorem extensionInsertion_square (s0 : E.row0.Section) (s1 : E.row1.Section) :
    (extensionCoordinate (F := F) b0.lattice b1.lattice).comp
      (extensionInsertion (F := F) a0 a1 b0 b1 c0 c1 E s0 s1).toLinearMap =
      algebraMap K F (insertionScalar a0 a1 b0 b1 c0 c1 E s0 s1) •
        insertionSourceCoordinate (F := F) a0 a1 c0 c1 := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro z w
  simp only [LinearMap.comp_apply, extensionInsertion,
    LinearEquiv.coe_toLinearMap, TensorProduct.AlgebraTensorModule.congr_tmul,
    LinearEquiv.refl_apply, extensionCoordinate_tmul, LinearMap.smul_apply,
    smul_eq_mul, insertionSourceCoordinate, LinearMap.baseChange_tmul]
  have h : (lambdaLatticeEquiv b0.lattice b1.lattice
    (twoTermInsertionMap a0 a1 b0 b1 c0 c1 E s0 s1 w) : K) =
      insertionScalar a0 a1 b0 b1 c0 c1 E s0 s1 *
        (lambdaLatticeEquiv (a0.lattice * c0.lattice) (a1.lattice * c1.lattice)
          (gradedTensorLambda a0.lattice a1.lattice c0.lattice c1.lattice
            a1.rank c0.rank w) : K) := by
    unfold twoTermInsertionMap
    rw [LinearEquiv.trans_apply]
    exact lambdaTransportFromScalar_coordinate (a0.lattice * c0.lattice)
      (a1.lattice * c1.lattice) b0.lattice b1.lattice
      (insertionScalar a0 a1 b0 b1 c0 c1 E s0 s1)
      (insertionScalar_ne_zero a0 a1 b0 b1 c0 c1 E s0 s1)
      (insertionScalar_lattices a0 a1 b0 b1 c0 c1 E s0 s1) _
  change z * algebraMap K F (lambdaLatticeEquiv b0.lattice b1.lattice
    (twoTermInsertionMap a0 a1 b0 b1 c0 c1 E s0 s1 w) : K) =
    algebraMap K F (insertionScalar a0 a1 b0 b1 c0 c1 E s0 s1) *
      (z * algebraMap K F (lambdaLatticeEquiv (a0.lattice * c0.lattice)
        (a1.lattice * c1.lattice) (gradedTensorLambda a0.lattice a1.lattice
          c0.lattice c1.lattice a1.rank c0.rank w) : K))
  rw [h, map_mul]
  ac_rfl

end ArithCoh.DRR.InsertionMaps
