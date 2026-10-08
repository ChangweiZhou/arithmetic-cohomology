module

public import RequestProject.SerreLambda.IntegralTwoTermDeterminantTransport

/-!
# Tensor coherence of integral two-term determinant lines

The coordinate maps are multiplication of invertible lattices and the actual
evaluation identification of the inverse lattice with the dual. The graded
map moves the left degree-one determinant past the right degree-zero
determinant, with sign `(-1)^(m₁ n₀)`. Associativity below is an equality of
integral linear maps, including this sign.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.DRR.InsertionMaps
open SerreLambda

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] [FaithfulSMul R K]

def latticeCongr {I J : Submodule R K} (h : I = J) : I ≃ₗ[R] J where
  toFun x := ⟨x, h ▸ x.2⟩
  invFun x := ⟨x, h.symm ▸ x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def lambdaLineCongr {I0 I1 J0 J1 : (Submodule R K)ˣ}
    (h0 : I0 = J0) (h1 : I1 = J1) : LambdaLine I0 I1 ≃ₗ[R] LambdaLine J0 J1 := by
  subst J0 J1
  exact LinearEquiv.refl R _

@[simp] theorem lambdaLineCongr_coordinate {I0 I1 J0 J1 : (Submodule R K)ˣ}
    (h0 : I0 = J0) (h1 : I1 = J1) (x : LambdaLine I0 I1) :
    (lambdaLatticeEquiv J0 J1 (lambdaLineCongr h0 h1 x) : K) =
      (lambdaLatticeEquiv I0 I1 x : K) := by
  subst J0 J1
  rfl

omit [FaithfulSMul R K] in
theorem tensorLambda_latticeEquality (I0 I1 J0 J1 : (Submodule R K)ˣ) :
    (I0 * I1⁻¹) * (J0 * J1⁻¹) = (I0 * J0) * (I1 * J1)⁻¹ := by
  rw [mul_inv_rev]
  simp only [mul_assoc]
  rw [mul_left_comm I1⁻¹ J0 J1⁻¹, mul_comm I1⁻¹ J1⁻¹]

def tensorLambdaCoordinates (I0 I1 J0 J1 : (Submodule R K)ˣ) :
    (LambdaLine I0 I1 ⊗[R] LambdaLine J0 J1) ≃ₗ[R]
      ((I0 * J0) * (I1 * J1)⁻¹ : (Submodule R K)ˣ) :=
  (TensorProduct.congr (lambdaLatticeEquiv I0 I1) (lambdaLatticeEquiv J0 J1)).trans
    ((Submodule.tensorEquivMul (I0 * I1⁻¹) (J0 * J1⁻¹)).trans
      (latticeCongr (congrArg Units.val (tensorLambda_latticeEquality I0 I1 J0 J1))))

@[simp] theorem tensorLambdaCoordinates_tmul (I0 I1 J0 J1 : (Submodule R K)ˣ)
    (x : LambdaLine I0 I1) (y : LambdaLine J0 J1) :
    (tensorLambdaCoordinates I0 I1 J0 J1 (x ⊗ₜ[R] y) : K) =
      (lambdaLatticeEquiv I0 I1 x : K) * (lambdaLatticeEquiv J0 J1 y : K) := by
  rfl

def tensorLambda (I0 I1 J0 J1 : (Submodule R K)ˣ) :
    (LambdaLine I0 I1 ⊗[R] LambdaLine J0 J1) ≃ₗ[R]
      LambdaLine (I0 * J0) (I1 * J1) :=
  (tensorLambdaCoordinates I0 I1 J0 J1).trans
    (lambdaLatticeEquiv (I0 * J0) (I1 * J1)).symm

@[simp] theorem tensorLambda_coordinate (I0 I1 J0 J1 : (Submodule R K)ˣ)
    (x : LambdaLine I0 I1) (y : LambdaLine J0 J1) :
    (lambdaLatticeEquiv (I0 * J0) (I1 * J1)
      (tensorLambda I0 I1 J0 J1 (x ⊗ₜ[R] y)) : K) =
      (lambdaLatticeEquiv I0 I1 x : K) * (lambdaLatticeEquiv J0 J1 y : K) := by
  change (lambdaLatticeEquiv (I0 * J0) (I1 * J1)
    ((lambdaLatticeEquiv (I0 * J0) (I1 * J1)).symm _) : K) = _
  rw [LinearEquiv.apply_symm_apply]
  exact tensorLambdaCoordinates_tmul I0 I1 J0 J1 x y

/-- The sign is an integral unit. -/
def gradedTensorLambda (I0 I1 J0 J1 : (Submodule R K)ˣ) (m1 n0 : ℕ) :
    (LambdaLine I0 I1 ⊗[R] LambdaLine J0 J1) ≃ₗ[R]
      LambdaLine (I0 * J0) (I1 * J1) :=
  (tensorLambda I0 I1 J0 J1).trans
    (LinearEquiv.smulOfUnit ((-1 : Rˣ) ^ (m1 * n0)))

@[simp] theorem gradedTensorLambda_coordinate (I0 I1 J0 J1 : (Submodule R K)ˣ)
    (m1 n0 : ℕ) (x : LambdaLine I0 I1) (y : LambdaLine J0 J1) :
    (lambdaLatticeEquiv (I0 * J0) (I1 * J1)
      (gradedTensorLambda I0 I1 J0 J1 m1 n0 (x ⊗ₜ[R] y)) : K) =
      (-1 : K) ^ (m1 * n0) *
        ((lambdaLatticeEquiv I0 I1 x : K) * (lambdaLatticeEquiv J0 J1 y : K)) := by
  change (lambdaLatticeEquiv (I0 * J0) (I1 * J1)
    (((-1 : R) ^ (m1 * n0)) • (tensorLambda I0 I1 J0 J1 (x ⊗ₜ[R] y))) : K) = _
  rw [map_smul]
  change ((-1 : R) ^ (m1 * n0)) •
    (lambdaLatticeEquiv (I0 * J0) (I1 * J1)
      (tensorLambda I0 I1 J0 J1 (x ⊗ₜ[R] y)) : K) = _
  rw [Algebra.smul_def, map_pow, map_neg, map_one, tensorLambda_coordinate]

omit [FaithfulSMul R K] in
theorem gradedSign_assoc (a1 b0 b1 c0 : ℕ) (x y z : K) :
    (-1 : K) ^ ((a1 + b1) * c0) * ((-1 : K) ^ (a1 * b0) * (x * y) * z) =
      (-1 : K) ^ (a1 * (b0 + c0)) * (x * ((-1 : K) ^ (b1 * c0) * (y * z))) := by
  rw [Nat.add_mul, Nat.mul_add, pow_add, pow_add]
  ring

def leftTensorAssoc (I0 I1 J0 J1 K0 K1 : (Submodule R K)ˣ) (a1 b0 b1 c0 : ℕ) :
    ((LambdaLine I0 I1 ⊗[R] LambdaLine J0 J1) ⊗[R] LambdaLine K0 K1) ≃ₗ[R]
      LambdaLine (I0 * (J0 * K0)) (I1 * (J1 * K1)) :=
  ((TensorProduct.congr (gradedTensorLambda I0 I1 J0 J1 a1 b0)
    (LinearEquiv.refl R (LambdaLine K0 K1))).trans
      (gradedTensorLambda (I0 * J0) (I1 * J1) K0 K1 (a1 + b1) c0)).trans
        (lambdaLineCongr (mul_assoc I0 J0 K0) (mul_assoc I1 J1 K1))

def rightTensorAssoc (I0 I1 J0 J1 K0 K1 : (Submodule R K)ˣ) (a1 b0 b1 c0 : ℕ) :
    ((LambdaLine I0 I1 ⊗[R] LambdaLine J0 J1) ⊗[R] LambdaLine K0 K1) ≃ₗ[R]
      LambdaLine (I0 * (J0 * K0)) (I1 * (J1 * K1)) :=
  (TensorProduct.assoc R (LambdaLine I0 I1) (LambdaLine J0 J1) (LambdaLine K0 K1)).trans
    ((TensorProduct.congr (LinearEquiv.refl R (LambdaLine I0 I1))
      (gradedTensorLambda J0 J1 K0 K1 b1 c0)).trans
        (gradedTensorLambda I0 I1 (J0 * K0) (J1 * K1) a1 (b0 + c0)))

theorem leftTensorAssoc_coordinate (I0 I1 J0 J1 K0 K1 : (Submodule R K)ˣ)
    (a1 b0 b1 c0 : ℕ) (x : LambdaLine I0 I1) (y : LambdaLine J0 J1)
    (z : LambdaLine K0 K1) :
    (lambdaLatticeEquiv (I0 * (J0 * K0)) (I1 * (J1 * K1))
      (leftTensorAssoc I0 I1 J0 J1 K0 K1 a1 b0 b1 c0 (x ⊗ₜ[R] y ⊗ₜ[R] z)) : K) =
    (-1 : K) ^ ((a1 + b1) * c0) *
      ((-1 : K) ^ (a1 * b0) *
        ((lambdaLatticeEquiv I0 I1 x : K) * (lambdaLatticeEquiv J0 J1 y : K)) *
          (lambdaLatticeEquiv K0 K1 z : K)) := by
  let u := gradedTensorLambda I0 I1 J0 J1 a1 b0 (x ⊗ₜ[R] y)
  let v := gradedTensorLambda (I0 * J0) (I1 * J1) K0 K1 (a1 + b1) c0 (u ⊗ₜ[R] z)
  calc
    _ = (lambdaLatticeEquiv ((I0 * J0) * K0) ((I1 * J1) * K1) v : K) :=
      lambdaLineCongr_coordinate (mul_assoc I0 J0 K0) (mul_assoc I1 J1 K1) v
    _ = (-1 : K) ^ ((a1 + b1) * c0) *
      ((lambdaLatticeEquiv (I0 * J0) (I1 * J1) u : K) *
        (lambdaLatticeEquiv K0 K1 z : K)) :=
      gradedTensorLambda_coordinate (I0 * J0) (I1 * J1) K0 K1 (a1 + b1) c0 u z
    _ = _ := congrArg (fun w : K => (-1 : K) ^ ((a1 + b1) * c0) *
      (w * (lambdaLatticeEquiv K0 K1 z : K)))
        (gradedTensorLambda_coordinate I0 I1 J0 J1 a1 b0 x y)

theorem rightTensorAssoc_coordinate (I0 I1 J0 J1 K0 K1 : (Submodule R K)ˣ)
    (a1 b0 b1 c0 : ℕ) (x : LambdaLine I0 I1) (y : LambdaLine J0 J1)
    (z : LambdaLine K0 K1) :
    (lambdaLatticeEquiv (I0 * (J0 * K0)) (I1 * (J1 * K1))
      (rightTensorAssoc I0 I1 J0 J1 K0 K1 a1 b0 b1 c0 (x ⊗ₜ[R] y ⊗ₜ[R] z)) : K) =
    (-1 : K) ^ (a1 * (b0 + c0)) *
      ((lambdaLatticeEquiv I0 I1 x : K) * ((-1 : K) ^ (b1 * c0) *
        ((lambdaLatticeEquiv J0 J1 y : K) * (lambdaLatticeEquiv K0 K1 z : K)))) := by
  simp only [rightTensorAssoc, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, TensorProduct.assoc_tmul, gradedTensorLambda_coordinate]

/-- Reassociating three tensor factors preserves the actual integral map.
The exponent identity is proved; no sign convention is hidden in a class. -/
theorem gradedTensorLambda_assoc (I0 I1 J0 J1 K0 K1 : (Submodule R K)ˣ)
    (a1 b0 b1 c0 : ℕ) :
    ((TensorProduct.congr (gradedTensorLambda I0 I1 J0 J1 a1 b0)
        (LinearEquiv.refl R (LambdaLine K0 K1))).trans
      (gradedTensorLambda (I0 * J0) (I1 * J1) K0 K1 (a1 + b1) c0)).trans
        (lambdaLineCongr (mul_assoc I0 J0 K0) (mul_assoc I1 J1 K1)) =
    (TensorProduct.assoc R (LambdaLine I0 I1) (LambdaLine J0 J1) (LambdaLine K0 K1)).trans
      ((TensorProduct.congr (LinearEquiv.refl R (LambdaLine I0 I1))
        (gradedTensorLambda J0 J1 K0 K1 b1 c0)).trans
          (gradedTensorLambda I0 I1 (J0 * K0) (J1 * K1) a1 (b0 + c0))) := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext_threefold (M := LambdaLine I0 I1)
    (N := LambdaLine J0 J1) (P := LambdaLine K0 K1)
  intro x y z
  apply (lambdaLatticeEquiv (I0 * (J0 * K0)) (I1 * (J1 * K1))).injective
  apply Subtype.ext
  change (lambdaLatticeEquiv (I0 * (J0 * K0)) (I1 * (J1 * K1))
    (leftTensorAssoc I0 I1 J0 J1 K0 K1 a1 b0 b1 c0 (x ⊗ₜ[R] y ⊗ₜ[R] z)) : K) =
    (lambdaLatticeEquiv (I0 * (J0 * K0)) (I1 * (J1 * K1))
      (rightTensorAssoc I0 I1 J0 J1 K0 K1 a1 b0 b1 c0 (x ⊗ₜ[R] y ⊗ₜ[R] z)) : K)
  rw [leftTensorAssoc_coordinate, rightTensorAssoc_coordinate]
  exact gradedSign_assoc a1 b0 b1 c0 _ _ _

end ArithCoh.DRR.InsertionMaps
