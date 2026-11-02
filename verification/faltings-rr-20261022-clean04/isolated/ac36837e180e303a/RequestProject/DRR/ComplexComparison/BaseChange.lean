module

public import RequestProject.SerreLambda.IntegralDeterminantComposition
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Scalar extension of the actual S6 integral determinant map

The coordinate chart of an invertible determinant lattice extends to an actual
linear equivalence over a field extension. In these charts the scalar extension
of S6's integral quasi-isomorphism transport is the embedded ordered-cone
determinant, with the graded sign retained. No Picard-class equality or metric
isometry is used to select the scalar or the map.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open scoped TensorProduct
open ArithCoh.SerreLambda

namespace ArithCoh.DRR.ComplexComparison

variable {R K F : Type*} [CommRing R] [Field K] [Field F]
  [Algebra R K] [Algebra K F] [Algebra R F] [IsScalarTower R K F]
  [FaithfulSMul R K]

/-- The retained integral determinant-line coordinate, before extension. -/
def integralCoordinate (I0 I1 : (Submodule R K)ˣ) : LambdaLine I0 I1 →ₗ[R] K :=
  (I0 * I1⁻¹ : (Submodule R K)ˣ).val.subtype.comp (lambdaLatticeEquiv I0 I1).toLinearMap

def embeddedCoordinate (I0 I1 : (Submodule R K)ˣ) : LambdaLine I0 I1 →ₗ[R] F :=
  (IsScalarTower.toAlgHom R K F).toLinearMap.comp (integralCoordinate I0 I1)

/-- The actual scalar-extension coordinate map `z ⊗ x ↦ z σ(coord x)`. -/
def extensionCoordinate (I0 I1 : (Submodule R K)ˣ) :
    F ⊗[R] LambdaLine I0 I1 →ₗ[F] F :=
  TensorProduct.AlgebraTensorModule.lift {
    toFun z := z • embeddedCoordinate (F := F) I0 I1
    map_add' z w := add_smul z w _
    map_smul' z w := (smul_smul z w _).symm }

@[simp] theorem extensionCoordinate_tmul (I0 I1 : (Submodule R K)ˣ)
    (z : F) (x : LambdaLine I0 I1) :
    extensionCoordinate I0 I1 (z ⊗ₜ[R] x) =
      z * algebraMap K F (lambdaLatticeEquiv I0 I1 x : K) := rfl

/-- An invertible integral lattice genuinely yields a one-dimensional extension. -/
theorem extensionCoordinate_surjective (I0 I1 : (Submodule R K)ˣ) :
    Function.Surjective (extensionCoordinate (F := F) I0 I1) := by
  have hn : (I0 * I1⁻¹ : (Submodule R K)ˣ).val ≠ ⊥ := Units.ne_zero _
  have hex : ∃ x : K, x ∈ (I0 * I1⁻¹ : (Submodule R K)ˣ).val ∧ x ≠ 0 := by
    by_contra! h
    apply hn
    apply bot_unique
    intro a ha
    exact h a ha
  obtain ⟨x, hx, hne⟩ := hex
  let v : LambdaLine I0 I1 := (lambdaLatticeEquiv I0 I1).symm ⟨x, hx⟩
  have hv : extensionCoordinate I0 I1 ((1 : F) ⊗ₜ[R] v) = algebraMap K F x := by
    rw [extensionCoordinate_tmul, one_mul]
    dsimp only [v]
    rw [LinearEquiv.apply_symm_apply]
  have hfx : algebraMap K F x ≠ 0 := (map_ne_zero (algebraMap K F)).mpr hne
  intro y
  refine ⟨(y / algebraMap K F x) • ((1 : F) ⊗ₜ[R] v), ?_⟩
  rw [map_smul, hv, smul_eq_mul, div_mul_cancel₀ _ hfx]

theorem extensionCoordinate_bijective (I0 I1 : (Submodule R K)ˣ) :
    Function.Bijective (extensionCoordinate (F := F) I0 I1) := by
  have hd : Module.finrank F (F ⊗[R] LambdaLine I0 I1) = Module.finrank F F := by
    rw [Module.Invertible.finrank_eq_one, Module.finrank_self]
  have hs := extensionCoordinate_surjective (F := F) I0 I1
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hs, hs⟩

/-- An actual equivalence, with the specified coordinate map as its forward map. -/
def extensionCoordinateIso (I0 I1 : (Submodule R K)ˣ) :
    F ⊗[R] LambdaLine I0 I1 ≃ₗ[F] F :=
  LinearEquiv.ofBijective (extensionCoordinate I0 I1) (extensionCoordinate_bijective I0 I1)

@[simp] theorem extensionCoordinateIso_apply (I0 I1 : (Submodule R K)ˣ)
    (x : F ⊗[R] LambdaLine I0 I1) :
    extensionCoordinateIso I0 I1 x = extensionCoordinate I0 I1 x := rfl

section Transport

variable {P0 P1 Q0 Q1 : Type*}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1}
  (p0 : IntegralDeterminantData R K P0) (p1 : IntegralDeterminantData R K P1)
  (q0 : IntegralDeterminantData R K Q0) (q1 : IntegralDeterminantData R K Q1)

/-- This is S6's actual ordered-cone scalar, including its graded correction. -/
def normalizedConeScalar (f : ArithCoh.TwoTermHom dP dQ) (hf : ArithCoh.IsQuasiIso f)
    (s : IntegralConeSection f) : K :=
  (-1 : K) ^ (p1.rank * (q1.rank + 1)) * integralConeScalar p0 p1 q0 q1 f hf s

omit [FaithfulSMul R K] in
theorem normalizedConeScalar_ne_zero (f : ArithCoh.TwoTermHom dP dQ)
    (hf : ArithCoh.IsQuasiIso f) (s : IntegralConeSection f) :
    normalizedConeScalar p0 p1 q0 q1 f hf s ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (integralConeScalar_ne_zero p0 p1 q0 q1 f hf s)

/-- Equality of actual linear maps in the scalar-extension comparison square. -/
theorem extension_transport_square (f : ArithCoh.TwoTermHom dP dQ)
    (hf : ArithCoh.IsQuasiIso f) (s : IntegralConeSection f) :
    (extensionCoordinate (F := F) q0.lattice q1.lattice).comp
        ((integralTwoTermDeterminantTransport p0 p1 q0 q1 f hf s).toLinearMap.baseChange F) =
      (LinearMap.mulLeft F (algebraMap K F (normalizedConeScalar p0 p1 q0 q1 f hf s))).comp
        (extensionCoordinate p0.lattice p1.lattice) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro z x
  simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, extensionCoordinate_tmul,
    LinearMap.mulLeft_apply]
  calc
    _ = z * algebraMap K F (normalizedConeScalar p0 p1 q0 q1 f hf s *
        (lambdaLatticeEquiv p0.lattice p1.lattice x : K)) :=
      congrArg (fun y => z * algebraMap K F y)
        (integralTwoTermDeterminantTransport_coordinate p0 p1 q0 q1 f hf s x)
    _ = _ := by rw [map_mul]; ring

/-- The whole base-changed integral map, conjugated by the proved coordinate equivalences. -/
theorem extension_transport_equiv (f : ArithCoh.TwoTermHom dP dQ)
    (hf : ArithCoh.IsQuasiIso f) (s : IntegralConeSection f) :
    (((extensionCoordinateIso (F := F) p0.lattice p1.lattice).symm.trans
        ((integralTwoTermDeterminantTransport p0 p1 q0 q1 f hf s).baseChange R F _ _)).trans
      (extensionCoordinateIso q0.lattice q1.lattice)) =
      LinearEquiv.smulOfUnit (Units.mk0
        (algebraMap K F (normalizedConeScalar p0 p1 q0 q1 f hf s))
        ((map_ne_zero (algebraMap K F)).mpr
          (normalizedConeScalar_ne_zero p0 p1 q0 q1 f hf s))) := by
  apply LinearEquiv.ext
  intro y
  have h := congrArg
    (fun g => g ((extensionCoordinateIso (F := F) p0.lattice p1.lattice).symm y))
    (extension_transport_square (F := F) p0 p1 q0 q1 f hf s)
  change extensionCoordinate q0.lattice q1.lattice
      (((integralTwoTermDeterminantTransport p0 p1 q0 q1 f hf s).toLinearMap.baseChange F)
        ((extensionCoordinateIso p0.lattice p1.lattice).symm y)) =
    algebraMap K F (normalizedConeScalar p0 p1 q0 q1 f hf s) * y
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at h
  have hc : extensionCoordinate p0.lattice p1.lattice
      ((extensionCoordinateIso (F := F) p0.lattice p1.lattice).symm y) = y :=
    (extensionCoordinateIso p0.lattice p1.lattice).apply_symm_apply y
  rw [hc] at h
  exact h

end Transport

end ArithCoh.DRR.ComplexComparison
