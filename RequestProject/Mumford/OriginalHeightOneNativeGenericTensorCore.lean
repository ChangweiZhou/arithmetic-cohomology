module

public import RequestProject.Mumford.OriginalHeightOneNativeFieldAlgebraCore
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! Native height-one generic tensor transport for an arbitrary original module.
Verification status is recorded by source-bound receipts. This is a conditional
source candidate; no actual H0, reference-lattice or descent attachment is asserted. -/
@[expose] public section
noncomputable section
open NumberField
open scoped TensorProduct
namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

local instance originalNativeGenericTensorPrime : v.asIdeal.IsPrime := v.isPrime

local notation "Rv" => Localization.AtPrime v.asIdeal
local notation "Fv" => FractionRing (Localization.AtPrime v.asIdeal)

local instance originalNativeGenericTensorSourceAlgebra : Algebra Rv Fv :=
  originalNativeFieldSourceAlgebra v

local instance originalNativeGenericTensorTargetAlgebra : Algebra Rv K :=
  originalHeightOneNumberFieldAlgebra v

local instance originalNativeGenericTensorTargetTower : IsScalarTower (𝓞 K) Rv K :=
  originalHeightOneNumberFieldAlgebra_tower v

variable (M : Type*) [AddCommGroup M] [Module (𝓞 K) M]

/-- Change only the field coefficient, retaining the native R_v action. -/
noncomputable def originalHeightOneNativeFieldTensor :
    (Fv ⊗[Rv] (Rv ⊗[𝓞 K] M)) ≃ₗ[Rv] (K ⊗[Rv] (Rv ⊗[𝓞 K] M)) :=
  LinearEquiv.rTensor (Rv ⊗[𝓞 K] M)
    (originalHeightOneNativeFieldAlgEquiv v).toLinearEquiv

/-- The inner vector is arbitrary; it need not itself be a pure tensor. -/
@[simp] theorem originalHeightOneNativeFieldTensor_tmul
    (x : Fv) (w : Rv ⊗[𝓞 K] M) :
    originalHeightOneNativeFieldTensor v M (x ⊗ₜ[Rv] w) =
      originalHeightOneFractionEquiv v x ⊗ₜ[Rv] w := rfl

/-- Semilinearity is proved before cancellation, so outer tensor induction
already reaches an arbitrary inner vector and leaves no hidden inner case. -/
theorem originalHeightOneNativeFieldTensor_semilinear
    (x : Fv) (z : Fv ⊗[Rv] (Rv ⊗[𝓞 K] M)) :
    originalHeightOneNativeFieldTensor v M (x • z) =
      originalHeightOneFractionEquiv v x •
        originalHeightOneNativeFieldTensor v M z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | add z w hz hw => simp only [smul_add, map_add, hz, hw]
  | tmul y w =>
      simp only [TensorProduct.smul_tmul', smul_eq_mul,
        originalHeightOneNativeFieldTensor_tmul, map_mul]

/-- The actual local generic tensor comparison, with K-linear cancellation
restricted to R_v only after its scalar structure has been fixed. -/
noncomputable def originalHeightOneNativeGenericTensor :
    (Fv ⊗[Rv] (Rv ⊗[𝓞 K] M)) ≃ₗ[Rv] (K ⊗[𝓞 K] M) :=
  (originalHeightOneNativeFieldTensor v M).trans
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange
      (𝓞 K) Rv K K M).restrictScalars Rv)

/-- Exact double-pure formula, including the native local coefficient map. -/
theorem originalHeightOneNativeGenericTensor_tmul
    (x : Fv) (r : Rv) (m : M) :
    originalHeightOneNativeGenericTensor v M
        (x ⊗ₜ[Rv] (r ⊗ₜ[𝓞 K] m)) =
      (originalHeightOneToNumberField v r * originalHeightOneFractionEquiv v x)
        ⊗ₜ[𝓞 K] m := by
  simpa only [originalHeightOneNativeGenericTensor, LinearEquiv.trans_apply,
    LinearEquiv.restrictScalars_apply, originalHeightOneNativeFieldTensor_tmul,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul] using
    congrArg (fun y : K => y ⊗ₜ[𝓞 K] m)
      (originalHeightOneNumberFieldAlgebra_smul v r (originalHeightOneFractionEquiv v x))

/-- Literal original sections acquire no scalar under the comparison. -/
@[simp] theorem originalHeightOneNativeGenericTensor_one (m : M) :
    originalHeightOneNativeGenericTensor v M
        ((1 : Fv) ⊗ₜ[Rv] ((1 : Rv) ⊗ₜ[𝓞 K] m)) =
      (1 : K) ⊗ₜ[𝓞 K] m := by
  simpa only [map_one, mul_one] using
    (originalHeightOneNativeGenericTensor_tmul v M 1 1 m)

/-- The complete comparison is semilinear for the unchanged original field
map, using K-linearity of cancellation on every intermediate tensor vector. -/
theorem originalHeightOneNativeGenericTensor_semilinear
    (x : Fv) (z : Fv ⊗[Rv] (Rv ⊗[𝓞 K] M)) :
    originalHeightOneNativeGenericTensor v M (x • z) =
      originalHeightOneFractionEquiv v x •
        originalHeightOneNativeGenericTensor v M z := by
  change
    (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) Rv K K M)
        (originalHeightOneNativeFieldTensor v M (x • z)) =
      originalHeightOneFractionEquiv v x •
        (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) Rv K K M)
          (originalHeightOneNativeFieldTensor v M z)
  rw [originalHeightOneNativeFieldTensor_semilinear]
  exact (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) Rv K K M).map_smul
    (originalHeightOneFractionEquiv v x) (originalHeightOneNativeFieldTensor v M z)

end ArithCoh.Mumford.OriginalS6Divisor
