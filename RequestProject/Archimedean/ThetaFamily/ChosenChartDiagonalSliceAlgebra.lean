module

public import RequestProject.Archimedean.ThetaFamily.ChosenChartDiagonalSlice
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Actual point-specialized tensor algebra

The parameter acts through includeRight, and its specialization is the
actual point evaluation. These typed algebra lemmas isolate the ring
comparison used by the inclusion-preserving diagonal ideal base change.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves
open scoped TensorProduct

namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ) (a : ℂ)

local notation "d" => complexFibreChosenChart C σ hSmooth p
local notation "A" => SectionRing C σ hSmooth p
local instance sliceKernelSectionAlgebra : Algebra ℂ A :=
  affineSectionAlgebra (complexFibreMap C σ) (d).affineOpen
local notation "T" => A ⊗[ℂ] A

/-- The only parameter action on the product ring is the second factor. -/
local instance sliceParameterAlgebra : Algebra A T :=
  Algebra.TensorProduct.rightAlgebra

local instance sliceParameterSMul : SMul A T :=
  (sliceParameterAlgebra C σ hSmooth p).toSMul

local instance sliceParameterModule : Module A T := Algebra.toModule

local instance sliceParameterBaseTower : IsScalarTower ℂ A T :=
  Algebra.TensorProduct.right_isScalarTower

local instance sliceParameterQuotientAlgebra : Algebra T A :=
  (Algebra.TensorProduct.lmul' ℂ (S := A)).toRingHom.toAlgebra

local instance sliceParameterQuotientTower : IsScalarTower A T A :=
  IsScalarTower.of_algebraMap_eq fun x => by
    change x = Algebra.TensorProduct.lmul' ℂ ((1 : A) ⊗ₜ[ℂ] x)
    simp only [Algebra.TensorProduct.lmul'_apply_tmul, one_mul]

/-- The actual specialized product ring is the original chart ring. -/
def diagonalSliceBaseChangeAlgebraEquiv :
    letI : Algebra A ℂ := (evaluation C σ hSmooth p a).toRingHom.toAlgebra
    (ℂ ⊗[A] T) ≃ₐ[ℂ] A := by
  letI : Algebra A ℂ := (evaluation C σ hSmooth p a).toRingHom.toAlgebra
  letI : IsScalarTower ℂ A ℂ :=
    IsScalarTower.of_algebraMap_eq fun z =>
      (evaluation C σ hSmooth p a).commutes z |>.symm
  let B := ℂ ⊗[A] T
  letI : Algebra T B := Algebra.TensorProduct.rightAlgebra
  let toRing : B →ₐ[ℂ] A := by
    letI : Algebra A A :=
      ((algebraMap ℂ A).comp (evaluation C σ hSmooth p a).toRingHom).toAlgebra
    letI : SMul A A := (inferInstance : Algebra A A).toSMul
    letI : Module A A := Algebra.toModule
    letI : IsScalarTower A ℂ A := IsScalarTower.of_algebraMap_eq' rfl
    let g : T →ₐ[A] A :=
      { __ := (diagonalSlice C σ hSmooth p a).toRingHom
        commutes' x := by
          change diagonalSlice C σ hSmooth p a ((1 : A) ⊗ₜ[ℂ] x) =
            algebraMap ℂ A (evaluation C σ hSmooth p a x)
          simp only [diagonalSlice_tmul, one_mul] }
    exact Algebra.TensorProduct.lift (Algebra.ofId ℂ A) g
      (fun _ _ => Commute.all _ _)
  have toRing_tmul (c : ℂ) (t : T) :
      toRing (c ⊗ₜ[A] t) =
        algebraMap ℂ A c * diagonalSlice C σ hSmooth p a t := rfl
  let toTensor : A →ₐ[ℂ] B :=
    ((Algebra.TensorProduct.includeRight : T →ₐ[A] B).restrictScalars ℂ).comp
      (Algebra.TensorProduct.includeLeft : A →ₐ[ℂ] T)
  have toTensor_apply (x : A) :
      toTensor x = (1 : ℂ) ⊗ₜ[A] (x ⊗ₜ[ℂ] (1 : A)) := rfl
  have balance (x : A) :
      (1 : ℂ) ⊗ₜ[A] ((1 : A) ⊗ₜ[ℂ] x) =
        evaluation C σ hSmooth p a x ⊗ₜ[A] (1 : T) := by
    have h := (Algebra.TensorProduct.includeRight : T →ₐ[A] B).commutes x
    change (1 : ℂ) ⊗ₜ[A] ((1 : A) ⊗ₜ[ℂ] x) =
      evaluation C σ hSmooth p a x ⊗ₜ[A] (1 : T) at h
    exact h
  exact AlgEquiv.ofAlgHom toRing toTensor
    (by
      apply AlgHom.ext
      intro x
      change toRing ((1 : ℂ) ⊗ₜ[A] (x ⊗ₜ[ℂ] (1 : A))) = x
      simp only [toRing_tmul, map_one, one_mul, diagonalSlice_tmul, mul_one])
    (by
      apply AlgHom.coe_ringHom_injective
      apply Algebra.TensorProduct.ringHom_ext
      · apply RingHom.ext
        intro c
        change toTensor (toRing (algebraMap ℂ B c)) = algebraMap ℂ B c
        rw [toRing.commutes, toTensor.commutes]
      · apply Algebra.TensorProduct.ringHom_ext
        · apply RingHom.ext
          intro x
          change toTensor (toRing ((1 : ℂ) ⊗ₜ[A] (x ⊗ₜ[ℂ] (1 : A)))) = _
          simp only [toRing_tmul, map_one, one_mul, diagonalSlice_tmul,
            mul_one, toTensor_apply] <;> rfl
        · apply RingHom.ext
          intro x
          change toTensor (toRing ((1 : ℂ) ⊗ₜ[A] ((1 : A) ⊗ₜ[ℂ] x))) = _
          rw [toRing_tmul, diagonalSlice_tmul, map_one, one_mul, one_mul,
            toTensor.commutes]
          exact (balance x).symm)

/-- Literal evaluation of the constructed comparison on pure tensors. -/
theorem diagonalSliceBaseChangeAlgebraEquiv_tmul (c : ℂ) (t : T) :
    letI : Algebra A ℂ := (evaluation C σ hSmooth p a).toRingHom.toAlgebra
    diagonalSliceBaseChangeAlgebraEquiv C σ hSmooth p a (c ⊗ₜ[A] t) =
      algebraMap ℂ A c * diagonalSlice C σ hSmooth p a t := by
  rfl

/-- The actual evaluation quotient square, with the same scalar origins. -/
theorem diagonalSliceBaseChangeAlgebraEquiv_square :
    letI : Algebra A ℂ := (evaluation C σ hSmooth p a).toRingHom.toAlgebra
    letI : IsScalarTower ℂ A ℂ :=
      IsScalarTower.of_algebraMap_eq fun z =>
        (evaluation C σ hSmooth p a).commutes z |>.symm
    ∀ x : ℂ ⊗[A] T,
      evaluation C σ hSmooth p a
          (diagonalSliceBaseChangeAlgebraEquiv C σ hSmooth p a x) =
        Algebra.TensorProduct.rid A ℂ ℂ
          ((Algebra.TensorProduct.map (.id ℂ ℂ)
            (IsScalarTower.toAlgHom A T A)) x) := by
  letI : Algebra A ℂ := (evaluation C σ hSmooth p a).toRingHom.toAlgebra
  letI : IsScalarTower ℂ A ℂ :=
    IsScalarTower.of_algebraMap_eq fun z =>
      (evaluation C σ hSmooth p a).commutes z |>.symm
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c t =>
      rw [diagonalSliceBaseChangeAlgebraEquiv_tmul]
      change evaluation C σ hSmooth p a
        (algebraMap ℂ A c * diagonalSlice C σ hSmooth p a t) =
        (Algebra.TensorProduct.lmul' ℂ t) • c
      rw [map_mul, AlgHom.commutes]
      have h := AlgHom.congr_fun (evaluation_comp_diagonalSlice C σ hSmooth p a) t
      change evaluation C σ hSmooth p a (diagonalSlice C σ hSmooth p a t) =
        evaluation C σ hSmooth p a (Algebra.TensorProduct.lmul' ℂ t) at h
      rw [h]
      change c * _ = _ * c
      exact mul_comm _ _

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
