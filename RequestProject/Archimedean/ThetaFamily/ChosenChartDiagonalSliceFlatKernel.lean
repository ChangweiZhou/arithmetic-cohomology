module

public import RequestProject.Archimedean.ThetaFamily.ChosenChartDiagonalSliceAlgebra
public import RequestProject.Archimedean.ThetaFamily.FlatKernelModuleComparison

/-! The actual point-specialized diagonal kernel, with its literal inclusion. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves
open scoped TensorProduct ChangeOfRings
namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ) (a : ℂ)
local notation "A" => SectionRing C σ hSmooth p
attribute [local instance] sliceKernelSectionAlgebra
local notation "T" => A ⊗[ℂ] A
attribute [local instance] sliceParameterAlgebra sliceParameterSMul sliceParameterModule
  sliceParameterBaseTower sliceParameterQuotientAlgebra sliceParameterQuotientTower

/-- The official categorical flat-kernel comparison at the actual point. -/
def diagonalSliceFlatKernelIso :
  letI : Algebra A ℂ := (evaluation C σ hSmooth p a).toRingHom.toAlgebra
  letI : IsScalarTower ℂ A ℂ :=
    IsScalarTower.of_algebraMap_eq fun z =>
      (evaluation C σ hSmooth p a).commutes z |>.symm
  let B := ℂ ⊗[A] T
  letI : Algebra T B := Algebra.TensorProduct.rightAlgebra
  let φ : B →ₐ[ℂ] (ℂ ⊗[A] A) :=
    Algebra.TensorProduct.map (.id ℂ ℂ) (IsScalarTower.toAlgHom A T A)
  (ModuleCat.extendScalars (R := T) (S := B)
      (Algebra.TensorProduct.includeRight : T →ₐ[A] B).toRingHom).obj
      (ModuleCat.of T (RingHom.ker (algebraMap T A))) ≅
    ModuleCat.of B (RingHom.ker φ.toRingHom) := by
  letI : Algebra A ℂ := (evaluation C σ hSmooth p a).toRingHom.toAlgebra
  letI : IsScalarTower ℂ A ℂ :=
    IsScalarTower.of_algebraMap_eq fun z =>
      (evaluation C σ hSmooth p a).commutes z |>.symm
  have hμ : Function.Surjective (algebraMap T A) := by
    intro x
    exact ⟨x ⊗ₜ[ℂ] (1 : A), by
      change Algebra.TensorProduct.lmul' ℂ (x ⊗ₜ[ℂ] (1 : A)) = x
      simp only [Algebra.TensorProduct.lmul'_apply_tmul, mul_one]⟩
  exact flatKernelModuleIso (R := A) (S := T) (Q := A) («A» := ℂ) hμ

/-- The original inclusion of every tensor of an original diagonal-ideal element. -/
theorem diagonalSliceFlatKernelIso_tmul (c : ℂ) (s : T)
    (x : RingHom.ker (algebraMap T A)) :
    letI : Algebra A ℂ := (evaluation C σ hSmooth p a).toRingHom.toAlgebra
    ((diagonalSliceFlatKernelIso C σ hSmooth p a).hom
      ((c ⊗ₜ[A] s) ⊗ₜ[T,
        (Algebra.TensorProduct.includeRight : T →ₐ[A] (ℂ ⊗[A] T)).toRingHom] x)).1 =
      c ⊗ₜ[A] (s * x.1) := by
  letI : Algebra A ℂ := (evaluation C σ hSmooth p a).toRingHom.toAlgebra
  letI : IsScalarTower ℂ A ℂ :=
    IsScalarTower.of_algebraMap_eq fun z =>
      (evaluation C σ hSmooth p a).commutes z |>.symm
  have hμ : Function.Surjective (algebraMap T A) := by
    intro y
    exact ⟨y ⊗ₜ[ℂ] (1 : A), by
      change Algebra.TensorProduct.lmul' ℂ (y ⊗ₜ[ℂ] (1 : A)) = y
      simp only [Algebra.TensorProduct.lmul'_apply_tmul, mul_one]⟩
  exact flatKernelModuleIso_tmul (R := A) (S := T) (Q := A) («A» := ℂ) hμ c s x

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
