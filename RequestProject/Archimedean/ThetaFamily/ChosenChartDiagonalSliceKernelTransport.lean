module

public import RequestProject.Archimedean.ThetaFamily.ChosenChartDiagonalSliceAlgebra

/-! The actual quotient-kernel transport along the checked slice algebra equivalence. -/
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

/-- Transport the actual tensor quotient kernel to the actual evaluation kernel. -/
def diagonalSliceKernelTransport :
    letI : Algebra A ℂ := (evaluation C σ hSmooth p a).toRingHom.toAlgebra
    letI : IsScalarTower ℂ A ℂ :=
      IsScalarTower.of_algebraMap_eq fun z =>
        (evaluation C σ hSmooth p a).commutes z |>.symm
    let B := ℂ ⊗[A] T
    letI : Algebra T B := Algebra.TensorProduct.rightAlgebra
    let φ : B →ₐ[ℂ] (ℂ ⊗[A] A) :=
      Algebra.TensorProduct.map (.id ℂ ℂ) (IsScalarTower.toAlgHom A T A)
    RingHom.ker φ.toRingHom →ₛₗ[
        (diagonalSliceBaseChangeAlgebraEquiv C σ hSmooth p a).toRingEquiv.toRingHom]
      RingHom.ker (evaluation C σ hSmooth p a).toRingHom := by
  letI : Algebra A ℂ := (evaluation C σ hSmooth p a).toRingHom.toAlgebra
  letI : IsScalarTower ℂ A ℂ :=
    IsScalarTower.of_algebraMap_eq fun z =>
      (evaluation C σ hSmooth p a).commutes z |>.symm
  let B := ℂ ⊗[A] T
  letI : Algebra T B := Algebra.TensorProduct.rightAlgebra
  let e : B ≃ₐ[ℂ] A := diagonalSliceBaseChangeAlgebraEquiv C σ hSmooth p a
  let φ : B →ₐ[ℂ] (ℂ ⊗[A] A) :=
    Algebra.TensorProduct.map (.id ℂ ℂ) (IsScalarTower.toAlgHom A T A)
  have square (x : B) : evaluation C σ hSmooth p a (e x) =
      Algebra.TensorProduct.rid A ℂ ℂ (φ x) :=
    diagonalSliceBaseChangeAlgebraEquiv_square C σ hSmooth p a x
  exact
    { toFun x := ⟨e x.1, by
        change evaluation C σ hSmooth p a (e x.1) = 0
        rw [square]
        rw [show φ x.1 = 0 from x.property, map_zero]⟩
      map_add' x y := Subtype.ext (e.map_add x y)
      map_smul' r x := Subtype.ext (e.map_mul r x) }

/-- The transport retains the literal algebra-equivalence value. -/
theorem diagonalSliceKernelTransport_apply :
    letI : Algebra A ℂ := (evaluation C σ hSmooth p a).toRingHom.toAlgebra
    letI : IsScalarTower ℂ A ℂ :=
      IsScalarTower.of_algebraMap_eq fun z =>
        (evaluation C σ hSmooth p a).commutes z |>.symm
    let B := ℂ ⊗[A] T
    letI : Algebra T B := Algebra.TensorProduct.rightAlgebra
    let φ : B →ₐ[ℂ] (ℂ ⊗[A] A) :=
      Algebra.TensorProduct.map (.id ℂ ℂ) (IsScalarTower.toAlgHom A T A)
    ∀ x : RingHom.ker φ.toRingHom,
      (diagonalSliceKernelTransport C σ hSmooth p a x).1 =
        diagonalSliceBaseChangeAlgebraEquiv C σ hSmooth p a x.1 := by
  exact fun x => rfl

/-- Bijectivity is derived from the actual quotient square and algebra equivalence. -/
theorem diagonalSliceKernelTransport_bijective :
    letI : Algebra A ℂ := (evaluation C σ hSmooth p a).toRingHom.toAlgebra
    Function.Bijective (diagonalSliceKernelTransport C σ hSmooth p a) := by
  letI : Algebra A ℂ := (evaluation C σ hSmooth p a).toRingHom.toAlgebra
  letI : IsScalarTower ℂ A ℂ :=
    IsScalarTower.of_algebraMap_eq fun z =>
      (evaluation C σ hSmooth p a).commutes z |>.symm
  let B := ℂ ⊗[A] T
  letI : Algebra T B := Algebra.TensorProduct.rightAlgebra
  let e : B ≃ₐ[ℂ] A := diagonalSliceBaseChangeAlgebraEquiv C σ hSmooth p a
  let φ : B →ₐ[ℂ] (ℂ ⊗[A] A) :=
    Algebra.TensorProduct.map (.id ℂ ℂ) (IsScalarTower.toAlgHom A T A)
  have square (x : B) : evaluation C σ hSmooth p a (e x) =
      Algebra.TensorProduct.rid A ℂ ℂ (φ x) :=
    diagonalSliceBaseChangeAlgebraEquiv_square C σ hSmooth p a x
  constructor
  · intro x y h
    exact Subtype.ext (e.injective (congrArg Subtype.val h))
  · intro y
    let x := e.symm y.1
    have hx : x ∈ RingHom.ker φ.toRingHom := by
      apply (Algebra.TensorProduct.rid A ℂ ℂ).injective
      change Algebra.TensorProduct.rid A ℂ ℂ (φ x) =
        Algebra.TensorProduct.rid A ℂ ℂ 0
      calc
        Algebra.TensorProduct.rid A ℂ ℂ (φ x) =
            evaluation C σ hSmooth p a (e x) := (square x).symm
        _ = 0 := by
          change evaluation C σ hSmooth p a (e (e.symm y.1)) = 0
          rw [AlgEquiv.apply_symm_apply]
          exact y.property
        _ = Algebra.TensorProduct.rid A ℂ ℂ 0 :=
          (map_zero (Algebra.TensorProduct.rid A ℂ ℂ)).symm
    exact ⟨⟨x, hx⟩, Subtype.ext (e.apply_symm_apply y.1)⟩

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
