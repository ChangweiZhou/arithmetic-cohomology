import RequestProject.Archimedean.ComplexFibreCoordinatePolynomialExtension
import Mathlib.RingTheory.Extension.Cotangent.Basic

/-! The actual cotangent sequence of an original complex projective chart has
the original complementary coordinates as its ambient differential basis.
The conormal equation map is its literal evaluated polynomial Jacobian. -/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TensorProduct
open ArithCoh.Curves
open scoped TensorProduct
namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local instance cotangentJacobianSectionAlgebra (i : Fin (C.dimension + 1)) :
    Algebra ℂ Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) :=
  affineSectionAlgebra (complexFibreMap C σ) (complexFibreCurveChartOpen C σ i)

local instance cotangentJacobianPolynomialAlgebra (i : Fin (C.dimension + 1)) :
    Algebra (MvPolynomial (Fin C.dimension) ℂ)
      Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) :=
  (complexFibreCoordinatePolynomialMap C σ i).toAlgebra

local instance cotangentJacobianScalarTower (i : Fin (C.dimension + 1)) :
    IsScalarTower ℂ (MvPolynomial (Fin C.dimension) ℂ)
      Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) :=
  IsScalarTower.of_algebraMap_eq'
    (complexFibreCoordinatePolynomialMap C σ i).comp_algebraMap.symm

def complexFibreCotangentAmbientBasis (i : Fin (C.dimension + 1)) :
    Module.Basis (Fin C.dimension)
      Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)
      (Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) ⊗[MvPolynomial (Fin C.dimension) ℂ]
        KaehlerDifferential ℂ (MvPolynomial (Fin C.dimension) ℂ)) :=
  (KaehlerDifferential.mvPolynomialBasis ℂ (Fin C.dimension)).baseChange _

theorem complexFibreCotangentAmbientBasis_apply (i : Fin (C.dimension + 1))
    (a : Fin C.dimension) :
    complexFibreCotangentAmbientBasis C σ i a =
      (1 : Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i))
        ⊗ₜ[MvPolynomial (Fin C.dimension) ℂ]
        KaehlerDifferential.D ℂ (MvPolynomial (Fin C.dimension) ℂ) (MvPolynomial.X a) := by
  simp only [complexFibreCotangentAmbientBasis, Module.Basis.baseChange_apply,
    KaehlerDifferential.mvPolynomialBasis_apply]

theorem complexFibreCotangentAmbientBasis_repr (i : Fin (C.dimension + 1))
    (f : MvPolynomial (Fin C.dimension) ℂ)
    (a : Fin C.dimension) :
    (complexFibreCotangentAmbientBasis C σ i).repr
      (1 ⊗ₜ[MvPolynomial (Fin C.dimension) ℂ]
        KaehlerDifferential.D ℂ (MvPolynomial (Fin C.dimension) ℂ) f) a =
      complexFibreCoordinatePolynomialMap C σ i (MvPolynomial.pderiv a f) := by
  classical
  simp only [complexFibreCotangentAmbientBasis, Module.Basis.baseChange_repr_tmul,
    KaehlerDifferential.mvPolynomialBasis_repr_apply, Algebra.smul_def, mul_one]
  rfl

theorem complexFibreCotangentComplex_equation_jacobian (i : Fin (C.dimension + 1))
    (f : (complexFibreCoordinatePolynomialExtension C σ i).ker)
    (a : Fin C.dimension) :
    (complexFibreCotangentAmbientBasis C σ i).repr
      ((complexFibreCoordinatePolynomialExtension C σ i).cotangentComplex
        (Algebra.Extension.Cotangent.mk f)) a =
      complexFibreCoordinatePolynomialMap C σ i (MvPolynomial.pderiv a f.val) := by
  rw [Algebra.Extension.cotangentComplex_mk]
  exact complexFibreCotangentAmbientBasis_repr C σ i f.val a

theorem complexFibreCotangentToKaehler_coordinate (i : Fin (C.dimension + 1))
    (a : Fin C.dimension) :
    (complexFibreCoordinatePolynomialExtension C σ i).toKaehler
      (complexFibreCotangentAmbientBasis C σ i a) =
      KaehlerDifferential.D ℂ Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)
        (complexFibreCurveCoordinateSection C σ i (i.succAbove a)) := by
  rw [complexFibreCotangentAmbientBasis_apply]
  change KaehlerDifferential.mapBaseChange ℂ (MvPolynomial (Fin C.dimension) ℂ) _
    (1 ⊗ₜ[MvPolynomial (Fin C.dimension) ℂ]
      KaehlerDifferential.D ℂ (MvPolynomial (Fin C.dimension) ℂ) (MvPolynomial.X a)) = _
  rw [KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D, one_smul]
  change KaehlerDifferential.D ℂ _
    (complexFibreCoordinatePolynomialMap C σ i (MvPolynomial.X a)) = _
  rw [complexFibreCoordinatePolynomialMap_variable]

end ArithCoh.Archimedean
