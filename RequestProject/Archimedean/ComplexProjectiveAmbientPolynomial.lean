import RequestProject.Archimedean.ComplexProjectiveAmbientSections
import Mathlib.Logic.Equiv.Fin.Basic

/-! The actual ambient section algebra has the same finite polynomial
variables as the original complex curve presentation. -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Projective
open scoped TensorProduct
namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

def complexProjectiveAmbientPolynomialAlgEquiv (i : Fin (C.dimension + 1)) :
    letI := complexFibreChartComplexAlgebra σ
    letI := (structureMap (𝓞 K) C.dimension).sectionsAlgebra
      (standardOpen (𝓞 K) C.dimension i)
    letI : Algebra ℂ Γ(complexProjectiveAmbient C σ,
        complexProjectiveAmbientChartOpen C σ i) :=
      affineSectionAlgebra (pullback.snd (structureMap (𝓞 K) C.dimension)
        (complexArithmeticBaseMap K σ)) (complexProjectiveAmbientChartOpen C σ i)
    MvPolynomial (Fin C.dimension) ℂ ≃ₐ[ℂ]
      Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i) := by
  letI := complexFibreChartComplexAlgebra σ
  letI := (structureMap (𝓞 K) C.dimension).sectionsAlgebra
    (standardOpen (𝓞 K) C.dimension i)
  letI : Algebra ℂ Γ(complexProjectiveAmbient C σ,
      complexProjectiveAmbientChartOpen C σ i) :=
    affineSectionAlgebra (pullback.snd (structureMap (𝓞 K) C.dimension)
      (complexArithmeticBaseMap K σ)) (complexProjectiveAmbientChartOpen C σ i)
  exact (MvPolynomial.renameEquiv ℂ (finSuccAboveEquiv i)).trans
    ((projectiveChartScalarExtensionEquiv (𝓞 K) ℂ C.dimension i).symm.trans
      (complexProjectiveAmbientChartSectionAlgEquiv C σ i))

theorem complexProjectiveAmbientPolynomialAlgEquiv_X
    (i : Fin (C.dimension + 1)) (a : Fin C.dimension) :
    letI := complexFibreChartComplexAlgebra σ
    letI := (structureMap (𝓞 K) C.dimension).sectionsAlgebra
      (standardOpen (𝓞 K) C.dimension i)
    letI : Algebra ℂ Γ(complexProjectiveAmbient C σ,
        complexProjectiveAmbientChartOpen C σ i) :=
      affineSectionAlgebra (pullback.snd (structureMap (𝓞 K) C.dimension)
        (complexArithmeticBaseMap K σ)) (complexProjectiveAmbientChartOpen C σ i)
    complexProjectiveAmbientPolynomialAlgEquiv C σ i (MvPolynomial.X a) =
      (complexProjectiveAmbientProjection C σ).app (standardOpen (𝓞 K) C.dimension i)
        (coordinateSection (𝓞 K) C.dimension i (i.succAbove a)) := by
  letI := complexFibreChartComplexAlgebra σ
  letI := (structureMap (𝓞 K) C.dimension).sectionsAlgebra
    (standardOpen (𝓞 K) C.dimension i)
  letI : Algebra ℂ Γ(complexProjectiveAmbient C σ,
      complexProjectiveAmbientChartOpen C σ i) :=
    affineSectionAlgebra (pullback.snd (structureMap (𝓞 K) C.dimension)
      (complexArithmeticBaseMap K σ)) (complexProjectiveAmbientChartOpen C σ i)
  have h := projectiveChartScalarExtensionEquiv_coordinate
    (𝓞 K) ℂ C.dimension i (finSuccAboveEquiv i a)
  have h' := congrArg (projectiveChartScalarExtensionEquiv
    (𝓞 K) ℂ C.dimension i).symm h
  simp only [AlgEquiv.symm_apply_apply] at h'
  simp only [complexProjectiveAmbientPolynomialAlgEquiv, AlgEquiv.trans_apply,
    MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
  rw [← h']
  exact complexProjectiveAmbientChartSectionRingEquiv_includeRight C σ i _

end ArithCoh.Archimedean
