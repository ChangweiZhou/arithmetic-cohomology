import RequestProject.Archimedean.ComplexProjectiveAmbientDifferentialTransport
import Mathlib.RingTheory.Kaehler.TensorProduct

/-!
# Canonical differential base change for the actual complex ambient chart

The tensor-to-polynomial equivalence is built from the actual tensor-chart
section equivalence and the actual polynomial-chart section equivalence.
Its right inclusion is the original projection-to-polynomial ring map. This
proves that the original arithmetic-to-complex ring square is a pushout and
allows use of the canonical Kähler base-change isomorphism. The target uses
the native complex polynomial algebra throughout; no basis is used to define
the isomorphism.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Projective
open ArithCoh.Archimedean.ComplexProjectiveAmbientDifferentialTransport
open scoped TensorProduct

namespace ArithCoh.Archimedean.ComplexProjectiveAmbientDifferentialBaseChange

variable {K : Type} [Field K] [NumberField K]
variable (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1))

local instance originalSectionsAlgebra_ComplexProjectiveAmbientDifferentialBaseChange : Algebra (𝓞 K) (originalChartRing C i) :=
  (structureMap (𝓞 K) C.dimension).sectionsAlgebra
    (standardOpen (𝓞 K) C.dimension i)

local instance ambientSectionsAlgebra :
    Algebra ℂ Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i) :=
  affineSectionAlgebra
    (pullback.snd (structureMap (𝓞 K) C.dimension) (complexArithmeticBaseMap K σ))
    (complexProjectiveAmbientChartOpen C σ i)

/-- The original chart ring acts through the actual projection expressed in
the actual polynomial chart. This does not change the complex algebra action. -/
def originalPolynomialAlgebra :
    Algebra (originalChartRing C i) (polynomialChartRing C) :=
  (originalToPolynomial C σ i).hom.toAlgebra

/-- The arithmetic scalar action on the polynomial chart agrees with the
route through the original section ring, by the proved actual scalar square. -/
theorem originalPolynomialScalarTower :
    letI := complexFibreChartComplexAlgebra σ
    letI := originalPolynomialAlgebra C σ i
    IsScalarTower (𝓞 K) (originalChartRing C i) (polynomialChartRing C) := by
  letI := complexFibreChartComplexAlgebra σ
  letI := originalPolynomialAlgebra C σ i
  apply IsScalarTower.of_algebraMap_eq
  intro r
  change algebraMap (𝓞 K) (polynomialChartRing C) r =
    originalToPolynomial C σ i (originalScalarMap C i r)
  rw [IsScalarTower.algebraMap_apply (𝓞 K) ℂ (polynomialChartRing C)]
  exact (originalToPolynomial_scalar C σ i r).symm

/-- The original tensor chart and polynomial chart, compared through their
actual section equivalences on the same ambient open. -/
def tensorPolynomialAlgEquiv :
    letI := complexFibreChartComplexAlgebra σ
    ℂ ⊗[𝓞 K] (originalChartRing C i) ≃ₐ[ℂ] polynomialChartRing C := by
  letI := complexFibreChartComplexAlgebra σ
  exact (complexProjectiveAmbientChartSectionAlgEquiv C σ i).trans
    (complexProjectiveAmbientPolynomialAlgEquiv C σ i).symm

/-- The tensor equivalence retains the actual original projection on every
section, not only on coordinate generators. -/
theorem tensorPolynomialAlgEquiv_includeRight (b : originalChartRing C i) :
    letI := complexFibreChartComplexAlgebra σ
    tensorPolynomialAlgEquiv C σ i ((1 : ℂ) ⊗ₜ[𝓞 K] b) =
      originalToPolynomial C σ i b := by
  letI := complexFibreChartComplexAlgebra σ
  simp only [tensorPolynomialAlgEquiv, AlgEquiv.trans_apply,
    complexProjectiveAmbientChartSectionAlgEquiv_apply,
    complexProjectiveAmbientChartSectionRingEquiv_includeRight,
    originalToPolynomial_apply]
  rfl

/-- The literal ring-map compatibility required by `Algebra.IsPushout.of_equiv`.
The tensor right action and the target original-ring action are explicit. -/
theorem tensorPolynomialAlgEquiv_right :
    letI := complexFibreChartComplexAlgebra σ
    letI := originalPolynomialAlgebra C σ i
    letI : Algebra (originalChartRing C i) (ℂ ⊗[𝓞 K] (originalChartRing C i)) :=
      Algebra.TensorProduct.rightAlgebra
    (tensorPolynomialAlgEquiv C σ i).toRingHom.comp
      (algebraMap (originalChartRing C i) (ℂ ⊗[𝓞 K] (originalChartRing C i))) =
      algebraMap (originalChartRing C i) (polynomialChartRing C) := by
  letI := complexFibreChartComplexAlgebra σ
  letI := originalPolynomialAlgebra C σ i
  letI : Algebra (originalChartRing C i) (ℂ ⊗[𝓞 K] (originalChartRing C i)) :=
    Algebra.TensorProduct.rightAlgebra
  apply RingHom.ext
  intro b
  change tensorPolynomialAlgEquiv C σ i ((1 : ℂ) ⊗ₜ[𝓞 K] b) =
    originalToPolynomial C σ i b
  exact tensorPolynomialAlgEquiv_includeRight C σ i b

/-- The actual original-to-complex polynomial chart square is a pushout. -/
theorem actualPolynomial_isPushout :
    letI := complexFibreChartComplexAlgebra σ
    letI := originalPolynomialAlgebra C σ i
    letI : IsScalarTower (𝓞 K) (originalChartRing C i) (polynomialChartRing C) :=
      originalPolynomialScalarTower C σ i
    Algebra.IsPushout (𝓞 K) ℂ (originalChartRing C i) (polynomialChartRing C) := by
  letI := complexFibreChartComplexAlgebra σ
  letI := originalPolynomialAlgebra C σ i
  letI : IsScalarTower (𝓞 K) (originalChartRing C i) (polynomialChartRing C) :=
    originalPolynomialScalarTower C σ i
  letI : Algebra (originalChartRing C i) (ℂ ⊗[𝓞 K] (originalChartRing C i)) :=
    Algebra.TensorProduct.rightAlgebra
  exact Algebra.IsPushout.of_equiv (tensorPolynomialAlgEquiv C σ i)
    (tensorPolynomialAlgEquiv_right C σ i)

/-- Canonical Kähler base change for the actual chart square. The defining
map comes from the universal differential and the proved pushout, not a basis. -/
def actualDifferentialBaseChange :
    letI := complexFibreChartComplexAlgebra σ
    letI := originalPolynomialAlgebra C σ i
    (polynomialChartRing C) ⊗[originalChartRing C i]
      (KaehlerDifferential (𝓞 K) (originalChartRing C i))
        ≃ₗ[polynomialChartRing C]
          KaehlerDifferential ℂ (polynomialChartRing C) := by
  letI := complexFibreChartComplexAlgebra σ
  letI := originalPolynomialAlgebra C σ i
  letI : IsScalarTower (𝓞 K) (originalChartRing C i) (polynomialChartRing C) :=
    originalPolynomialScalarTower C σ i
  letI : Algebra.IsPushout (𝓞 K) ℂ (originalChartRing C i) (polynomialChartRing C) :=
    actualPolynomial_isPushout C σ i
  exact KaehlerDifferential.tensorKaehlerEquiv
    (𝓞 K) ℂ (originalChartRing C i) (polynomialChartRing C)

/-- The canonical map is normalized on every original universal differential. -/
theorem actualDifferentialBaseChange_tmul_D
    (q : polynomialChartRing C) (b : originalChartRing C i) :
    letI := complexFibreChartComplexAlgebra σ
    letI := originalPolynomialAlgebra C σ i
    actualDifferentialBaseChange C σ i
      (q ⊗ₜ[originalChartRing C i]
        KaehlerDifferential.D (𝓞 K) (originalChartRing C i) b) =
      q • KaehlerDifferential.D ℂ (polynomialChartRing C)
        (originalToPolynomial C σ i b) := by
  letI := complexFibreChartComplexAlgebra σ
  letI := originalPolynomialAlgebra C σ i
  letI : IsScalarTower (𝓞 K) (originalChartRing C i) (polynomialChartRing C) :=
    originalPolynomialScalarTower C σ i
  letI : Algebra.IsPushout (𝓞 K) ℂ (originalChartRing C i) (polynomialChartRing C) :=
    actualPolynomial_isPushout C σ i
  exact KaehlerDifferential.tensorKaehlerEquiv_tmul_D
    (𝓞 K) ℂ (originalChartRing C i) (polynomialChartRing C) q b

/-- In particular, each actual original coordinate differential becomes the
corresponding native complex polynomial differential, in the original order. -/
theorem actualDifferentialBaseChange_coordinate (a : Fin C.dimension) :
    letI := complexFibreChartComplexAlgebra σ
    letI := originalPolynomialAlgebra C σ i
    actualDifferentialBaseChange C σ i
      ((1 : polynomialChartRing C) ⊗ₜ[originalChartRing C i]
        KaehlerDifferential.D (𝓞 K) (originalChartRing C i)
          (coordinateSection (𝓞 K) C.dimension i (i.succAbove a))) =
      KaehlerDifferential.D ℂ (polynomialChartRing C) (MvPolynomial.X a) := by
  letI := complexFibreChartComplexAlgebra σ
  letI := originalPolynomialAlgebra C σ i
  rw [actualDifferentialBaseChange_tmul_D, originalToPolynomial_coordinate, one_smul]

/-- The inverse takes the native coordinate differential back to the scalar
extension of its actual arithmetic coordinate differential. -/
theorem actualDifferentialBaseChange_symm_coordinate (a : Fin C.dimension) :
    letI := complexFibreChartComplexAlgebra σ
    letI := originalPolynomialAlgebra C σ i
    (actualDifferentialBaseChange C σ i).symm
      (KaehlerDifferential.D ℂ (polynomialChartRing C) (MvPolynomial.X a)) =
      (1 : polynomialChartRing C) ⊗ₜ[originalChartRing C i]
        KaehlerDifferential.D (𝓞 K) (originalChartRing C i)
          (coordinateSection (𝓞 K) C.dimension i (i.succAbove a)) := by
  letI := complexFibreChartComplexAlgebra σ
  letI := originalPolynomialAlgebra C σ i
  apply (actualDifferentialBaseChange C σ i).injective
  rw [LinearEquiv.apply_symm_apply, actualDifferentialBaseChange_coordinate]

end ArithCoh.Archimedean.ComplexProjectiveAmbientDifferentialBaseChange
