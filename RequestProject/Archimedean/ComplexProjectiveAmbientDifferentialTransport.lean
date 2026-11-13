import RequestProject.Archimedean.ComplexProjectiveAmbientPolynomial
import RequestProject.Archimedean.ProjectiveCoordinateSheafBases
import Mathlib.Algebra.Category.ModuleCat.Differentials.Basic

/-!
# Actual coordinate-differential transport to the complex polynomial chart

The ring map is the original ambient projection on sections followed by the
inverse of the constructed polynomial chart equivalence. Its scalar square is
proved using the actual tensor-chart section comparison. The differential map
is induced by precisely that square. The affine section-level map uses the
inverse of the original Kähler sheafification unit, with its commutation square
proved explicitly. No exterior-power or global base-change statement is made.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.Projective
open scoped TensorProduct

namespace ArithCoh.Archimedean.ComplexProjectiveAmbientDifferentialTransport

variable {K : Type} [Field K] [NumberField K]
variable (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1))

abbrev originalChartRing : CommRingCat :=
  Γ(space (𝓞 K) C.dimension, standardOpen (𝓞 K) C.dimension i)

abbrev polynomialChartRing : CommRingCat :=
  CommRingCat.of (MvPolynomial (Fin C.dimension) ℂ)

local instance originalSectionsAlgebra_ComplexProjectiveAmbientDifferentialTransport : Algebra (𝓞 K) (originalChartRing C i) :=
  (structureMap (𝓞 K) C.dimension).sectionsAlgebra
    (standardOpen (𝓞 K) C.dimension i)

local instance ambientSectionsAlgebra_ComplexProjectiveAmbientDifferentialTransport :
    Algebra ℂ Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i) :=
  affineSectionAlgebra
    (pullback.snd (structureMap (𝓞 K) C.dimension) (complexArithmeticBaseMap K σ))
    (complexProjectiveAmbientChartOpen C σ i)

/-- The original arithmetic section scalar map, without transporting its
algebra structure through any coordinate equivalence. -/
def originalScalarMap : CommRingCat.of (𝓞 K) ⟶ originalChartRing C i :=
  (structureMap (𝓞 K) C.dimension).constToPresheaf.app
    (op (standardOpen (𝓞 K) C.dimension i))

/-- The actual projection on sections, expressed in the constructed complex
polynomial chart. -/
def originalToPolynomial : originalChartRing C i ⟶ polynomialChartRing C :=
  (complexProjectiveAmbientProjection C σ).app
      (standardOpen (𝓞 K) C.dimension i) ≫
    CommRingCat.ofHom
      (complexProjectiveAmbientPolynomialAlgEquiv C σ i).symm.toRingEquiv.toRingHom

theorem originalToPolynomial_apply (b : originalChartRing C i) :
    originalToPolynomial C σ i b =
      (complexProjectiveAmbientPolynomialAlgEquiv C σ i).symm
        ((complexProjectiveAmbientProjection C σ).app
          (standardOpen (𝓞 K) C.dimension i) b) := rfl

/-- The literal complementary coordinate maps to the corresponding polynomial
variable. `succAbove` indexes the geometric coordinate, while the polynomial
variable retains its original `Fin C.dimension` index. -/
theorem originalToPolynomial_coordinate (a : Fin C.dimension) :
    originalToPolynomial C σ i
      (coordinateSection (𝓞 K) C.dimension i (i.succAbove a)) =
        MvPolynomial.X a := by
  rw [originalToPolynomial_apply,
    ← complexProjectiveAmbientPolynomialAlgEquiv_X C σ i a,
    AlgEquiv.symm_apply_apply]

/-- Scalar compatibility is derived from the two actual tensor-chart
projection formulas and tensor balance. -/
theorem originalToPolynomial_scalar (r : 𝓞 K) :
    letI := complexFibreChartComplexAlgebra σ
    originalToPolynomial C σ i (originalScalarMap C i r) =
      algebraMap ℂ (polynomialChartRing C) (algebraMap (𝓞 K) ℂ r) := by
  letI := complexFibreChartComplexAlgebra σ
  change (complexProjectiveAmbientPolynomialAlgEquiv C σ i).symm
    ((complexProjectiveAmbientProjection C σ).app
      (standardOpen (𝓞 K) C.dimension i)
      (algebraMap (𝓞 K) (originalChartRing C i) r)) = _
  rw [← complexProjectiveAmbientChartSectionRingEquiv_includeRight C σ i]
  have hbalance :
      (1 : ℂ) ⊗ₜ[𝓞 K] (algebraMap (𝓞 K) (originalChartRing C i) r) =
        (algebraMap (𝓞 K) ℂ r) ⊗ₜ[𝓞 K] (1 : originalChartRing C i) := by
    rw [← Algebra.TensorProduct.algebraMap_apply',
      Algebra.TensorProduct.algebraMap_apply]
  rw [hbalance, complexProjectiveAmbientChartSectionRingEquiv_includeLeft]
  exact (complexProjectiveAmbientPolynomialAlgEquiv C σ i).symm.commutes
    (algebraMap (𝓞 K) ℂ r)

/-- The exact ring square used by the categorical differential map. -/
theorem originalToPolynomial_scalar_square :
    letI := complexFibreChartComplexAlgebra σ
    CommRingCat.ofHom (algebraMap (𝓞 K) ℂ) ≫
      CommRingCat.ofHom (algebraMap ℂ (polynomialChartRing C)) =
        originalScalarMap C i ≫ originalToPolynomial C σ i := by
  letI := complexFibreChartComplexAlgebra σ
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  exact (originalToPolynomial_scalar C σ i r).symm

/-- The scalar tower for the actual projection-to-polynomial map is obtained
from its proved scalar square, with the native complex polynomial action. -/
theorem differentialScalarTower :
    letI := complexFibreChartComplexAlgebra σ
    letI := (originalToPolynomial C σ i).hom.toAlgebra
    IsScalarTower (𝓞 K) (originalChartRing C i) (polynomialChartRing C) := by
  letI := complexFibreChartComplexAlgebra σ
  letI := (originalToPolynomial C σ i).hom.toAlgebra
  apply IsScalarTower.of_algebraMap_eq
  intro r
  change algebraMap (𝓞 K) (polynomialChartRing C) r =
    originalToPolynomial C σ i (originalScalarMap C i r)
  rw [IsScalarTower.algebraMap_apply (𝓞 K) ℂ (polynomialChartRing C)]
  exact (originalToPolynomial_scalar C σ i r).symm

/-- The universal differential map of the actual scalar square, expressed
with the native complex polynomial algebra. -/
def differentialMap :
    CommRingCat.KaehlerDifferential (originalScalarMap C i) ⟶
      (ModuleCat.restrictScalars (originalToPolynomial C σ i).hom).obj
        (ModuleCat.of (polynomialChartRing C)
          (KaehlerDifferential ℂ (polynomialChartRing C))) := by
  letI := complexFibreChartComplexAlgebra σ
  letI := (originalToPolynomial C σ i).hom.toAlgebra
  letI : IsScalarTower (𝓞 K) (originalChartRing C i) (polynomialChartRing C) :=
    differentialScalarTower C σ i
  letI : SMulCommClass ℂ (originalChartRing C i) (polynomialChartRing C) :=
    SMulCommClass.of_commMonoid ℂ (originalChartRing C i) (polynomialChartRing C)
  exact ModuleCat.ofHom
    (KaehlerDifferential.map (𝓞 K) ℂ (originalChartRing C i) (polynomialChartRing C))

/-- Universal differential naturality for this specific, constructed map. -/
theorem differentialMap_D (b : originalChartRing C i) :
    differentialMap C σ i
      (KaehlerDifferential.D (𝓞 K) (originalChartRing C i) b) =
      KaehlerDifferential.D ℂ (polynomialChartRing C)
        (originalToPolynomial C σ i b) := by
  letI := complexFibreChartComplexAlgebra σ
  letI := (originalToPolynomial C σ i).hom.toAlgebra
  letI : IsScalarTower (𝓞 K) (originalChartRing C i) (polynomialChartRing C) :=
    differentialScalarTower C σ i
  letI : SMulCommClass ℂ (originalChartRing C i) (polynomialChartRing C) :=
    SMulCommClass.of_commMonoid ℂ (originalChartRing C i) (polynomialChartRing C)
  exact KaehlerDifferential.map_D (𝓞 K) ℂ
    (originalChartRing C i) (polynomialChartRing C) b

/-- The original arithmetic coordinate differential maps to the literal
ordered polynomial differential, through the actual ring-square map. -/
theorem differentialMap_D_coordinate (a : Fin C.dimension) :
    differentialMap C σ i
      (KaehlerDifferential.D (𝓞 K) (originalChartRing C i)
        (coordinateSection (𝓞 K) C.dimension i (i.succAbove a))) =
      KaehlerDifferential.D ℂ (polynomialChartRing C) (MvPolynomial.X a) := by
  rw [differentialMap_D, originalToPolynomial_coordinate]

/-- The original affine Kähler-to-sections map, with bijectivity supplied by
the existing affine theorem. Its inverse is unique, rather than chosen from
an unrelated basis. -/
def originalKaehlerSectionsEquiv :
    CommRingCat.KaehlerDifferential (originalScalarMap C i)
      ≃ₗ[originalChartRing C i]
        Γ((structureMap (𝓞 K) C.dimension).kaehler,
          standardOpen (𝓞 K) C.dimension i) :=
  LinearEquiv.ofBijective
    ((structureMap (𝓞 K) C.dimension).kaehlerToSectionsₗ
      (standardOpen (𝓞 K) C.dimension i))
    (Scheme.Hom.kaehlerToSections_bijective_of_isAffineOpen
      (structureMap (𝓞 K) C.dimension)
      (standardOpen_isAffine (𝓞 K) C.dimension i))

theorem originalKaehlerSectionsEquiv_apply
    (w : CommRingCat.KaehlerDifferential (originalScalarMap C i)) :
    originalKaehlerSectionsEquiv C i w =
      (structureMap (𝓞 K) C.dimension).kaehlerToSections
        (standardOpen (𝓞 K) C.dimension i) w := rfl

/-- Section-level differential transport from the original Kähler sheaf.
The only inverse used is that of its own affine sheafification-unit map. -/
def differentialSectionsMap :
    Γ((structureMap (𝓞 K) C.dimension).kaehler,
      standardOpen (𝓞 K) C.dimension i) →ₗ[originalChartRing C i]
      (ModuleCat.restrictScalars (originalToPolynomial C σ i).hom).obj
        (ModuleCat.of (polynomialChartRing C) (KaehlerDifferential ℂ (polynomialChartRing C))) :=
  (differentialMap C σ i).hom.comp
    (originalKaehlerSectionsEquiv C i).symm.toLinearMap

/-- The concrete affine comparison square commutes on every differential. -/
theorem differentialSectionsMap_toSections
    (w : CommRingCat.KaehlerDifferential (originalScalarMap C i)) :
    differentialSectionsMap C σ i
      ((structureMap (𝓞 K) C.dimension).kaehlerToSections
        (standardOpen (𝓞 K) C.dimension i) w) = differentialMap C σ i w := by
  change differentialMap C σ i
    ((originalKaehlerSectionsEquiv C i).symm
      (originalKaehlerSectionsEquiv C i w)) = _
  rw [LinearEquiv.symm_apply_apply]

/-- The same square with the original sheafification unit explicitly shown. -/
theorem differentialSectionsMap_sheafificationUnit
    (w : CommRingCat.KaehlerDifferential (originalScalarMap C i)) :
    differentialSectionsMap C σ i
      (((PresheafOfModules.sheafificationAdjunction
        (𝟙 (space (𝓞 K) C.dimension).ringCatSheaf.val)).unit.app
        (structureMap (𝓞 K) C.dimension).kaehlerPresheaf).app
          (op (standardOpen (𝓞 K) C.dimension i)) w) =
      differentialMap C σ i w :=
  differentialSectionsMap_toSections C σ i w

/-- The actual original coordinate-differential section maps to `dX a`.
This verifies the coordinate meaning without assuming a frame compatibility. -/
theorem differentialSectionsMap_coordinate (a : Fin C.dimension) :
    differentialSectionsMap C σ i
      (projectiveCoordinateDifferentialSection (𝓞 K) C.dimension i a) =
      KaehlerDifferential.D ℂ (polynomialChartRing C) (MvPolynomial.X a) := by
  change differentialSectionsMap C σ i
    ((structureMap (𝓞 K) C.dimension).kaehlerToSections
      (standardOpen (𝓞 K) C.dimension i)
      (KaehlerDifferential.D (𝓞 K) (originalChartRing C i)
        (coordinateSection (𝓞 K) C.dimension i (i.succAbove a)))) = _
  rw [differentialSectionsMap_toSections, differentialMap_D_coordinate]

end ArithCoh.Archimedean.ComplexProjectiveAmbientDifferentialTransport
