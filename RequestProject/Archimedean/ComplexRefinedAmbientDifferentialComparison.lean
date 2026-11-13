import RequestProject.Archimedean.ComplexRefinedAmbientScalarMap
import RequestProject.Archimedean.ComplexProjectiveAmbientDifferentialBaseChange
import RequestProject.Archimedean.ComplexFibreAmbientDifferentialFrame
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# The actual refined ambient differential comparison

The source is extension of the original categorical differential module by
the scalar map of the actual refined arithmetic-chart morphism. Its proved
scalar-map equality identifies this with extension along the original
projection, the actual complex polynomial presentation, and the refinement.
The comparison then uses the canonical differential base-change isomorphism
and the canonical composition isomorphisms for extension of scalars.

No basis defines the comparison. Its normalization on the original universal
coordinate differentials is a consequence of these actual maps.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.Projective ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreAmbientDifferentialFrame
open ArithCoh.Archimedean.ComplexProjectiveAmbientDifferentialTransport
open ArithCoh.Archimedean.ComplexProjectiveAmbientDifferentialBaseChange
open ArithCoh.Archimedean.ComplexRefinedAmbientScalarMap
open scoped TensorProduct ChangeOfRings

namespace ArithCoh.Archimedean.ComplexRefinedAmbientDifferentialComparison

variable {K : Type} [Field K] [NumberField K]
variable (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1))

local instance originalSectionsAlgebra_ComplexRefinedAmbientDifferentialComparison :
    Algebra (𝓞 K) (originalChartRing C.toProjectiveFlatRelativeCurve i) :=
  (structureMap (𝓞 K) C.dimension).sectionsAlgebra
    (standardOpen (𝓞 K) C.dimension i)

local instance chartAlgebra_ComplexRefinedAmbientDifferentialComparison :
    Algebra ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    (complexFibreCurveChartOpen C.toProjectiveFlatRelativeCurve σ i)

/-- The original categorical differential module, before any base change. -/
abbrev originalDifferentialModule :
    ModuleCat (originalChartRing C.toProjectiveFlatRelativeCurve i) :=
  CommRingCat.KaehlerDifferential
    (originalScalarMap C.toProjectiveFlatRelativeCurve i)

/-- The native complex polynomial differential module. -/
abbrev polynomialDifferentialModule :
    ModuleCat (polynomialChartRing C.toProjectiveFlatRelativeCurve) :=
  ModuleCat.of (polynomialChartRing C.toProjectiveFlatRelativeCurve)
    (KaehlerDifferential ℂ (polynomialChartRing C.toProjectiveFlatRelativeCurve))

/-- The actual pushout differential comparison in categorical module form.
The source is literally extension of the original categorical differentials. -/
def polynomialDifferentialIso :
    (ModuleCat.extendScalars
      (originalToPolynomial C.toProjectiveFlatRelativeCurve σ i).hom).obj
        (originalDifferentialModule C i) ≅ polynomialDifferentialModule C := by
  letI := complexFibreChartComplexAlgebra σ
  letI := originalPolynomialAlgebra C.toProjectiveFlatRelativeCurve σ i
  exact (actualDifferentialBaseChange C.toProjectiveFlatRelativeCurve σ i).toModuleIso

/-- The categorical form retains the universal-differential normalization. -/
theorem polynomialDifferentialIso_hom_one_tmul_D
    (b : originalChartRing C.toProjectiveFlatRelativeCurve i) :
    (polynomialDifferentialIso C σ i).hom
      ((1 : polynomialChartRing C.toProjectiveFlatRelativeCurve)
        ⊗ₜ[originalChartRing C.toProjectiveFlatRelativeCurve i,
          (originalToPolynomial C.toProjectiveFlatRelativeCurve σ i).hom]
        KaehlerDifferential.D (𝓞 K)
          (originalChartRing C.toProjectiveFlatRelativeCurve i) b) =
      KaehlerDifferential.D ℂ (polynomialChartRing C.toProjectiveFlatRelativeCurve)
        (originalToPolynomial C.toProjectiveFlatRelativeCurve σ i b) := by
  letI := complexFibreChartComplexAlgebra σ
  letI := originalPolynomialAlgebra C.toProjectiveFlatRelativeCurve σ i
  change actualDifferentialBaseChange C.toProjectiveFlatRelativeCurve σ i
      ((1 : polynomialChartRing C.toProjectiveFlatRelativeCurve)
        ⊗ₜ[originalChartRing C.toProjectiveFlatRelativeCurve i]
        KaehlerDifferential.D (𝓞 K)
          (originalChartRing C.toProjectiveFlatRelativeCurve i) b) = _
  rw [actualDifferentialBaseChange_tmul_D, one_smul]

variable {T : CommRingCat}
variable (f : chartRing C.toProjectiveFlatRelativeCurve σ i ⟶ T)

/-- The source carries exactly the scalar action read from the actual refined
arithmetic-chart morphism, rather than a supplied or replacement action. -/
abbrev actualOriginalDifferentialModule : ModuleCat T :=
  (ModuleCat.extendScalars (actualOriginalChartScalarMap C σ i f).hom).obj
    (originalDifferentialModule C i)

/-- The same source with the proved factorization of its scalar map exposed. -/
abbrev compositeOriginalDifferentialModule : ModuleCat T :=
  (ModuleCat.extendScalars
    ((polynomialRefinementMap C σ i f).hom.comp
      (originalToPolynomial C.toProjectiveFlatRelativeCurve σ i).hom)).obj
    (originalDifferentialModule C i)

/-- Extension by the factored actual scalar map is compared with the actual
ambient module by the canonical composition maps and actual pushout map. -/
def compositeDifferentialComparison :
    compositeOriginalDifferentialModule C σ i f ≅
      extendedAmbientModule C.toProjectiveFlatRelativeCurve σ i f :=
  (ModuleCat.extendScalarsComp
      (originalToPolynomial C.toProjectiveFlatRelativeCurve σ i).hom
      (polynomialRefinementMap C σ i f).hom).app
        (originalDifferentialModule C i) ≪≫
    (ModuleCat.extendScalars (polynomialRefinementMap C σ i f).hom).mapIso
      (polynomialDifferentialIso C σ i) ≪≫
    (ModuleCat.extendScalarsComp
      (complexFibreCoordinatePolynomialMap C.toProjectiveFlatRelativeCurve σ i).toRingHom
      f.hom).app (polynomialDifferentialModule C)

/-- On an arbitrary original universal differential, the comparison has its
literal quotient-and-refinement tensor formula. -/
theorem compositeDifferentialComparison_one_tmul_D
    (b : originalChartRing C.toProjectiveFlatRelativeCurve i) :
    (compositeDifferentialComparison C σ i f).hom
      ((1 : T) ⊗ₜ[originalChartRing C.toProjectiveFlatRelativeCurve i,
        (polynomialRefinementMap C σ i f).hom.comp
          (originalToPolynomial C.toProjectiveFlatRelativeCurve σ i).hom]
        KaehlerDifferential.D (𝓞 K)
          (originalChartRing C.toProjectiveFlatRelativeCurve i) b) =
      (1 : T) ⊗ₜ[chartRing C.toProjectiveFlatRelativeCurve σ i, f.hom]
        ((1 : chartRing C.toProjectiveFlatRelativeCurve σ i)
          ⊗ₜ[polynomialChartRing C.toProjectiveFlatRelativeCurve,
            (complexFibreCoordinatePolynomialMap C.toProjectiveFlatRelativeCurve σ i).toRingHom]
          KaehlerDifferential.D ℂ (polynomialChartRing C.toProjectiveFlatRelativeCurve)
            (originalToPolynomial C.toProjectiveFlatRelativeCurve σ i b)) := by
  have h₁ := ModuleCat.extendScalarsComp_hom_app_one_tmul
    (originalToPolynomial C.toProjectiveFlatRelativeCurve σ i).hom
    (polynomialRefinementMap C σ i f).hom (originalDifferentialModule C i)
    (KaehlerDifferential.D (𝓞 K) (originalChartRing C.toProjectiveFlatRelativeCurve i) b)
  have h₃ := ModuleCat.extendScalarsComp_hom_app_one_tmul
    (complexFibreCoordinatePolynomialMap C.toProjectiveFlatRelativeCurve σ i).toRingHom
    f.hom (polynomialDifferentialModule C)
    (KaehlerDifferential.D ℂ (polynomialChartRing C.toProjectiveFlatRelativeCurve)
      (originalToPolynomial C.toProjectiveFlatRelativeCurve σ i b))
  dsimp only [compositeDifferentialComparison, Iso.trans_hom, Functor.mapIso_hom,
    ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at h₁ h₃ ⊢
  erw [h₁]
  change ((ModuleCat.extendScalarsComp
    (complexFibreCoordinatePolynomialMap C.toProjectiveFlatRelativeCurve σ i).toRingHom
    f.hom).app (polynomialDifferentialModule C)).hom
      ((1 : T) ⊗ₜ[polynomialChartRing C.toProjectiveFlatRelativeCurve,
        (polynomialRefinementMap C σ i f).hom]
        ((polynomialDifferentialIso C σ i).hom
          ((1 : polynomialChartRing C.toProjectiveFlatRelativeCurve)
            ⊗ₜ[originalChartRing C.toProjectiveFlatRelativeCurve i,
              (originalToPolynomial C.toProjectiveFlatRelativeCurve σ i).hom]
              KaehlerDifferential.D (𝓞 K)
                (originalChartRing C.toProjectiveFlatRelativeCurve i) b))) = _
  rw [polynomialDifferentialIso_hom_one_tmul_D]
  exact h₃

/-- The action-identification proof is derived from the actual chart morphism. -/
theorem actualScalarMap_eq_composite :
    (actualOriginalChartScalarMap C σ i f).hom =
      (polynomialRefinementMap C σ i f).hom.comp
        (originalToPolynomial C.toProjectiveFlatRelativeCurve σ i).hom := by
  rw [actualOriginalChartScalarMap_eq]
  rfl

private theorem scalarExtension_eqToIso_one_tmul
    {B S : Type} [CommRing B] [CommRing S]
    (α β : B →+* S) (h : α = β) (M : ModuleCat B) (m : M) :
    (eqToIso (congrArg (fun ψ : B →+* S => (ModuleCat.extendScalars ψ).obj M) h)).hom
        ((1 : S) ⊗ₜ[B, α] m) = (1 : S) ⊗ₜ[B, β] m := by
  cases h
  rfl

private theorem scalarExtension_eqToIso_comp_one_tmul
    {B S : Type} [CommRing B] [CommRing S]
    (α β : B →+* S) (h : α = β) (M : ModuleCat B) (N : ModuleCat S)
    (g : (ModuleCat.extendScalars β).obj M ⟶ N) (m : M) :
    ((eqToIso (congrArg (fun ψ : B →+* S => (ModuleCat.extendScalars ψ).obj M) h)).hom ≫ g)
        ((1 : S) ⊗ₜ[B, α] m) = g ((1 : S) ⊗ₜ[B, β] m) := by
  cases h
  rfl

/-- The canonical comparison from the actual scalar action of the refined
arithmetic chart to the actual refined ambient differential module. -/
def actualDifferentialComparison :
    actualOriginalDifferentialModule C σ i f ≅
      extendedAmbientModule C.toProjectiveFlatRelativeCurve σ i f :=
  eqToIso (congrArg
      (fun ψ : originalChartRing C.toProjectiveFlatRelativeCurve i →+* T =>
        (ModuleCat.extendScalars ψ).obj (originalDifferentialModule C i))
      (actualScalarMap_eq_composite C σ i f)) ≪≫
    compositeDifferentialComparison C σ i f

/-- The actual-map comparison on every original universal differential. -/
theorem actualDifferentialComparison_one_tmul_D
    (b : originalChartRing C.toProjectiveFlatRelativeCurve i) :
    (actualDifferentialComparison C σ i f).hom
      ((1 : T) ⊗ₜ[originalChartRing C.toProjectiveFlatRelativeCurve i,
        (actualOriginalChartScalarMap C σ i f).hom]
        KaehlerDifferential.D (𝓞 K)
          (originalChartRing C.toProjectiveFlatRelativeCurve i) b) =
      (1 : T) ⊗ₜ[chartRing C.toProjectiveFlatRelativeCurve σ i, f.hom]
        ((1 : chartRing C.toProjectiveFlatRelativeCurve σ i)
          ⊗ₜ[polynomialChartRing C.toProjectiveFlatRelativeCurve,
            (complexFibreCoordinatePolynomialMap C.toProjectiveFlatRelativeCurve σ i).toRingHom]
          KaehlerDifferential.D ℂ (polynomialChartRing C.toProjectiveFlatRelativeCurve)
            (originalToPolynomial C.toProjectiveFlatRelativeCurve σ i b)) := by
  exact (scalarExtension_eqToIso_comp_one_tmul
    (actualOriginalChartScalarMap C σ i f).hom
    ((polynomialRefinementMap C σ i f).hom.comp
      (originalToPolynomial C.toProjectiveFlatRelativeCurve σ i).hom)
    (actualScalarMap_eq_composite C σ i f) (originalDifferentialModule C i)
    (extendedAmbientModule C.toProjectiveFlatRelativeCurve σ i f)
    (compositeDifferentialComparison C σ i f).hom
    (KaehlerDifferential.D (𝓞 K)
      (originalChartRing C.toProjectiveFlatRelativeCurve i) b)).trans
    (compositeDifferentialComparison_one_tmul_D C σ i f b)

/-- Each original coordinate differential, extended using the actual
arithmetic-chart map, becomes the literal ordered ambient differential. -/
theorem actualDifferentialComparison_coordinate (a : Fin C.dimension) :
    (actualDifferentialComparison C σ i f).hom
      ((1 : T) ⊗ₜ[originalChartRing C.toProjectiveFlatRelativeCurve i,
        (actualOriginalChartScalarMap C σ i f).hom]
        KaehlerDifferential.D (𝓞 K)
          (originalChartRing C.toProjectiveFlatRelativeCurve i)
            (coordinateSection (𝓞 K) C.dimension i (i.succAbove a))) =
      extendedAmbientBasis C.toProjectiveFlatRelativeCurve σ i f a := by
  rw [actualDifferentialComparison_one_tmul_D, originalToPolynomial_coordinate]
  exact (extendedAmbientBasis_apply C.toProjectiveFlatRelativeCurve σ i f a).symm

end ArithCoh.Archimedean.ComplexRefinedAmbientDifferentialComparison
