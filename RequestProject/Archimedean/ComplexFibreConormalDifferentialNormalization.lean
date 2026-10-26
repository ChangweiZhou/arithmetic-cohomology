import RequestProject.Archimedean.ComplexFibreConormalChartNormalization
import RequestProject.Archimedean.ComplexFibreConormalPolynomial
import RequestProject.Archimedean.ComplexRefinedAmbientDifferentialComparison

/-!
# The actual conormal comparison and its differential

This owner retains the original ideal scalar-extension model and the actual
polynomial presentation. The comparison is the module map occurring in the
already constructed sheaf restriction. Its generator normalization compares
the full ambient cotangent injection, before the curve differential quotient.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.Projective ArithCoh.RelativeCanonical
open scoped TensorProduct ChangeOfRings

namespace ArithCoh.Archimedean.ComplexFibreConormalDifferentialNormalization

private def algebraTensorModule
    {R A : Type} [CommRing R] [CommRing A] (a : Algebra R A) (M : ModuleCat R) :
    ModuleCat A := by
  letI := a
  exact ModuleCat.of A (A ⊗[R] M)

private def algebraTensorUnit
    {R A : Type} [CommRing R] [CommRing A] (a : Algebra R A) (M : ModuleCat R)
    (m : M) : algebraTensorModule a M := by
  letI := a
  exact (1 : A) ⊗ₜ[R] m

private def algebraTensorIso
    {R A : Type} [CommRing R] [CommRing A]
    (a b : Algebra R A) (h : a = b) (M : ModuleCat R) :
    algebraTensorModule a M ≅ algebraTensorModule b M := by
  rw [h]

private theorem algebraTensorIso_unit
    {R A : Type} [CommRing R] [CommRing A]
    (a b : Algebra R A) (h : a = b) (M : ModuleCat R) (m : M) :
    (algebraTensorIso a b h M).hom (algebraTensorUnit a M m) =
      algebraTensorUnit b M m := by
  subst b
  rfl

/-- The categorical scalar-extension comparison preserves each tensor unit. -/
theorem algebraExtendScalarsTensorIso_one_tmul
    {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (M : ModuleCat R) (m : M) :
    (algebraExtendScalarsTensorIso (A := A) M).hom
      ((1 : A) ⊗ₜ[R, algebraMap R A] m) = (1 : A) ⊗ₜ[R] m := by
  exact algebraTensorIso_unit (algebraMap R A).toAlgebra
    (inferInstance : Algebra R A) toAlgebra_algebraMap M m

/-- The actual affine conormal comparison has the universal ideal-class value. -/
theorem extensionScalarsCotangentIso_one_tmul
    {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (P : Algebra.Extension.{0} R A) (z : P.ker) :
    (extensionScalarsCotangentIso P).hom
      ((1 : A) ⊗ₜ[P.Ring, algebraMap P.Ring A] z) =
        Algebra.Extension.Cotangent.mk z := by
  change P.cotangentEquiv
    ((algebraExtendScalarsTensorIso (A := A) (ModuleCat.of P.Ring P.ker)).hom
      ((1 : A) ⊗ₜ[P.Ring, algebraMap P.Ring A] z)) = _
  rw [algebraExtendScalarsTensorIso_one_tmul, Algebra.Extension.contangentEquiv_tmul, one_smul]

/-- The existing presentation change intertwines the actual cotangent maps. -/
theorem extensionCotangentCoordinateEquiv_differential
    {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (P Q : Algebra.Extension.{0} R A) (e : P.Ring ≃ₐ[R] Q.Ring)
    (h : ∀ x, algebraMap Q.Ring A (e x) = algebraMap P.Ring A x)
    (x : P.Cotangent) :
    Algebra.Extension.CotangentSpace.map (extensionCoordinateHom P Q e h)
        (P.cotangentComplex x) =
      Q.cotangentComplex (extensionCotangentCoordinateEquiv P Q e h x) :=
  Algebra.Extension.CotangentSpace.map_cotangentComplex (extensionCoordinateHom P Q e h) x

/-- Inverse coordinate transport retains the literal differential of an ideal element. -/
theorem extensionCotangentCoordinateEquiv_symm_mk_differential
    {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (P Q : Algebra.Extension.{0} R A) (e : P.Ring ≃ₐ[R] Q.Ring)
    (h : ∀ x, algebraMap Q.Ring A (e x) = algebraMap P.Ring A x)
    (z : Q.ker) :
    P.cotangentComplex ((extensionCotangentCoordinateEquiv P Q e h).symm
      (Algebra.Extension.Cotangent.mk z)) =
        (1 : A) ⊗ₜ[P.Ring] KaehlerDifferential.D R P.Ring (e.symm z.1) := by
  let z' : P.ker := ⟨e.symm z.1, by
    change algebraMap P.Ring A (e.symm z.1) = 0
    rw [← h, e.apply_symm_apply]
    exact z.2⟩
  have hz : (extensionCotangentCoordinateEquiv P Q e h).symm
      (Algebra.Extension.Cotangent.mk z) = Algebra.Extension.Cotangent.mk z' := by
    apply (extensionCotangentCoordinateEquiv P Q e h).injective
    rw [LinearEquiv.apply_symm_apply, extensionCotangentCoordinateEquiv_mk]
    exact congrArg (fun t : Q.ker => Algebra.Extension.Cotangent.mk t)
      (Subtype.ext (e.apply_symm_apply z.1)).symm
  rw [hz, Algebra.Extension.cotangentComplex_mk]

open ComplexFibreConormalChartComparison
open ComplexProjectiveAmbientDifferentialTransport

variable {K : Type} [Field K] [NumberField K]
variable (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1))

local instance actualCurveAlgebra_ComplexFibreConormalDifferentialNormalization :
    Algebra ℂ Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) :=
  affineSectionAlgebra (complexFibreMap C σ) (complexFibreCurveChartOpen C σ i)
local instance actualAmbientAlgebra_ComplexFibreConormalDifferentialNormalization :
    Algebra ℂ Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i) :=
  affineSectionAlgebra (CategoryTheory.Limits.pullback.snd (structureMap (𝓞 K) C.dimension)
    (complexArithmeticBaseMap K σ)) (complexProjectiveAmbientChartOpen C σ i)

/-- This is exactly the original scalar-extension source of the actual sheaf comparison. -/
abbrev originalConormalModule :=
  (ModuleCat.extendScalars (curveProjection C σ i)).obj
    ((ModuleCat.extendScalars (originalQuotient C i)).obj (originalIdealModule C i))

/-- The module map occurring in the existing actual original-to-polynomial
conormal comparison, with all three actual factors retained. -/
def originalConormalPolynomialIso :
    originalConormalModule C σ i ≅
      ModuleCat.of Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)
        (complexFibreCoordinatePolynomialExtension C σ i).Cotangent :=
  conormalModuleIso C σ i ≪≫
    extensionScalarsCotangentIso (complexFibreEmbeddingExtension C σ i) ≪≫
    (complexFibreConormalCoordinateEquiv C σ i).symm.toModuleIso

/-- The actual comparison intertwines the full conormal differential on
all original ideal generators, without an arbitrary scalar or frame. -/
theorem originalConormalPolynomialIso_differential_one_tmul
    (z : ComplexFibreChartIdealBaseChange.originalIdeal C i) :
    (complexFibreCoordinatePolynomialExtension C σ i).cotangentComplex
      ((originalConormalPolynomialIso C σ i).hom
        ((1 : Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i))
          ⊗ₜ[ComplexFibreChartIdealBaseChange.Curve C i, curveProjection C σ i]
            ((1 : ComplexFibreChartIdealBaseChange.Curve C i)
              ⊗ₜ[ComplexFibreChartIdealBaseChange.Ambient C i, originalQuotient C i] z))) =
      (1 : Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)) ⊗ₜ[
        (complexFibreCoordinatePolynomialExtension C σ i).Ring]
          KaehlerDifferential.D ℂ (complexFibreCoordinatePolynomialExtension C σ i).Ring
            (originalToPolynomial C σ i z.1) := by
  change (complexFibreCoordinatePolynomialExtension C σ i).cotangentComplex
    ((complexFibreConormalCoordinateEquiv C σ i).symm
      ((extensionScalarsCotangentIso (complexFibreEmbeddingExtension C σ i)).hom
        ((conormalModuleIso C σ i).hom _))) = _
  rw [conormalModuleIso_one_tmul]
  let z' : (complexFibreEmbeddingExtension C σ i).ker :=
    (ComplexFibreChartIdealExtension.idealExtensionIso C σ i).hom
      ((1 : Γ(complexProjectiveAmbient C σ, complexProjectiveAmbientChartOpen C σ i))
        ⊗ₜ[ComplexFibreChartIdealBaseChange.Ambient C i,
          ComplexFibreChartIdealExtension.ambientProjection C σ i] z)
  have hz := extensionScalarsCotangentIso_one_tmul (complexFibreEmbeddingExtension C σ i) z'
  have hx := congrArg (fun y => (complexFibreCoordinatePolynomialExtension C σ i).cotangentComplex
    ((complexFibreConormalCoordinateEquiv C σ i).symm y)) hz
  refine hx.trans ?_
  dsimp only
  rw [complexFibreConormalCoordinateEquiv,
    extensionCotangentCoordinateEquiv_symm_mk_differential]
  dsimp only [z']
  rw [ComplexFibreChartIdealExtension.idealExtensionIso_one_tmul]
  rfl

end ArithCoh.Archimedean.ComplexFibreConormalDifferentialNormalization
