import RequestProject.Archimedean.SmoothAlgebraPointDetection
import RequestProject.Archimedean.ComplexLineCohomologyFinite
import RequestProject.Archimedean.ComplexPointInsertion.ActualSwapCohomology
import RequestProject.RelativeCanonical.PullbackLocalFramesCore
import FaltingsRRFullCechCohomologyCompatibility
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-! SOURCE-ONLY, NOT COMPILED. RR-local constants application on the literal
complex fibre. The only geometric hypotheses are the fixed generic smooth
relative-dimension-one and geometrically irreducible hypotheses. Reducedness,
integrality, finite original H0, and the actual constants isomorphism are derived.
No H0 rank, geometrically integral fibre, or arbitrary constants isomorphism is
assumed. The smooth-algebra reducedness proof is reused, not reconstructed. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.SheafCoh ArithCoh.SerreLambda
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology

namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- Actual affine-chart application of the existing smooth-algebra theorem. -/
private theorem originalComplexFibre_isReduced
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    AlgebraicGeometry.IsReduced (complexFibre C σ) := by
  letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  letI : Smooth (complexFibreMap C σ) :=
    SmoothOfRelativeDimension.smooth 1 (complexFibreMap C σ)
  letI (i : (complexFibre C σ).affineCover.I₀) :
      AlgebraicGeometry.IsReduced ((complexFibre C σ).affineCover.X i) := by
    let Y := (complexFibre C σ).affineCover.X i
    let f : Y ⟶ Spec (CommRingCat.of ℂ) :=
      (complexFibre C σ).affineCover.f i ≫ complexFibreMap C σ
    letI : Smooth f := inferInstance
    letI := f.sectionsAlgebra ⊤
    letI : Algebra.Smooth ℂ Γ(Y, ⊤) := by
      change RingHom.Smooth
        (((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f.appLE ⊤ ⊤ le_top).hom)
      exact (RingHom.Smooth.of_bijective
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).symm.commRingCatIsoToRingEquiv.bijective).comp
          (f.smooth_appLE (isAffineOpen_top _) (isAffineOpen_top _) le_top)
    letI : _root_.IsReduced Γ(Y, ⊤) := isReduced_of_smooth_field ℂ Γ(Y, ⊤)
    exact isReduced_of_isAffine_isReduced (X := Y)
  exact AlgebraicGeometry.IsReduced.of_openCover (complexFibre C σ)
    (complexFibre C σ).affineCover

/-- The complex fibre is the literal field base change of the generic fibre. -/
private theorem originalComplexFibre_isIntegral
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hGI : GeometricallyIrreducible (genericFibreMap C)) :
    AlgebraicGeometry.IsIntegral (complexFibre C σ) := by
  letI : GeometricallyIrreducible (genericFibreMap C) := hGI
  letI : GeometricallyIrreducible (complexFibreMap C σ) := by
    change GeometricallyIrreducible
      (pullback.snd (genericFibreMap C) (complexEmbeddingMap K σ))
    infer_instance
  letI : IrreducibleSpace (complexFibre C σ) :=
    GeometricallyIrreducible.irreducibleSpace_of_subsingleton (complexFibreMap C σ)
  letI : AlgebraicGeometry.IsReduced (complexFibre C σ) :=
    originalComplexFibre_isReduced C σ hSmooth
  exact isIntegral_of_irreducibleSpace_of_isReduced (complexFibre C σ)

private theorem originalComplexUnit_locallyRankOne :
    LocallyRankOne (SheafOfModules.unit (complexFibre C σ).ringCatSheaf) := by
  intro x
  refine ⟨⊤, by trivial, ⟨?_⟩⟩
  exact (Scheme.Modules.restrictFunctorIsoPullback
    (⊤ : (complexFibre C σ).Opens).ι).app _ ≪≫
      pullbackUnitIso (⊤ : (complexFibre C σ).Opens).ι

/-- Existing original H0-to-sections comparison, with the actual structure-map
scalar algebra. The final section identification is literally the identity. -/
private def originalComplexUnitH0Sections :
    letI := (complexFibreMap C σ).sectionsAlgebra ⊤
    HR (baseHom (complexFibreMap C σ))
      (SheafOfModules.unit (complexFibre C σ).ringCatSheaf) 0 ≃ₗ[ℂ]
      Γ(complexFibre C σ, ⊤) := by
  letI := (complexFibreMap C σ).sectionsAlgebra ⊤
  let e : RSec (baseAction (baseHom (complexFibreMap C σ))
      (SheafOfModules.unit (complexFibre C σ).ringCatSheaf)) ⊤ ≃ₗ[ℂ]
      Γ(complexFibre C σ, ⊤) :=
    { Equiv.refl _ with
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (fullCechH0Sections (baseAction (baseHom (complexFibreMap C σ))
    (SheafOfModules.unit (complexFibre C σ).ringCatSheaf)) ⊤).trans e

/-- The map proved bijective is the original constants map from the actual
complex-fibre structure morphism. Proper/projective H0 finiteness is reused. -/
private theorem originalComplexConstants_bijective
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hGI : GeometricallyIrreducible (genericFibreMap C)) :
    letI := (complexFibreMap C σ).sectionsAlgebra ⊤
    Function.Bijective (algebraMap ℂ Γ(complexFibre C σ, ⊤)) := by
  letI := (complexFibreMap C σ).sectionsAlgebra ⊤
  letI : AlgebraicGeometry.IsIntegral (complexFibre C σ) :=
    originalComplexFibre_isIntegral C σ hSmooth hGI
  letI : Module.Finite ℂ (HR (baseHom (complexFibreMap C σ))
      (SheafOfModules.unit (complexFibre C σ).ringCatSheaf) 0) :=
    complexFibre_line_cohomology_finite C σ _ (originalComplexUnit_locallyRankOne C σ) 0
  letI : Module.Finite ℂ Γ(complexFibre C σ, ⊤) :=
    Module.Finite.equiv (originalComplexUnitH0Sections C σ)
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

/-- The original complex unit's H0 is one-dimensional, derived from the fixed
geometry, not substituted for it as a premise. -/
private theorem originalComplexUnitH0_finrank
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hGI : GeometricallyIrreducible (genericFibreMap C)) :
    Module.finrank ℂ (HR (baseHom (complexFibreMap C σ))
      (SheafOfModules.unit (complexFibre C σ).ringCatSheaf) 0) = 1 := by
  letI := (complexFibreMap C σ).sectionsAlgebra ⊤
  let e : ℂ ≃ₐ[ℂ] Γ(complexFibre C σ, ⊤) :=
    AlgEquiv.ofBijective (Algebra.ofId ℂ Γ(complexFibre C σ, ⊤))
      (originalComplexConstants_bijective C σ hSmooth hGI)
  calc
    _ = Module.finrank ℂ Γ(complexFibre C σ, ⊤) :=
      (originalComplexUnitH0Sections C σ).finrank_eq
    _ = Module.finrank ℂ ℂ := e.toLinearEquiv.finrank_eq.symm
    _ = 1 := Module.finrank_self ℂ

/-- The coefficient actually used by original arithmetic pointLambda is the
pullback of the arithmetic unit. Its H0 rank is transported by the actual
pullback-unit sheaf isomorphism, not by an independently supplied equivalence. -/
theorem originalArithmeticUnitComplexH0_finrank
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hGI : GeometricallyIrreducible (genericFibreMap C)) :
    Module.finrank ℂ (HR (baseHom (complexFibreMap C σ))
      (complexLine C σ (SheafOfModules.unit C.X.ringCatSheaf)) 0) = 1 := by
  calc
    _ = Module.finrank ℂ (HR (baseHom (complexFibreMap C σ))
        (SheafOfModules.unit (complexFibre C σ).ringCatSheaf) 0) :=
      (cohomologyEquiv (baseHom (complexFibreMap C σ))
        (pullbackUnitIso (complexFibreι C σ)) 0).finrank_eq
    _ = 1 := originalComplexUnitH0_finrank C σ hSmooth hGI

#check originalArithmeticUnitComplexH0_finrank
#print axioms originalArithmeticUnitComplexH0_finrank

end ArithCoh.Faltings.RiemannRochConstruction
