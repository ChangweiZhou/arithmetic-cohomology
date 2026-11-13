module

public import RequestProject.Round4E.ProjectiveCurve
public import RequestProject.RelativeCanonical.PullbackLocalFramesCore
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import Mathlib.Data.Complex.Basic
public import RequestProject.RelativeCanonical.PullbackLocalFrames

/-!
# Actual algebraic fibres for the archimedean construction

The generic fibre is the scheme-theoretic pullback along `Spec K → Spec (𝓞 K)`.
For an embedding `σ : K →+* ℂ`, the complex fibre is its further base change along
`Spec ℂ → Spec K`. The canonical pullback-pasting isomorphism compares this with
base change directly from `Spec (𝓞 K)`. Properness follows from the original
projective embedding. Smoothness is proved only from a NEW, explicit smooth
generic-fibre hypothesis; neither projective flatness nor the existing LCI
refinement is silently strengthened. Smooth relative dimension one is likewise
an explicit hypothesis, not a consequence claimed from the recorded fibre
Krull dimensions.

The coefficient objects below are actual module-sheaf pullbacks. Their genuine
local rank-one frames are inherited by the already proved pullback theorem.
An LCI curve uses this interface through `C.toProjectiveFlatRelativeCurve`.

## Precise remaining analytic boundary

`ComplexRationalPoint` is the type of `Spec ℂ`-valued points over `Spec ℂ`.
No topology is installed on this type here. In particular, the Zariski topology
on the underlying scheme is NOT being used as its analytic topology.

Still required are: construct the complex-analytic topology and holomorphic
one-dimensional charts from a smooth relative-dimension-one complex fibre;
prove compactness from algebraic properness; analytify the pulled-back line
sheaf and its transition maps; then construct its literal smooth `(0,q)`-forms,
Dolbeault differential, complementary compact-support current dual, and
continuous integration pairing. None of these results is assumed as a field
of a new structure in this module. Algebraic properness alone is not asserted
to be the missing analytic compactness theorem. No harmonic, spectral,
regularized-determinant, or Quillen conclusion is made here.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable (K : Type) [Field K] [NumberField K]

/-- The actual generic-point base change of the ring of integers. -/
def genericBaseMap : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (𝓞 K)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K))

/-- The actual contravariant map of spectra induced by the complex embedding. -/
def complexEmbeddingMap (σ : K →+* ℂ) :
    Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom σ)

/-- The composite arithmetic base morphism attached to the same embedding. -/
def complexArithmeticBaseMap (σ : K →+* ℂ) :
    Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of (𝓞 K)) :=
  complexEmbeddingMap K σ ≫ genericBaseMap K

/-- This composite really is induced by restriction of the embedding to `𝓞 K`. -/
theorem complexArithmeticBaseMap_eq_spec (σ : K →+* ℂ) :
    complexArithmeticBaseMap K σ =
      Spec.map (CommRingCat.ofHom (σ.comp (algebraMap (𝓞 K) K))) := by
  exact (Spec.map_comp (CommRingCat.ofHom (algebraMap (𝓞 K) K))
    (CommRingCat.ofHom σ)).symm

variable {K} (C : ProjectiveFlatRelativeCurve K)

/-- The genuine generic fibre of the supplied arithmetic curve. -/
def genericFibre : Scheme := pullback C.f (genericBaseMap K)

/-- Its projection to the original arithmetic scheme. -/
def genericFibreι : genericFibre C ⟶ C.X :=
  pullback.fst C.f (genericBaseMap K)

/-- Its structure morphism over the number field. -/
def genericFibreMap : genericFibre C ⟶ Spec (CommRingCat.of K) :=
  pullback.snd C.f (genericBaseMap K)

@[reassoc] theorem genericFibre_condition :
    genericFibreι C ≫ C.f = genericFibreMap C ≫ genericBaseMap K :=
  pullback.condition

/-- Projectivity of the arithmetic curve proves properness of its generic fibre. -/
theorem genericFibreMap_isProper : IsProper (genericFibreMap C) := by
  haveI : IsProper C.f := C.proper
  exact MorphismProperty.pullback_snd _ _ inferInstance

variable (σ : K →+* ℂ)

/-- The actual complex base change of the generic fibre along `σ`. -/
def complexFibre : Scheme := pullback (genericFibreMap C) (complexEmbeddingMap K σ)

/-- The actual scheme projection used for coefficient pullback. -/
def complexFibreToGeneric : complexFibre C σ ⟶ genericFibre C :=
  pullback.fst (genericFibreMap C) (complexEmbeddingMap K σ)

/-- The complex fibre's structure morphism. -/
def complexFibreMap : complexFibre C σ ⟶ Spec (CommRingCat.of ℂ) :=
  pullback.snd (genericFibreMap C) (complexEmbeddingMap K σ)

/-- Projection all the way to the original arithmetic curve. -/
def complexFibreι : complexFibre C σ ⟶ C.X :=
  complexFibreToGeneric C σ ≫ genericFibreι C

@[reassoc] theorem complexFibre_condition :
    complexFibreToGeneric C σ ≫ genericFibreMap C =
      complexFibreMap C σ ≫ complexEmbeddingMap K σ :=
  pullback.condition

@[reassoc] theorem complexFibre_arithmetic_condition :
    complexFibreι C σ ≫ C.f =
      complexFibreMap C σ ≫ complexArithmeticBaseMap K σ := by
  calc
    complexFibreι C σ ≫ C.f =
        complexFibreToGeneric C σ ≫ (genericFibreι C ≫ C.f) :=
      Category.assoc _ _ _
    _ = complexFibreToGeneric C σ ≫ (genericFibreMap C ≫ genericBaseMap K) := by
      rw [genericFibre_condition]
    _ = (complexFibreToGeneric C σ ≫ genericFibreMap C) ≫ genericBaseMap K :=
      (Category.assoc _ _ _).symm
    _ = (complexFibreMap C σ ≫ complexEmbeddingMap K σ) ≫ genericBaseMap K := by
      rw [complexFibre_condition]
    _ = complexFibreMap C σ ≫ complexArithmeticBaseMap K σ :=
      Category.assoc _ _ _

/-- Direct complex base change, kept separate from the iterated construction. -/
def directComplexFibre : Scheme := pullback C.f (complexArithmeticBaseMap K σ)

/-- The canonical comparison uses the genuine pullback-pasting isomorphism. -/
def complexFibreDirectIso : complexFibre C σ ≅ directComplexFibre C σ :=
  pullbackLeftPullbackSndIso C.f (genericBaseMap K) (complexEmbeddingMap K σ)

@[reassoc (attr := simp)] theorem complexFibreDirectIso_hom_fst :
    (complexFibreDirectIso C σ).hom ≫
        pullback.fst C.f (complexArithmeticBaseMap K σ) = complexFibreι C σ :=
  pullbackLeftPullbackSndIso_hom_fst _ _ _

@[reassoc (attr := simp)] theorem complexFibreDirectIso_hom_snd :
    (complexFibreDirectIso C σ).hom ≫
        pullback.snd C.f (complexArithmeticBaseMap K σ) = complexFibreMap C σ :=
  pullbackLeftPullbackSndIso_hom_snd _ _ _

/-- Complex algebraic properness is a theorem about the same constructed fibre. -/
theorem complexFibreMap_isProper : IsProper (complexFibreMap C σ) := by
  haveI : IsProper (genericFibreMap C) := genericFibreMap_isProper C
  exact MorphismProperty.pullback_snd _ _ inferInstance

/-- Conditional smoothness: the new generic-smoothness hypothesis is explicit. -/
theorem complexFibreMap_smooth (hSmooth : Smooth (genericFibreMap C)) :
    Smooth (complexFibreMap C σ) :=
  MorphismProperty.pullback_snd _ _ hSmooth

/-- Conditional curve dimension: no smooth dimension is inferred from flatness. -/
theorem complexFibreMap_smoothOfRelativeDimensionOne
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    SmoothOfRelativeDimension 1 (complexFibreMap C σ) := by
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  exact MorphismProperty.pullback_snd _ _ hSmooth

/-- The actual generic coefficient sheaf. -/
def genericLine (L : C.X.Modules) : (genericFibre C).Modules :=
  (Scheme.Modules.pullback (genericFibreι C)).obj L

/-- The actual complex coefficient sheaf, along the constructed projection. -/
def complexLine (L : C.X.Modules) : (complexFibre C σ).Modules :=
  (Scheme.Modules.pullback (complexFibreι C σ)).obj L

/-- Local rank-one frames survive generic base change. -/
theorem genericLine_locallyRankOne (L : C.X.Modules) (hL : LocallyRankOne L) :
    LocallyRankOne (genericLine C L) :=
  pullback_locallyRankOne (genericFibreι C) L hL

/-- Local rank-one frames survive complex base change. -/
theorem complexLine_locallyRankOne (L : C.X.Modules) (hL : LocallyRankOne L) :
    LocallyRankOne (complexLine C σ L) :=
  pullback_locallyRankOne (complexFibreι C σ) L hL

/-- Direct coefficient pullback agrees with successive pullback through `K`. -/
def complexLineIteratedPullbackIso (L : C.X.Modules) :
    complexLine C σ L ≅
      (Scheme.Modules.pullback (complexFibreToGeneric C σ)).obj (genericLine C L) :=
  (Scheme.Modules.pullbackComp (complexFibreToGeneric C σ) (genericFibreι C)).symm.app L

/-- The coefficient sheaf on the direct complex base change. -/
def directComplexLine (L : C.X.Modules) : (directComplexFibre C σ).Modules :=
  (Scheme.Modules.pullback (pullback.fst C.f (complexArithmeticBaseMap K σ))).obj L

/-- The pullback-pasting comparison preserves the actual coefficient line. -/
def complexLineDirectBaseChangeIso (L : C.X.Modules) :
    (Scheme.Modules.pullback (complexFibreDirectIso C σ).hom).obj
        (directComplexLine C σ L) ≅ complexLine C σ L :=
  (Scheme.Modules.pullbackComp (complexFibreDirectIso C σ).hom
      (pullback.fst C.f (complexArithmeticBaseMap K σ))).app L ≪≫
    (Scheme.Modules.pullbackCongr (complexFibreDirectIso_hom_fst C σ)).app L

/-- Complex rational points over the complex base, with no topology assumed. -/
def ComplexRationalPoint : Type :=
  {x : Spec (CommRingCat.of ℂ) ⟶ complexFibre C σ //
    x ≫ complexFibreMap C σ = 𝟙 (Spec (CommRingCat.of ℂ))}

/-- A complex rational point maps to an actual point of the arithmetic scheme. -/
def ComplexRationalPoint.toArithmetic (x : ComplexRationalPoint C σ) :
    Spec (CommRingCat.of ℂ) ⟶ C.X :=
  x.1 ≫ complexFibreι C σ

/-- That point lies over exactly the arithmetic embedding used in base change. -/
theorem ComplexRationalPoint.toArithmetic_over (x : ComplexRationalPoint C σ) :
    ComplexRationalPoint.toArithmetic C σ x ≫ C.f = complexArithmeticBaseMap K σ := by
  rw [ComplexRationalPoint.toArithmetic, Category.assoc,
    complexFibre_arithmetic_condition, ← Category.assoc, x.2, Category.id_comp]

end ArithCoh.Archimedean
