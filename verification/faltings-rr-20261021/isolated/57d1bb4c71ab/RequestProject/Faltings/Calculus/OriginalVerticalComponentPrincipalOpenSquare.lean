module

/- Private bounded import/prefix compatibility cut of exact revision 868295142f2171d99ca747acc42b32e15d655e9b. Existing declaration bodies are unchanged. SOURCE ONLY until a source-bound receipt records acceptance. -/

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentPrincipalBasicOpenIso
public import RequestProject.RelativeCanonical.PullbackLocalFramesCore
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Restrict

/-!
# Native principal localization square, with the ORIGINAL surface map

This is the precise scheme-morphism compatibility not present in the earlier
independent Spec-vs-basic-open comparison. The open immersion below is defined
from the original affine chart and the actual localization algebra map.

The isomorphism is over the surface: its defining equation is the equality
of the *original morphisms*, not only their underlying point sets.

No replacement arithmetic model or Cartier-ideal equation is assumed.
Verification status is recorded in the accompanying focused receipt.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Faltings.Calculus

/-- The actual canonical localization morphism lands in the original
arithmetic surface through the already existing affine immersion. -/
noncomputable def originalAffinePrincipalLocalizationToSurface
    (X : Scheme.{0}) (U : X.Opens) (hU : IsAffineOpen U)
    (r : Γ(X,U)) :
    Spec (CommRingCat.of (Localization (.powers r))) ⟶ X :=
  Spec.map (CommRingCat.ofHom
    (algebraMap Γ(X,U) (Localization (.powers r)))) ≫ hU.fromSpec

/-- The named composite inherits the two existing open-immersion instances. -/
instance originalAffinePrincipalLocalizationToSurface_isOpenImmersion
    (X : Scheme.{0}) (U : X.Opens) (hU : IsAffineOpen U)
    (r : Γ(X,U)) :
    IsOpenImmersion (originalAffinePrincipalLocalizationToSurface X U hU r) := by
  unfold originalAffinePrincipalLocalizationToSurface
  infer_instance

/-- The image of the very same localization-to-surface morphism is
exactly the genuine original surface basic open, including its embedding
as a subspace of X. -/
theorem originalAffinePrincipalLocalization_range
    (X : Scheme.{0}) (U : X.Opens) (hU : IsAffineOpen U)
    (r : Γ(X,U)) :
    Set.range (originalAffinePrincipalLocalizationToSurface X U hU r) =
      Set.range (X.basicOpen r).ι := by
  unfold originalAffinePrincipalLocalizationToSurface
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  erw [PrimeSpectrum.localization_away_comap_range (Localization.Away r) r]
  rw [Scheme.Opens.range_ι]
  exact congrArg (fun W : X.Opens => (W : Set X))
    (hU.fromSpec_image_basicOpen r)

/-- The canonical principal-localization map is IDENTIFIED as a
morphism over X with the original basic-open immersion. The iso is
built from two open immersions with the proven same image; unlike a
choice of two unrelated scheme isomorphisms, this one comes with
an exact triangle identity over the original surface. -/
noncomputable def originalAffinePrincipalLocalizationOverOpenIso
    (X : Scheme.{0}) (U : X.Opens) (hU : IsAffineOpen U)
    (r : Γ(X,U)) :
    Spec (CommRingCat.of (Localization (.powers r))) ≅
      (X.basicOpen r).toScheme :=
  IsOpenImmersion.isoOfRangeEq
    (originalAffinePrincipalLocalizationToSurface X U hU r)
    (X.basicOpen r).ι
    (originalAffinePrincipalLocalization_range X U hU r)

/-- This is the needed SAME-map commutative triangle. It will control
restriction of the original immersion-ideal sheaf and its inclusion. -/
theorem originalAffinePrincipalLocalizationOverOpenIso_hom_ι
    (X : Scheme.{0}) (U : X.Opens) (hU : IsAffineOpen U)
    (r : Γ(X,U)) :
    (originalAffinePrincipalLocalizationOverOpenIso X U hU r).hom ≫
      (X.basicOpen r).ι =
      originalAffinePrincipalLocalizationToSurface X U hU r := by
  unfold originalAffinePrincipalLocalizationOverOpenIso
  exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _
    (originalAffinePrincipalLocalization_range X U hU r)

/-- The original sheaf restricted to the original principal open,
pulled across the over-X identification, coincides with the same
sheaf pulled first to the original affine chart and then along the
actual localization map. This holds for EVERY actual module sheaf
and in particular for the original vertical component ideal. -/
noncomputable def originalAffinePrincipalLocalization_originalSheafSquare
    (X : Scheme.{0}) (F : X.Modules)
    (U : X.Opens) (hU : IsAffineOpen U) (r : Γ(X,U)) :
    let A := Localization (.powers r)
    let E := originalAffinePrincipalLocalizationOverOpenIso X U hU r
    let j := Spec.map (CommRingCat.ofHom (algebraMap Γ(X,U) A))
    (Scheme.Modules.pullback E.hom).obj (F.restrict (X.basicOpen r).ι) ≅
      (Scheme.Modules.pullback j).obj (F.restrict hU.fromSpec) := by
  let A := Localization (.powers r)
  let E := originalAffinePrincipalLocalizationOverOpenIso X U hU r
  let j := Spec.map (CommRingCat.ofHom (algebraMap Γ(X,U) A))
  let W := X.basicOpen r
  have hfac : E.hom ≫ W.ι = j ≫ hU.fromSpec :=
    originalAffinePrincipalLocalizationOverOpenIso_hom_ι X U hU r
  exact
    (Scheme.Modules.pullback E.hom).mapIso
        ((Scheme.Modules.restrictFunctorIsoPullback W.ι).app F) ≪≫
    (Scheme.Modules.pullbackComp E.hom W.ι).app F ≪≫
    (Scheme.Modules.pullbackCongr hfac).app F ≪≫
    (Scheme.Modules.pullbackComp j hU.fromSpec).symm.app F ≪≫
    (Scheme.Modules.pullback j).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).symm.app F)

end ArithCoh.Faltings.Calculus
