module

public import RequestProject.SerreLambda.ExtEquationLocalization
public import RequestProject.SerreLambda.RegularSequenceExt
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.Algebra.Category.ModuleCat.Images

/-! Scalar extension of the actual retained equation-resolution rows.
The positive syzygies are the actual differential images; the zeroth syzygy
is the actual equation quotient, identified by its cokernel property. -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

universe u
variable {B S : Type u} [CommRing B] [CommRing S]
variable (ρ : B →+* S) (hρ : ρ.Flat) {n : ℕ} (f : Fin n → B)

/-- The actual image factorization of the retained differential. -/
theorem equationResolutionProjection_inclusion (q : ℕ) :
    equationResolutionProjection f (q + 1) ≫ equationResolutionInclusion f q =
      ModuleCat.ofHom (equationDifferential f q) := rfl

/-- After scalar extension and the explicit free-term identifications,
the retained image factorization is a factorization of the new differential. -/
theorem equationLocalizedImage_factorization (q : ℕ) :
    ((equationTermExtendScalarsIso ρ n (q + 1)).inv ≫
        (ModuleCat.extendScalars ρ).map (equationResolutionProjection f (q + 1))) ≫
      ((ModuleCat.extendScalars ρ).map (equationResolutionInclusion f q) ≫
        (equationTermExtendScalarsIso ρ n q).hom) =
      ModuleCat.ofHom (equationDifferential (ρ ∘ f) q) := by
  rw [Category.assoc, ← Functor.map_comp_assoc,
    equationResolutionProjection_inclusion, equationTermExtendScalarsIso_d]
  simp

/-- The genuine extended image module agrees with the genuine new image.
Flatness is used only to preserve the inclusion monomorphism. -/
def equationImageExtendScalarsIso (q : ℕ) :
    (ModuleCat.extendScalars ρ).obj (equationSyzygy f (q + 1)) ≅
      equationSyzygy (ρ ∘ f) (q + 1) := by
  letI : PreservesFiniteLimits (ModuleCat.extendScalars.{u,u,u} ρ) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hρ
  letI : Epi (equationResolutionProjection f (q + 1)) :=
    (ModuleCat.epi_iff_surjective _).2 (equationDifferential f q).surjective_rangeRestrict
  letI : Mono (equationResolutionInclusion f q) :=
    (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
  letI : StrongEpi ((equationTermExtendScalarsIso ρ n (q + 1)).inv ≫
      (ModuleCat.extendScalars ρ).map (equationResolutionProjection f (q + 1))) :=
    strongEpi_of_epi _
  exact image.isoStrongEpiMono
      ((equationTermExtendScalarsIso ρ n (q + 1)).inv ≫
        (ModuleCat.extendScalars ρ).map (equationResolutionProjection f (q + 1)))
      ((ModuleCat.extendScalars ρ).map (equationResolutionInclusion f q) ≫
        (equationTermExtendScalarsIso ρ n q).hom)
      (equationLocalizedImage_factorization ρ f q) ≪≫
    ModuleCat.imageIsoRange (ModuleCat.ofHom (equationDifferential (ρ ∘ f) q))

/-- The comparison is fixed by the actual image inclusions. -/
@[reassoc]
theorem equationImageExtendScalarsIso_inclusion (q : ℕ) :
    (equationImageExtendScalarsIso ρ hρ f q).hom ≫
        equationResolutionInclusion (ρ ∘ f) q =
      (ModuleCat.extendScalars ρ).map (equationResolutionInclusion f q) ≫
        (equationTermExtendScalarsIso ρ n q).hom := by
  letI : PreservesFiniteLimits (ModuleCat.extendScalars.{u,u,u} ρ) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hρ
  letI : Epi (equationResolutionProjection f (q + 1)) :=
    (ModuleCat.epi_iff_surjective _).2 (equationDifferential f q).surjective_rangeRestrict
  letI : Mono (equationResolutionInclusion f q) :=
    (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
  letI : StrongEpi ((equationTermExtendScalarsIso ρ n (q + 1)).inv ≫
      (ModuleCat.extendScalars ρ).map (equationResolutionProjection f (q + 1))) :=
    strongEpi_of_epi _
  dsimp only [equationImageExtendScalarsIso, Iso.trans_hom]
  rw [Category.assoc]
  erw [ModuleCat.imageIsoRange_hom_subtype]
  exact image.isoStrongEpiMono_hom_comp_ι _ _ _

/-- The quotient endpoint is compared by the actual first retained row's
cokernel property. No arbitrary quotient-coordinate equivalence is selected. -/
def equationQuotientExtendScalarsIso :
    (ModuleCat.extendScalars ρ).obj (equationSyzygy f 0) ≅
      equationSyzygy (ρ ∘ f) 0 := by
  letI : PreservesFiniteLimits (ModuleCat.extendScalars.{u,u,u} ρ) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hρ
  have hb := equationQuotientRow_shortExact f
  have hs := equationQuotientRow_shortExact (ρ ∘ f)
  haveI := hb.epi_g
  haveI := hs.epi_g
  let hmap := hb.map_of_exact (ModuleCat.extendScalars ρ)
  haveI := hmap.epi_g
  exact CokernelCofork.mapIsoOfIsColimit hmap.exact.gIsCokernel hs.exact.gIsCokernel
    (Arrow.isoMk (equationImageExtendScalarsIso ρ hρ f 0)
      (equationTermExtendScalarsIso ρ n 0)
      (equationImageExtendScalarsIso_inclusion ρ hρ f 0))

/-- The augmentation comparison is the defining cokernel square. -/
@[reassoc]
theorem equationQuotientExtendScalarsIso_projection :
    (ModuleCat.extendScalars ρ).map (equationResolutionProjection f 0) ≫
        (equationQuotientExtendScalarsIso ρ hρ f).hom =
      (equationTermExtendScalarsIso ρ n 0).hom ≫
        equationResolutionProjection (ρ ∘ f) 0 := by
  dsimp only [equationQuotientExtendScalarsIso, CokernelCofork.mapIsoOfIsColimit]
  exact CokernelCofork.π_mapOfIsColimit (C := ModuleCat S) _ _ _

/-- All actual retained syzygies, including the actual quotient endpoint. -/
def equationSyzygyExtendScalarsIso : ∀ q,
    (ModuleCat.extendScalars ρ).obj (equationSyzygy f q) ≅ equationSyzygy (ρ ∘ f) q
  | 0 => equationQuotientExtendScalarsIso ρ hρ f
  | q + 1 => equationImageExtendScalarsIso ρ hρ f q

@[reassoc]
theorem equationSyzygyExtendScalarsIso_inclusion (q : ℕ) :
    (equationSyzygyExtendScalarsIso ρ hρ f (q + 1)).hom ≫
        equationResolutionInclusion (ρ ∘ f) q =
      (ModuleCat.extendScalars ρ).map (equationResolutionInclusion f q) ≫
        (equationTermExtendScalarsIso ρ n q).hom :=
  equationImageExtendScalarsIso_inclusion ρ hρ f q

@[reassoc]
theorem equationSyzygyExtendScalarsIso_projection (q : ℕ) :
    (ModuleCat.extendScalars ρ).map (equationResolutionProjection f q) ≫
        (equationSyzygyExtendScalarsIso ρ hρ f q).hom =
      (equationTermExtendScalarsIso ρ n q).hom ≫
        equationResolutionProjection (ρ ∘ f) q := by
  cases q with
  | zero => exact equationQuotientExtendScalarsIso_projection ρ hρ f
  | succ q =>
      letI : Mono (equationResolutionInclusion (ρ ∘ f) q) :=
        (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
      apply (cancel_mono (equationResolutionInclusion (ρ ∘ f) q)).1
      rw [Category.assoc, equationSyzygyExtendScalarsIso_inclusion,
        ← Category.assoc, ← Functor.map_comp,
        equationResolutionProjection_inclusion, equationTermExtendScalarsIso_d,
        Category.assoc, equationResolutionProjection_inclusion]

/-- Literal comparison of every retained resolution row under localization. -/
def equationResolutionRowExtendScalarsIso (q : ℕ) :
    (equationResolutionRow f q).map (ModuleCat.extendScalars ρ) ≅
      equationResolutionRow (ρ ∘ f) q :=
  ShortComplex.isoMk (equationSyzygyExtendScalarsIso ρ hρ f (q + 1))
    (equationTermExtendScalarsIso ρ n q) (equationSyzygyExtendScalarsIso ρ hρ f q)
    (equationSyzygyExtendScalarsIso_inclusion ρ hρ f q)
    (equationSyzygyExtendScalarsIso_projection ρ hρ f q).symm

end ArithCoh.SerreLambda
