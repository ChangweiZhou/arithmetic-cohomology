module

public import RequestProject.Archimedean.OrderedFamily.LocalRankExtension
public import RequestProject.ClosedImmersion.OpenRestriction
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# Actual local splitting of an original module-sheaf row

UNCOMPILED SOURCE-ONLY CANDIDATE. No producer or axiom-audit result is claimed.

The same finite lifts used by LocalRankExtension assemble to a morphism of
sheaves on the over site. Transport along the actual open-restriction
comparison gives a section of the literal restricted original arrow.
Only open restriction uses preservation of kernels. Arbitrary pullback
uses Splitting.map, never an assumed exactness or kernel-preservation law.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open ArithCoh.RelativeCanonical ArithCoh.Geom

namespace ArithCoh.Archimedean.OrderedFamily.LocalFiltrationSplitting

open LocalRankExtension

variable {B : Scheme.{0}} {S : ShortComplex B.Modules} {U : B.Opens} {k : ℕ}

/-- Named local instances keep the ordinary signature, avoiding generated-name collisions. -/
local instance overFunctorAdditive (V : B.Opens) :
    (SheafOfModules.overFunctor B.ringCatSheaf V).Additive where
  map_add := rfl

local instance restrictionFunctorAdditive (V : B.Opens) :
    (Scheme.Modules.restrictFunctor V.ι).Additive where
  map_add := rfl

/-- The existing section commutes with every original restriction, because
its coefficients and its fixed lifted generators both do. -/
theorem sectionFromLifts_restrict (C : ModuleRankFrameOn S.X₃ U k)
    (t : Fin k → Γ(S.X₂, U)) (W W' : B.Opens)
    (hW : W ≤ U) (h : W' ≤ W) (p : Γ(S.X₃, W)) :
    S.X₂.presheaf.map (homOfLE h).op (sectionFromLifts C t W hW p) =
      sectionFromLifts C t W' (h.trans hW)
        (S.X₃.presheaf.map (homOfLE h).op p) := by
  classical
  rw [sectionFromLifts_apply, sectionFromLifts_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Scheme.Modules.map_smul, restrict_twice, C.res W W' hW h]
  rfl

/-- An actual sheaf morphism, assembled from the very same sectionFromLifts. -/
def sectionOverFromLifts (C : ModuleRankFrameOn S.X₃ U k)
    (t : Fin k → Γ(S.X₂, U)) : S.X₃.over U ⟶ S.X₂.over U where
  val :=
    { app := fun W => ModuleCat.ofHom
        (sectionFromLifts C t W.unop.left W.unop.hom.le)
      naturality := fun {W V} f => by
        ext p
        exact (sectionFromLifts_restrict C t W.unop.left V.unop.left
          W.unop.hom.le f.unop.left.le p).symm }

/-- The arrow on the right is the image of the ORIGINAL S.g. -/
theorem sectionOverFromLifts_comp (C : ModuleRankFrameOn S.X₃ U k)
    (t : Fin k → Γ(S.X₂, U))
    (ht : ∀ j, S.g.app U (t j) = (C.e U le_rfl).symm (Pi.single j 1)) :
    sectionOverFromLifts C t ≫
      (SheafOfModules.overFunctor B.ringCatSheaf U).map S.g = 𝟙 (S.X₃.over U) := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro W
  ext p
  change S.g.app W.unop.left
    (sectionFromLifts C t W.unop.left W.unop.hom.le p) = p
  exact DFunLike.congr_fun
    (sectionFromLifts_rightInverse C t ht W.unop.left W.unop.hom.le) p

/-- Actual open-scheme restriction, retaining its original scalar action. -/
def sectionRestrictionFromLifts (C : ModuleRankFrameOn S.X₃ U k)
    (t : Fin k → Γ(S.X₂, U)) : S.X₃.restrict U.ι ⟶ S.X₂.restrict U.ι :=
  ((Scheme.Modules.overFunctorEquiv U).app S.X₃).inv ≫
    (Scheme.Modules.overEquiv U).functor.map (sectionOverFromLifts C t) ≫
    ((Scheme.Modules.overFunctorEquiv U).app S.X₂).hom

/-- The transported map is a section of the literal original restricted g. -/
theorem sectionRestrictionFromLifts_comp (C : ModuleRankFrameOn S.X₃ U k)
    (t : Fin k → Γ(S.X₂, U))
    (ht : ∀ j, S.g.app U (t j) = (C.e U le_rfl).symm (Pi.single j 1)) :
    sectionRestrictionFromLifts C t ≫
      (Scheme.Modules.restrictFunctor U.ι).map S.g = 𝟙 (S.X₃.restrict U.ι) := by
  let E := (Scheme.Modules.overEquiv U).functor
  let e := Scheme.Modules.overFunctorEquiv U
  let s := sectionOverFromLifts C t
  change ((e.app S.X₃).inv ≫ E.map s ≫ (e.app S.X₂).hom) ≫
      (Scheme.Modules.restrictFunctor U.ι).map S.g = _
  calc
    ((e.app S.X₃).inv ≫ E.map s ≫ (e.app S.X₂).hom) ≫
        (Scheme.Modules.restrictFunctor U.ι).map S.g =
        (e.app S.X₃).inv ≫ E.map s ≫
          (SheafOfModules.overFunctor B.ringCatSheaf U ⋙ E).map S.g ≫
            (e.app S.X₃).hom := by
      have hn : (e.app S.X₂).hom ≫ (Scheme.Modules.restrictFunctor U.ι).map S.g =
          (SheafOfModules.overFunctor B.ringCatSheaf U ⋙ E).map S.g ≫
            (e.app S.X₃).hom := (e.hom.naturality S.g).symm
      simpa only [Category.assoc] using
        congrArg (fun k : E.obj (S.X₂.over U) ⟶ S.X₃.restrict U.ι =>
          (e.app S.X₃).inv ≫ E.map s ≫ k) hn
    _ = (e.app S.X₃).inv ≫
        E.map (s ≫ (SheafOfModules.overFunctor B.ringCatSheaf U).map S.g) ≫
          (e.app S.X₃).hom := by
      simp only [Functor.map_comp, Functor.comp_map, Category.assoc]
    _ = 𝟙 (S.X₃.restrict U.ι) := by
      rw [show s ≫ (SheafOfModules.overFunctor B.ringCatSheaf U).map S.g =
        𝟙 (S.X₃.over U) from sectionOverFromLifts_comp C t ht, E.map_id]
      simpa only [Category.id_comp] using (e.app S.X₃).inv_hom_id

/-- Split the actual restricted original row. The only kernel-preservation
step is open restriction, realized by its actual sheaf pushforward functor. -/
def restrictionSplittingFromLifts (hS : S.ShortExact)
    (C : ModuleRankFrameOn S.X₃ U k) (t : Fin k → Γ(S.X₂, U))
    (ht : ∀ j, S.g.app U (t j) = (C.e U le_rfl).symm (Pi.single j 1)) :
    (S.map (Scheme.Modules.restrictFunctor U.ι)).Splitting := by
  letI originalMono : Mono S.f := hS.mono_f
  letI restrictionRightAdjoint :
      (Scheme.Modules.restrictFunctor U.ι).IsRightAdjoint := by
    exact (((Scheme.Modules.overEquiv U).symm.toAdjunction.comp
      (SheafOfModules.PullbackConstruction.adjunction.{0}
        (F := Over.forget U) (S := B.ringCatSheaf.over U)
        (R := B.ringCatSheaf) (𝟙 (B.ringCatSheaf.over U)))).ofNatIsoRight
      (Scheme.Modules.overFunctorEquiv U)).isRightAdjoint
  exact ShortComplex.Splitting.ofExactOfSection
    (S.map (Scheme.Modules.restrictFunctor U.ι))
    (hS.exact.map_of_mono_of_preservesKernel
      (Scheme.Modules.restrictFunctor U.ι) hS.mono_f (by infer_instance))
    (sectionRestrictionFromLifts C t)
    (sectionRestrictionFromLifts_comp C t ht) (by
      change Mono ((Scheme.Modules.restrictFunctor U.ι).map S.f)
      exact @Functor.map_mono _ _ _ _
        (Scheme.Modules.restrictFunctor U.ι)
        (@Functor.preservesMonomorphisms_of_isRightAdjoint _ _ _ _
          (Scheme.Modules.restrictFunctor U.ι) restrictionRightAdjoint)
        _ _ S.f originalMono)

/-- Arbitrary pullback of that SAME restricted row is split. No exactness
instance for this arbitrary pullback is required or asserted. -/
def restrictedPullbackSplittingFromLifts (hS : S.ShortExact)
    (C : ModuleRankFrameOn S.X₃ U k) (t : Fin k → Γ(S.X₂, U))
    (ht : ∀ j, S.g.app U (t j) = (C.e U le_rfl).symm (Pi.single j 1))
    {T : Scheme.{0}} (a : T ⟶ U.toScheme) :
    ((S.map (Scheme.Modules.restrictFunctor U.ι)).map
      (Scheme.Modules.pullback a)).Splitting :=
  (restrictionSplittingFromLifts hS C t ht).map (Scheme.Modules.pullback a)

/-- The split row is also the literal pullback of the original row along
a ≫ U.ι, by the actual restriction/pullback and composition comparisons. -/
def originalPullbackSplittingFromLifts (hS : S.ShortExact)
    (C : ModuleRankFrameOn S.X₃ U k) (t : Fin k → Γ(S.X₂, U))
    (ht : ∀ j, S.g.app U (t j) = (C.e U le_rfl).symm (Pi.single j 1))
    {T : Scheme.{0}} (a : T ⟶ U.toScheme) :
    (S.map (Scheme.Modules.pullback (a ≫ U.ι))).Splitting :=
  (restrictedPullbackSplittingFromLifts hS C t ht a).ofIso
    (S.mapNatIso
      (Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback U.ι)
        (Scheme.Modules.pullback a) ≪≫ Scheme.Modules.pullbackComp a U.ι))

/-- Local existence has NO supplied splitting premise: the genuine finite
frame and original short exact row produce the common local lifts. -/
theorem exists_local_restriction_splitting (hS : S.ShortExact)
    (C : ModuleRankFrameOn S.X₃ U k) (x : B) (hx : x ∈ U) :
    ∃ (V : B.Opens) (_ : V ≤ U), x ∈ V ∧
      Nonempty ((S.map (Scheme.Modules.restrictFunctor V.ι)).Splitting) := by
  classical
  let p : Fin k → Γ(S.X₃, U) :=
    fun j => (C.e U le_rfl).symm (Pi.single j 1)
  letI originalEpi : Epi S.g := hS.epi_g
  obtain ⟨V, hVU, hxV, t, ht⟩ := exists_common_local_lifts S.g U p x hx
  let CV : ModuleRankFrameOn S.X₃ V k := restrictRankFrame C hVU
  have ht' : ∀ j, S.g.app V (t j) = (CV.e V le_rfl).symm (Pi.single j 1) := by
    intro j
    apply (C.e V hVU).injective
    change C.e V hVU (S.g.app V (t j)) =
      C.e V hVU ((C.e V hVU).symm (Pi.single j 1))
    rw [LinearEquiv.apply_symm_apply, ht j]
    ext l
    rw [C.res U V le_rfl hVU]
    simp only [p, LinearEquiv.apply_symm_apply]
    by_cases h : j = l <;> simp [Pi.single_apply, h]
  exact ⟨V, hVU, hxV, ⟨restrictionSplittingFromLifts hS CV t ht'⟩⟩

/-- Every scheme mapping into the resulting neighborhood, in particular
any field-valued point, pulls back this SAME restricted row to a short
exact row. The local splitting is constructed, not supplied. -/
theorem exists_local_restricted_pullback_shortExact (hS : S.ShortExact)
    (C : ModuleRankFrameOn S.X₃ U k) (x : B) (hx : x ∈ U) :
    ∃ (V : B.Opens) (_ : V ≤ U), x ∈ V ∧
      ∀ (T : Scheme.{0}) (a : T ⟶ V.toScheme),
        ((S.map (Scheme.Modules.restrictFunctor V.ι)).map
          (Scheme.Modules.pullback a)).ShortExact := by
  obtain ⟨V, hVU, hxV, ⟨s⟩⟩ := exists_local_restriction_splitting hS C x hx
  exact ⟨V, hVU, hxV, fun T a => (s.map (Scheme.Modules.pullback a)).shortExact⟩

/-- Original-arrow endpoint: arbitrary point pullback is the literal
S.map (pullback (a ≫ V.ι)), not a substitute row with isomorphic terms. -/
theorem exists_local_original_pullback_shortExact (hS : S.ShortExact)
    (C : ModuleRankFrameOn S.X₃ U k) (x : B) (hx : x ∈ U) :
    ∃ (V : B.Opens) (_ : V ≤ U), x ∈ V ∧
      ∀ (T : Scheme.{0}) (a : T ⟶ V.toScheme),
        (S.map (Scheme.Modules.pullback (a ≫ V.ι))).ShortExact := by
  obtain ⟨V, hVU, hxV, ⟨s⟩⟩ := exists_local_restriction_splitting hS C x hx
  refine ⟨V, hVU, hxV, ?_⟩
  intro T a
  exact ((s.map (Scheme.Modules.pullback a)).ofIso
    (S.mapNatIso
      (Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback V.ι)
        (Scheme.Modules.pullback a) ≪≫ Scheme.Modules.pullbackComp a V.ι))).shortExact

end ArithCoh.Archimedean.OrderedFamily.LocalFiltrationSplitting
