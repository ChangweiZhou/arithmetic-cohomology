module

public import RequestProject.RelativeCanonical.ModuleRankFramesCore
public import RequestProject.RelativeCanonical.PullbackUnit

@[expose] public section

/-!
# Projection normalization for the original finite-free frames

The section coordinates of `moduleRankFrameOfRestrictionIso` are defined on
the over-open site.  The final theorem identifies their coordinate morphisms
with the projections of the actual restriction frame.  The same coproduct
calculation also identifies projections after actual scheme pullback.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace ArithCoh.RelativeCanonical

section Sites

variable {D E : Type} [Category.{0} D] [Category.{0} E]
variable {J : GrothendieckTopology D} {K : GrothendieckTopology E}
variable (R : Sheaf J RingCat.{0}) (S : Sheaf K RingCat.{0})
variable [HasWeakSheafify J AddCommGrpCat.{0}]
variable [HasWeakSheafify K AddCommGrpCat.{0}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{0}]
variable [K.WEqualsLocallyBijective AddCommGrpCat.{0}]
variable [J.HasSheafCompose (forget₂ RingCat.{0} AddCommGrpCat.{0})]
variable [K.HasSheafCompose (forget₂ RingCat.{0} AddCommGrpCat.{0})]

local instance : HasFiniteBiproducts (SheafOfModules.{0} R) :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- The original finite-free projection has the expected coproduct entries. -/
@[reassoc (attr := simp)]
theorem ιFree_freeSheafProjection (n : ℕ) (i j : Fin n) :
    SheafOfModules.ιFree (R := R) i ≫ freeSheafProjection R n j =
      if i = j then 𝟙 (SheafOfModules.unit R) else 0 := by
  classical
  by_cases h : i = j
  · subst j
    simp [SheafOfModules.ιFree, freeSheafProjection, biproductIso, biproduct.ι_π_self]
  · simp [SheafOfModules.ιFree, freeSheafProjection, biproductIso,
      biproduct.ι_π_ne _ h, h]

/-- The actual coproduct comparison preserves the actual coordinate
projections whenever the functor preserves zero morphisms. -/
theorem freeCoproductComparison_projection (n : ℕ)
    (G : SheafOfModules.{0} R ⥤ SheafOfModules.{0} S)
    [G.PreservesZeroMorphisms]
    [PreservesColimitsOfShape (Discrete (Fin n)) G]
    (e : G.obj (SheafOfModules.unit R) ≅ SheafOfModules.unit S)
    (j : Fin n) :
    ((asIso (sigmaComparison G (fun _ : Fin n => SheafOfModules.unit R))).symm ≪≫
      Sigma.mapIso (fun _ : Fin n => e)).hom ≫ freeSheafProjection S n j =
        G.map (freeSheafProjection R n j) ≫ e.hom := by
  let P := (asIso (sigmaComparison G
    (fun _ : Fin n => SheafOfModules.unit R))).symm ≪≫
      Sigma.mapIso (fun _ : Fin n => e)
  have hι (i : Fin n) : G.map (SheafOfModules.ιFree i) ≫ P.hom =
      e.hom ≫ SheafOfModules.ιFree i := by
    simp [P, SheafOfModules.ιFree]
  apply Cofan.IsColimit.hom_ext
    (isColimitCofanMkObjOfIsColimit G _ _
      (SheafOfModules.isColimitFreeCofan (R := R) (Fin n)))
  intro i
  change G.map (SheafOfModules.ιFree i) ≫ P.hom ≫ freeSheafProjection S n j =
    G.map (SheafOfModules.ιFree i) ≫ G.map (freeSheafProjection R n j) ≫ e.hom
  rw [← Category.assoc, hι, Category.assoc, ← G.map_comp_assoc]
  rw [ιFree_freeSheafProjection, ιFree_freeSheafProjection]
  by_cases h : i = j <;> simp [h]

end Sites

/-- Actual scheme pullback preserves the original coordinate projections. -/
theorem pullbackObjFreeIso_projection {X Y : Scheme.{0}} (f : X ⟶ Y)
    (n : ℕ) (j : Fin n) :
    (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom (Fin n)).hom ≫
      freeSheafProjection X.ringCatSheaf n j =
    (Scheme.Modules.pullback f).map (freeSheafProjection Y.ringCatSheaf n j) ≫
      (pullbackUnitIso f).hom := by
  letI := (Scheme.Modules.pullbackPushforwardAdjunction f).isLeftAdjoint
  exact freeCoproductComparison_projection Y.ringCatSheaf X.ringCatSheaf n
    (Scheme.Modules.pullback f) (pullbackUnitIso f) j

section OriginalRestriction

variable {X : Scheme.{0}} {F : X.Modules} {U : X.Opens}

local instance (V : X.Opens) :
    HasWeakSheafify ((_root_.Opens.grothendieckTopology X).over V) AddCommGrpCat.{0} :=
  HasSheafify.isRightAdjoint
local instance (V : X.Opens) :
    ((_root_.Opens.grothendieckTopology X).over V).WEqualsLocallyBijective
      AddCommGrpCat.{0} := inferInstance

/-- The old over-site coordinates are projections of the actual original
restriction frame, transported by the already existing over-open equivalence. -/
theorem overFreeIsoOfRestrictIso_projection {n : ℕ}
    (t : F.restrict U.ι ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin n))
    (j : Fin n) :
    (overFreeIsoOfRestrictIso t).hom ≫
      freeSheafProjection (X.ringCatSheaf.over U) n j =
    ((Scheme.Modules.overEquiv U).unitIso.app (F.over U)).hom ≫
      (Scheme.Modules.overEquiv U).inverse.map
        (((Scheme.Modules.overFunctorEquiv U).app F).hom ≫ t.hom ≫
          freeSheafProjection U.toScheme.ringCatSheaf n j) ≫
      (U.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf).hom := by
  have hπ := freeCoproductComparison_projection U.toScheme.ringCatSheaf
    (X.ringCatSheaf.over U) n (Scheme.Modules.overEquiv U).inverse
    (U.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf) j
  simpa only [overFreeIsoOfRestrictIso, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom,
    CategoryTheory.Functor.map_comp, Category.assoc] using
    congrArg
      (fun q => ((Scheme.Modules.overEquiv U).unitIso.app (F.over U)).hom ≫
        (Scheme.Modules.overEquiv U).inverse.map
          (((Scheme.Modules.overFunctorEquiv U).app F).hom ≫ t.hom) ≫ q) hπ

end OriginalRestriction

end ArithCoh.RelativeCanonical
