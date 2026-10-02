/-
Copyright (c) 2025 Joël Riou; 2026 Andrew Yang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou, Andrew Yang

Scoped backport of Mathlib's Topology/Sheaves/{Over,Module}.lean and
AlgebraicGeometry/Modules/Sheaf.lean, adapted to the project's pinned Lean4.28 API.
No scheme, projective space, twist, or cohomology definition is replaced.
-/
module
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.Topology.Sheaves.Over
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
@[expose] public section
noncomputable section
universe u v w
open CategoryTheory Topology

namespace TopologicalSpace.Opens
variable {X : Type u} [TopologicalSpace X] (U : Opens X) {A : Type*} [Category* A]

/-- Actual restriction of a sheaf to an open subspace. -/
def sheafRestrict {X : TopCat.{u}} (U : Opens X) {C : Type v} [Category.{w} C] :
    Sheaf (Opens.grothendieckTopology X) C ⥤ Sheaf (Opens.grothendieckTopology U) C :=
  haveI H : IsOpenEmbedding (TopCat.Hom.hom (TopCat.ofHom ⟨_, continuous_subtype_val⟩)) :=
    U.isOpenEmbedding'
  haveI := H.functor_isContinuous
  H.isOpenMap.functor.sheafPushforwardContinuous C _ _

/-- Membership in the topological Grothendieck topology, unfolded. -/
theorem mem_grothendieckTopology (W : Opens X) (S : Sieve W) :
    S ∈ Opens.grothendieckTopology X W ↔
      ∀ x ∈ W, ∃ (V : Opens X) (f : V ⟶ W), S f ∧ x ∈ V := Iff.rfl

/-- Topological open covers are exactly covers of the terminal site object. -/
theorem coversTop_iff {ι : Type*} (V : ι → Opens X) :
    (Opens.grothendieckTopology X).CoversTop V ↔ IsOpenCover V := by
  constructor
  · intro h
    apply top_unique
    intro x hx
    have cov := h ⊤
    rw [Opens.mem_grothendieckTopology] at cov
    obtain ⟨W, f, ⟨j, ⟨g⟩⟩, hxW⟩ := cov x hx
    exact Opens.mem_iSup.mpr ⟨j, g.le hxW⟩
  · intro h W
    rw [Opens.mem_grothendieckTopology]
    intro x hxW
    have hx : x ∈ iSup V := by rw [h]; trivial
    obtain ⟨j, hxj⟩ := Opens.mem_iSup.mp hx
    exact ⟨W ⊓ V j, homOfLE inf_le_left,
      ⟨j, ⟨homOfLE inf_le_right⟩⟩, ⟨hxW, hxj⟩⟩

variable {U} in
@[simp] lemma mem_overEquivalence_functor_obj {V : Over U} {x : U} :
  x ∈ U.overEquivalence.functor.obj V ↔ x.1 ∈ V.left := .rfl

section grothendieckTopology

instance : U.overEquivalence.functor.IsDenseSubsite
    ((Opens.grothendieckTopology X).over U) (Opens.grothendieckTopology U) where
  functorPushforward_mem_iff {V S} := by
    simp only [Opens.mem_grothendieckTopology, Sieve.mem_functorPushforward_functor]
    constructor
    · intro H x hxV
      obtain ⟨W, f, hW, hxW⟩ := H ⟨x, V.hom.le hxV⟩ hxV
      exact ⟨_, ((U.overEquivalence.symm.toAdjunction.homEquiv _ _ ).symm f).left,
        ⟨_, _, 𝟙 _, hW, rfl⟩, _, hxW, rfl⟩
    · intro H x hxV
      obtain ⟨W, f, ⟨W', hW'V, hWW', hSW'V, rfl⟩, hxW⟩ := H x hxV
      exact ⟨_, U.overEquivalence.functor.map hW'V,
        S.downward_closed hSW'V (U.overEquivalence.unitInv.app W'), hWW'.le hxW⟩

instance : U.overEquivalence.symm.inverse.IsDenseSubsite
      ((Opens.grothendieckTopology X).over U) (Opens.grothendieckTopology U) :=
  inferInstanceAs (U.overEquivalence.functor.IsDenseSubsite ..)

instance : U.overEquivalence.inverse.IsDenseSubsite
      (Opens.grothendieckTopology U) ((Opens.grothendieckTopology X).over U) :=
  inferInstanceAs (U.overEquivalence.symm.functor.IsDenseSubsite ..)

/-- Sheaves on the over category of `U` are equivalent to sheaves on `U` as a topological space. -/
@[simps!] def sheafEquivOver :
    Sheaf ((Opens.grothendieckTopology X).over U) A ≌ Sheaf (Opens.grothendieckTopology U) A :=
  U.overEquivalence.sheafCongr
    ((Opens.grothendieckTopology X).over U) (Opens.grothendieckTopology U) A

/-- `overPullback` and `sheafRestrict` are isomorphic under `sheafEquivOver`. -/
def overPullbackSheafEquivOver {X : TopCat} (U : Opens X) :
    (Opens.grothendieckTopology X).overPullback A U ⋙ U.sheafEquivOver.functor ≅
      U.sheafRestrict := .refl _

instance {X : TopCat} (U : Opens X)
    [((Opens.grothendieckTopology X).overPullback A U).IsRightAdjoint] :
    (U.sheafRestrict (C := A)).IsRightAdjoint :=
  Functor.isRightAdjoint_of_iso U.overPullbackSheafEquivOver

/-- `overPullback` and `sheafRestrict` are isomorphic under `sheafEquivOver`. -/
def sheafRestrictSheafEquivOver {X : TopCat} (U : Opens X) :
    U.sheafRestrict ⋙ U.sheafEquivOver.inverse ≅
      (Opens.grothendieckTopology X).overPullback A U :=
  U.overPullbackSheafEquivOver.isoCompInverse.symm

end grothendieckTopology


end TopologicalSpace.Opens

namespace TopologicalSpace.Opens

variable {X : TopCat.{u}} (U : Opens X) (R : X.Sheaf RingCat.{v})

/-- Sheaves of modules over `R.over U` are equivalent to sheaves of modules over `R |_ U`. -/
def sheafOfModulesEquivOver :
    SheafOfModules.{w} (R.over U) ≌ SheafOfModules.{w} (U.sheafRestrict.obj R) := by
  refine SheafOfModules.pushforwardPushforwardEquivalence (U.overEquivalence.symm)
    (U.overPullbackSheafEquivOver.app _).inv (U.sheafRestrictSheafEquivOver.app _).inv rfl ?_
  ext : 2
  simp [overPullbackSheafEquivOver, sheafRestrictSheafEquivOver, eqToHom_map,
    overEquivalence, sheafRestrict]
  rfl

/-- `sheafOfModulesEquivOver` takes `R.over U` to `R |_ U`. -/
def sheafOfModulesEquivOverUnit (R : X.Sheaf RingCat.{u}) :
    (U.sheafOfModulesEquivOver R).functor.obj (SheafOfModules.unit.{u} _) ≅
      SheafOfModules.unit.{u} _ := .refl _

/-- `sheafOfModulesEquivOver.inverse` takes `R |_ U` to `R.over U`. -/
def sheafOfModulesEquivOverInverseUnit (R : X.Sheaf RingCat.{u}) :
    (U.sheafOfModulesEquivOver R).inverse.obj (SheafOfModules.unit.{u} _) ≅
      SheafOfModules.unit.{u} _ :=
  (U.sheafOfModulesEquivOver R).inverse.mapIso (U.sheafOfModulesEquivOverUnit R).symm ≪≫
    ((U.sheafOfModulesEquivOver R).unitIso.app _).symm

end TopologicalSpace.Opens

namespace SheafOfModules
variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
/-- Actual restriction to the over site, as a functor. -/
abbrev overFunctor (R : Sheaf J RingCat.{u}) (U : C) :
    SheafOfModules.{u} R ⥤ SheafOfModules.{u} (R.over U) :=
  pushforward (𝟙 (R.over U))
end SheafOfModules

/-- Scoped backport of Mathlib ModuleCat/Basic.isoMk.
Original file copyright (c) 2019 Robert A. Spencer, authors Robert A. Spencer and
Markus Himmel, Apache 2.0. This constructor retains the actual module actions. -/
noncomputable def ModuleCat.isoMk {R : Type u} [Ring R] {M N : ModuleCat.{v} R}
    (φ : (forget₂ (ModuleCat R) Ab).obj M ≅ (forget₂ _ _).obj N)
    (hφ : ∀ r, φ.hom ≫ N.smul r = M.smul r ≫ φ.hom) : M ≅ N :=
  LinearEquiv.toModuleIso
    { __ := φ.addCommGroupIsoToAddEquiv
      map_smul' r x := congr($(hφ r) x).symm }

namespace AlgebraicGeometry.Scheme.Modules
open SheafOfModules TopologicalSpace
variable {X Y : Scheme.{u}}
/-- `Scheme.Modules.restrict` along an open immersion `X ⟶ Y` sends `𝒪_Y` to `𝒪_X`. -/
def restrictUnitIso (f : X ⟶ Y) [IsOpenImmersion f] :
    restrict (.unit Y.ringCatSheaf) f ≅ .unit X.ringCatSheaf := by
  refine (fullyFaithfulForget _).preimageIso <| PresheafOfModules.isoMk (fun U ↦ ?_) ?_
  · refine ModuleCat.isoMk
      ((forget₂ CommRingCat RingCat ⋙ forget₂ _ Ab).mapIso (f.appIso U.unop)) ?_
    intro (r : Γ(X, U.unop))
    ext (x : Γ(Y, f ''ᵁ U.unop))
    change r * (f.appIso U.unop).hom x = (f.appIso U.unop).hom ((f.appIso U.unop).inv r * x)
    simp
  · intro U V g
    have : Y.presheaf.map (homOfLE (f.image_mono (leOfHom g.unop))).op ≫
        (f.appIso _).hom = (f.appIso U.unop).hom ≫ X.presheaf.map g := by
      simp [Hom.appIso_hom']
    ext x
    congrm $this x


/-- Sheaves of modules on `𝒪_X` restricted to `U` are equivalent to sheaves of `𝒪_U`-modules. -/
noncomputable
def overEquiv {X : Scheme.{u}} (U : X.Opens) :
    SheafOfModules (X.ringCatSheaf.over U) ≌ (U : Scheme.{u}).Modules :=
  TopologicalSpace.Opens.sheafOfModulesEquivOver _ _


/-- Up to `Scheme.Modules.overEquiv`, `SheafOfModules.overFunctor` is isomorphic to
`Scheme.Modules.restrictFunctor`. -/
noncomputable
def overFunctorEquiv {X : Scheme.{u}} (U : X.Opens) :
    overFunctor X.ringCatSheaf U ⋙ (overEquiv U).functor ≅ restrictFunctor U.ι := by
  have : ((Opens.overEquivalence U).symm.functor ⋙ Over.forget U).IsContinuous
      (Opens.grothendieckTopology ↥U) (Opens.grothendieckTopology ↥X) :=
    Functor.isContinuous_comp _ _ _ (.over (Opens.grothendieckTopology _) U) _
  refine SheafOfModules.pushforwardComp _ _ ≪≫ SheafOfModules.pushforwardCongr ?_
  simp only [CategoryTheory.Functor.map_id, Opposite.op_unop, Opens.ι_appIso, Iso.refl_inv]
  rfl


end AlgebraicGeometry.Scheme.Modules
