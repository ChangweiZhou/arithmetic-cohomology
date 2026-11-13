module

/- Private source-only exact degree-application cut. Not compiled. -/
public import RequestProject.ProjectiveTwists.PNTwist
public import RequestProject.TwistGeneration.ChartMapCore


/-!
# Actual twists of a module sheaf by the canonical projective cocycle

The sections are compatible tuples of actual `F`-sections. Sheafness and the
chart comparisons are proved using actual restrictions and actual sheaf gluing.
The projective specialization uses the existing `coordinatePowerCocycle`; it
does not introduce a second projective twisting line sheaf.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace ArithCoh.Geom
universe u
variable {X : Scheme.{u}} {ι : Type u}
variable (U : ι → X.Opens) (g : ChartCocycle U) (F : X.Modules)

/-- Compatible tuples of actual module sections. -/
def moduleChartSub (W : X.Opens) : AddSubgroup (∀ i, Γ(F, W ⊓ U i)) where
  carrier := {a | ∀ i j, moduleRes F (twoChart_le₁ (U i) (U j) W) (a i) =
    resO (twoChart_le₃ (U i) (U j) W) (g.transition i j) •
      moduleRes F (twoChart_le₂ (U i) (U j) W) (a j)}
  add_mem' := by
    intro a b ha hb i j
    change moduleRes F _ (a i + b i) = resO _ _ • moduleRes F _ (a j + b j)
    rw [map_add, map_add, ha i j, hb i j, smul_add]
  zero_mem' := by intro i j; simp
  neg_mem' := by
    intro a ha i j
    change moduleRes F _ (-a i) = resO _ _ • moduleRes F _ (-a j)
    rw [map_neg, map_neg, ha i j, smul_neg]

abbrev ModuleChartSec (W : X.Opens) : Type u := moduleChartSub U g F W

variable {U g F}
lemma ModuleChartSec.compat {W : X.Opens} (s : ModuleChartSec U g F W) (i j : ι) :
    moduleRes F (twoChart_le₁ (U i) (U j) W) (s.1 i) =
      resO (twoChart_le₃ (U i) (U j) W) (g.transition i j) •
        moduleRes F (twoChart_le₂ (U i) (U j) W) (s.1 j) := s.2 i j

@[ext] lemma ModuleChartSec.ext' {W : X.Opens} {s t : ModuleChartSec U g F W}
    (h : ∀ i, s.1 i = t.1 i) : s = t := Subtype.ext (funext h)

instance (W : X.Opens) : SMul Γ(X, W) (ModuleChartSec U g F W) where
  smul r s := ⟨fun i => resO (inf_le_left : W ⊓ U i ≤ W) r • s.1 i, by
    intro i j
    show moduleRes F (twoChart_le₁ (U i) (U j) W)
        (resO (inf_le_left : W ⊓ U i ≤ W) r • s.1 i) =
      resO (twoChart_le₃ (U i) (U j) W) (g.transition i j) •
        moduleRes F (twoChart_le₂ (U i) (U j) W)
          (resO (inf_le_left : W ⊓ U j ≤ W) r • s.1 j)
    simp only [moduleRes_smul, resO_resO]
    rw [s.compat i j, smul_comm]⟩

@[simp] lemma ModuleChartSec.smul_apply {W : X.Opens} (r : Γ(X, W))
    (s : ModuleChartSec U g F W) (i : ι) :
    (r • s).1 i = resO (inf_le_left : W ⊓ U i ≤ W) r • s.1 i := rfl

instance (W : X.Opens) : Module Γ(X, W) (ModuleChartSec U g F W) where
  one_smul s := by
    apply ModuleChartSec.ext'; intro i
    change resO (inf_le_left : W ⊓ U i ≤ W) (1 : Γ(X, W)) • s.1 i = s.1 i
    rw [map_one, one_smul]
  mul_smul r r' s := by
    apply ModuleChartSec.ext'; intro i
    change resO (inf_le_left : W ⊓ U i ≤ W) (r * r') • s.1 i =
      resO (inf_le_left : W ⊓ U i ≤ W) r • (resO (inf_le_left : W ⊓ U i ≤ W) r' • s.1 i)
    rw [map_mul, mul_smul]
  smul_zero r := by
    apply ModuleChartSec.ext'; intro i
    change resO (inf_le_left : W ⊓ U i ≤ W) r • (0 : Γ(F, W ⊓ U i)) = 0
    exact smul_zero _
  smul_add r s t := by
    apply ModuleChartSec.ext'; intro i
    change resO (inf_le_left : W ⊓ U i ≤ W) r • (s.1 i + t.1 i) =
      resO (inf_le_left : W ⊓ U i ≤ W) r • s.1 i + resO (inf_le_left : W ⊓ U i ≤ W) r • t.1 i
    exact smul_add _ _ _
  add_smul r r' s := by
    apply ModuleChartSec.ext'; intro i
    change resO (inf_le_left : W ⊓ U i ≤ W) (r + r') • s.1 i =
      resO (inf_le_left : W ⊓ U i ≤ W) r • s.1 i + resO (inf_le_left : W ⊓ U i ≤ W) r' • s.1 i
    rw [map_add, add_smul]
  zero_smul s := by
    apply ModuleChartSec.ext'; intro i
    change resO (inf_le_left : W ⊓ U i ≤ W) (0 : Γ(X, W)) • s.1 i = 0
    rw [map_zero, zero_smul]

/-- Restrictions of the twisted module are componentwise actual restrictions. -/
def moduleChartRes {W W' : X.Opens} (h : W' ≤ W) :
    ModuleChartSec U g F W →+ ModuleChartSec U g F W' where
  toFun s := ⟨fun i => moduleRes F (inf_le_inf_right (U i) h) (s.1 i), by
    intro i j
    have hh := congrArg (moduleRes F (inf_le_inf_right (U i ⊓ U j) h)) (s.compat i j)
    show moduleRes F _ (moduleRes F _ (s.1 i)) =
      resO _ _ • moduleRes F _ (moduleRes F _ (s.1 j))
    simpa only [moduleRes_smul, moduleRes_comp, resO_resO] using hh⟩
  map_zero' := by apply ModuleChartSec.ext'; intro i; exact map_zero _
  map_add' s t := by apply ModuleChartSec.ext'; intro i; exact map_add _ _ _

@[simp] lemma moduleChartRes_apply {W W' : X.Opens} (h : W' ≤ W)
    (s : ModuleChartSec U g F W) (i : ι) :
    (moduleChartRes h s).1 i = moduleRes F (inf_le_inf_right (U i) h) (s.1 i) := rfl

variable (U g F)
def moduleChartPresheaf : TopCat.Presheaf Ab X where
  obj W := AddCommGrpCat.of (ModuleChartSec U g F W.unop)
  map f := AddCommGrpCat.ofHom (moduleChartRes f.unop.le)
  map_id W := by ext s i; simp
  map_comp f f' := by ext s i; simp

/-- Sheafness follows by gluing each coordinate in the actual sheaf `F`. -/
theorem moduleChart_isSheaf : (moduleChartPresheaf U g F).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro κ Ws sf hcompat
  have sfc : ∀ a b,
      moduleChartRes (g := g) (inf_le_left : Ws a ⊓ Ws b ≤ Ws a) (sf a) =
        moduleChartRes (g := g) (inf_le_right : Ws a ⊓ Ws b ≤ Ws b) (sf b) := hcompat
  have hle : ∀ (Z : X.Opens) a b,
      (Ws a ⊓ Z) ⊓ (Ws b ⊓ Z) ≤ (Ws a ⊓ Ws b) ⊓ Z := fun Z a b =>
    le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
      (inf_le_left.trans inf_le_right)
  have hcov : ∀ Z : X.Opens, (⨆ a, Ws a) ⊓ Z ≤ ⨆ a, (Ws a ⊓ Z) := fun Z => by
    rw [iSup_inf_eq]
  have component_gluing : ∀ i, ∃! A : Γ(F, (⨆ a, Ws a) ⊓ U i),
      ∀ a, moduleRes F (inf_le_inf_right (U i) (le_iSup Ws a)) A = (sf a).1 i := by
    intro i
    exact TopCat.Sheaf.existsUnique_gluing' ⟨F.presheaf, F.isSheaf⟩
      (fun a => Ws a ⊓ U i) ((⨆ a, Ws a) ⊓ U i)
      (fun a => homOfLE (inf_le_inf_right (U i) (le_iSup Ws a))) (hcov (U i))
      (fun a => (sf a).1 i) (by
        intro a b
        have hh := congrArg (fun s => moduleRes F (hle (U i) a b) (s.1 i)) (sfc a b)
        simpa only [moduleChartRes_apply, moduleRes_comp] using hh)
  choose A hA hAu using component_gluing
  have hAA : ∀ i j,
      moduleRes F (twoChart_le₁ (U i) (U j) (⨆ a, Ws a)) (A i) =
        resO (twoChart_le₃ (U i) (U j) (⨆ a, Ws a)) (g.transition i j) •
          moduleRes F (twoChart_le₂ (U i) (U j) (⨆ a, Ws a)) (A j) := by
    intro i j
    refine TopCat.Sheaf.eq_of_locally_eq' ⟨F.presheaf, F.isSheaf⟩
      (fun a => Ws a ⊓ (U i ⊓ U j)) ((⨆ a, Ws a) ⊓ (U i ⊓ U j))
      (fun a => homOfLE (inf_le_inf_right _ (le_iSup Ws a))) (hcov _) _ _ (fun a => ?_)
    change moduleRes F _ (moduleRes F _ (A i)) =
      moduleRes F _ (resO _ _ • moduleRes F _ (A j))
    have hi := congrArg (moduleRes F (twoChart_le₁ (U i) (U j) (Ws a))) (hA i a)
    have hj := congrArg (moduleRes F (twoChart_le₂ (U i) (U j) (Ws a))) (hA j a)
    simp only [moduleRes_comp] at hi hj
    simp only [moduleRes_smul, moduleRes_comp, resO_resO]
    rw [hi, hj, (sf a).compat i j]
  refine ⟨(⟨A, hAA⟩ : ModuleChartSec U g F (⨆ a, Ws a)), fun a => ?_, fun s hs => ?_⟩
  · change moduleChartRes (le_iSup Ws a) _ = sf a
    exact ModuleChartSec.ext' (fun i => hA i a)
  · have hs' : ∀ a, moduleChartRes (g := g) (le_iSup Ws a) s = sf a := hs
    exact ModuleChartSec.ext'
      (fun i => hAu i (s.1 i) (fun a => congrArg (fun t => t.1 i) (hs' a)))

instance moduleChartModuleInst (W : (X.Opens)ᵒᵖ) :
    Module (X.ringCatSheaf.val.obj W) ((moduleChartPresheaf U g F).obj W) :=
  inferInstanceAs (Module Γ(X, W.unop) (ModuleChartSec U g F W.unop))

def moduleChartPresheafOfModules : PresheafOfModules X.ringCatSheaf.val :=
  PresheafOfModules.ofPresheaf (moduleChartPresheaf U g F) (by
    intro W W' f r m
    apply ModuleChartSec.ext'
    intro i
    change moduleRes F (inf_le_inf_right (U i) f.unop.le)
        (resO (inf_le_left : W.unop ⊓ U i ≤ W.unop) r • m.1 i) =
      resO (inf_le_left : W'.unop ⊓ U i ≤ W'.unop) (resO f.unop.le r) •
        moduleRes F (inf_le_inf_right (U i) f.unop.le) (m.1 i)
    simp only [moduleRes_smul, resO_resO])

/-- An actual sheaf of modules with the prescribed scalar cocycle. -/
def moduleChartModule : X.Modules where
  val := moduleChartPresheafOfModules U g F
  isSheaf := moduleChart_isSheaf U g F

variable {U}
/-- On a chart, the twisted module has the actual sections of `F` as its coordinates. -/
def moduleChartSections (i : ι) {W : X.Opens} (hW : W ≤ U i) :
    ModuleChartSec U g F W ≃ₗ[Γ(X, W)] Γ(F, W) where
  toFun s := moduleRes F (le_inf le_rfl hW) (s.1 i)
  invFun c := ⟨fun j =>
      resO (le_inf inf_le_right (inf_le_left.trans hW)) (g.transition j i) •
        moduleRes F inf_le_left c, by
    intro j k
    show moduleRes F _ (resO _ _ • moduleRes F _ c) =
      resO _ _ • moduleRes F _ (resO _ _ • moduleRes F _ c)
    simp only [moduleRes_smul, moduleRes_comp, resO_resO]
    rw [← mul_smul, g.composition j k i (W ⊓ (U j ⊓ U k))
      (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)
      (inf_le_left.trans hW)]⟩
  map_add' s t := map_add _ _ _
  map_smul' r s := by
    change moduleRes F (le_inf le_rfl hW)
        (resO (inf_le_left : W ⊓ U i ≤ W) r • s.1 i) =
      r • moduleRes F (le_inf le_rfl hW) (s.1 i)
    simp only [moduleRes_smul, resO_resO, resO_refl]
  left_inv s := by
    apply ModuleChartSec.ext'
    intro j
    have hc := congrArg (moduleRes F (le_inf inf_le_left
      (le_inf inf_le_right (inf_le_left.trans hW)) : W ⊓ U j ≤ W ⊓ (U j ⊓ U i)))
      (s.compat j i)
    simp only [moduleRes_smul, moduleRes_comp, moduleRes_refl, resO_resO] at hc
    change resO _ _ • moduleRes F _ (moduleRes F _ (s.1 i)) = s.1 j
    simpa only [moduleRes_comp] using hc.symm
  right_inv c := by
    change moduleRes F _ (resO _ (g.transition i i) • moduleRes F _ c) = c
    simp only [moduleRes_smul, moduleRes_comp, moduleRes_refl, resO_resO]
    rw [g.identity i W hW, one_smul]

@[simp] lemma moduleChartSections_apply (i : ι) {W : X.Opens} (hW : W ≤ U i)
    (s : ModuleChartSec U g F W) :
    moduleChartSections g F i hW s = moduleRes F (le_inf le_rfl hW) (s.1 i) := rfl

lemma moduleChartSections_res (i : ι) {W W' : X.Opens} (hW : W ≤ U i) (h : W' ≤ W)
    (s : ModuleChartSec U g F W) :
    moduleChartSections g F i (h.trans hW) (moduleChartRes h s) =
      moduleRes F h (moduleChartSections g F i hW s) := by
  simp only [moduleChartSections_apply, moduleChartRes_apply, moduleRes_comp]

lemma moduleChartSections_transition (i j : ι) {W : X.Opens} (hW : W ≤ U i ⊓ U j)
    (s : ModuleChartSec U g F W) :
    moduleChartSections g F i (hW.trans inf_le_left) s =
      resO hW (g.transition i j) • moduleChartSections g F j (hW.trans inf_le_right) s := by
  have hc := congrArg (moduleRes F (le_inf le_rfl hW : W ≤ W ⊓ (U i ⊓ U j)))
    (s.compat i j)
  simpa only [moduleRes_smul, moduleRes_comp, resO_resO] using hc

/-- Actual sectionwise chart comparison after scheme restriction. -/
def moduleChartRestrictApp (i : ι) (W' : (U i).toScheme.Opens) :
    Γ((moduleChartModule U g F).restrict (U i).ι, W') ≃ₗ[Γ((U i).toScheme, W')]
      Γ(F.restrict (U i).ι, W') where
  toFun s := moduleChartSections g F i ((U i).ι_image_le W') s
  invFun c := (moduleChartSections g F i ((U i).ι_image_le W')).symm c
  map_add' s t := map_add _ _ _
  map_smul' r s := by
    change moduleChartSections g F i _
      ((((U i).ι.appIso W').inv r : Γ(X, (U i).ι ''ᵁ W')) •
        (show ModuleChartSec U g F ((U i).ι ''ᵁ W') from s)) =
      ((U i).ι.appIso W').inv r •
        (show Γ(F, (U i).ι ''ᵁ W') from moduleChartSections g F i _ s)
    exact map_smul _ _ _
  left_inv s := LinearEquiv.symm_apply_apply _ _
  right_inv c := LinearEquiv.apply_symm_apply _ _

/-- The twist is locally isomorphic to the actual restricted sheaf `F`. -/
def moduleChartRestrictIso (i : ι) :
    (moduleChartModule U g F).restrict (U i).ι ≅ F.restrict (U i).ι :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun W' => (moduleChartRestrictApp g F i W'.unop).toModuleIso)
      (by
        intro W₁ W₂ f
        ext s
        exact moduleChartSections_res g F i ((U i).ι_image_le W₁.unop)
          ((U i).ι.opensFunctor.map f.unop).le s))

variable (U)
/-- A compatible coefficient family gives an actual global section of the twist. -/
def moduleChartGlobalOfCompatible (t : ∀ i, Γ(F, U i))
    (ht : ∀ i j, moduleRes F inf_le_left (t i) =
      g.transition i j • moduleRes F inf_le_right (t j)) :
    Γ(moduleChartModule U g F, ⊤) :=
  ⟨fun i => moduleRes F inf_le_right (t i), by
    intro i j
    have hh := congrArg (moduleRes F (twoChart_le₃ (U i) (U j) ⊤)) (ht i j)
    simpa only [moduleRes_comp, moduleRes_smul] using hh⟩

/-- The global coefficient constructor has exactly the prescribed chart coordinates. -/
@[simp] lemma moduleChartGlobalOfCompatible_coordinate (t : ∀ i, Γ(F, U i))
    (ht : ∀ i j, moduleRes F inf_le_left (t i) =
      g.transition i j • moduleRes F inf_le_right (t j)) (i : ι) :
    moduleChartSections g F i le_rfl
      ((moduleChartModule U g F).presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op
        (moduleChartGlobalOfCompatible U g F t ht)) = t i := by
  change moduleRes F _ (moduleRes F _ (moduleRes F _ (t i))) = t i
  simp only [moduleRes_comp, moduleRes_refl]

end ArithCoh.Geom

namespace ArithCoh.Projective
open ArithCoh.Geom
variable (R : Type) [CommRing R] (N : ℕ) (F : (space R N).Modules)

/-- The actual module sheaf `F(n)`, glued with the canonical projective ratio cocycle. -/
def PNTwistedModule (n : ℤ) : (space R N).Modules :=
  moduleChartModule (standardOpen R N) (coordinatePowerCocycle R N n) F

/-- The canonical `X_j^n`-frame identifies local twisted sections with local `F`-sections. -/
abbrev twistedModuleChartSections (n : ℤ) (j : Fin (N + 1))
    {W : (space R N).Opens} (hj : W ≤ standardOpen R N j) :
    Γ(PNTwistedModule R N F n, W) ≃ₗ[Γ(space R N, W)] Γ(F, W) :=
  moduleChartSections (coordinatePowerCocycle R N n) F j hj

/-- A genuine isomorphism of the actual restricted module sheaves. -/
def PNTwistedModule_restrict (n : ℤ) (j : Fin (N + 1)) :
    (PNTwistedModule R N F n).restrict (standardOpen R N j).ι ≅
      F.restrict (standardOpen R N j).ι :=
  moduleChartRestrictIso (coordinatePowerCocycle R N n) F j

variable (m : ℕ) (t : ∀ j, Γ(F, standardOpen R N j))
  (ht : ∀ j k, moduleRes F inf_le_left (t j) =
    coordinateRatio R N j k ^ m • moduleRes F inf_le_right (t k))

include ht in
lemma twistedModule_positive_compatible (j k : Fin (N + 1)) :
    moduleRes F inf_le_left (t j) =
      (coordinatePowerCocycle R N (m : ℤ)).transition j k •
        moduleRes F inf_le_right (t k) := by
  simpa only [coordinatePowerCocycle, zpow_natCast, Units.val_pow_eq_pow_val]
    using ht j k

/-- A compatible positive-power tuple yields an actual global section of `F(m)`. -/
def twistedModuleGlobalOfCompatible : Γ(PNTwistedModule R N F (m : ℤ), ⊤) :=
  moduleChartGlobalOfCompatible (standardOpen R N) (coordinatePowerCocycle R N (m : ℤ))
    F t (twistedModule_positive_compatible R N F m t ht)

/-- Its actual restriction has exactly coefficient `t_j` in the canonical chart frame. -/
@[simp] lemma twistedModuleGlobalOfCompatible_coordinate (j : Fin (N + 1)) :
    twistedModuleChartSections R N F (m : ℤ) j le_rfl
      ((PNTwistedModule R N F (m : ℤ)).presheaf.map
        (homOfLE (le_top : standardOpen R N j ≤ ⊤)).op
        (twistedModuleGlobalOfCompatible R N F m t ht)) = t j :=
  moduleChartGlobalOfCompatible_coordinate (standardOpen R N)
    (coordinatePowerCocycle R N (m : ℤ)) F t
    (twistedModule_positive_compatible R N F m t ht) j

end ArithCoh.Projective
