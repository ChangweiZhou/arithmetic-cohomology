module

public import RequestProject.ProjectiveFiniteness.ModuleSections
public import RequestProject.TwistGeneration.TwistedModule
public import RequestProject.TwistGeneration.FiniteTwistSums
public import RequestProject.TwistGeneration.KernelLinearSequences
public import RequestProject.PNCohomology.PNMain
public import RequestProject.PNCohomology.TwistResolution

/-!
# The twist functor `F ↦ F(n)` and its exactness

The repository's twist of a module sheaf by a chart cocycle `g` is `moduleChartModule U g F`. On
projective space with the coordinate cocycle it is `PNTwistedModule R N F n = F(n)`. Its sections
are compatible tuples of sections of `F`.

* `moduleChartMap`, `twistFunctor`: the twist acts on morphisms componentwise, giving an additive
  functor `X.Modules ⥤ X.Modules`.
* **`twistFunctor_shortExact`.** The twist functor is exact on short exact sequences. Injectivity and
  middle exactness hold componentwise on sections, and local surjectivity holds in each chart, where
  the twist is the original sheaf (`moduleChartSections`). This uses the sectionwise criteria of
  `ModuleSections`.
* **`chartOfChartIso`.** Twisting a chart line bundle multiplies cocycles:
  `moduleChartModule U g (chartModule U g') ≅ chartModule U (g g')`, through each chart coordinate.
* `PNTwistFunctor`, **`PNTwistedModule_PNTwist`**: `O(a)(n) ≅ O(a + n)`.
* `twistedTwistSumIso`: the twist of a finite sum of twists is the sum of the shifted twists.
* `biproduct_cohomology_subsingleton`, `pnTwist_Hq_subsingleton`, **`twistedTwistSum_Hq_subsingleton`**:
  `H^q(ℙᴺ, (⊕ O(b_a))(n)) = 0` for `q > 0`, given `b_a + n > -(N + 1)` in the top degree `q = N`.
  This uses the existing computation of `H^q(ℙᴺ, O(m))` (`PNMain`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ArithCoh.Geom ArithCoh.Projective

namespace ArithCoh.ProjectiveFiniteness

/-- Morphisms of modules commute with restriction. -/
lemma hom_app_moduleRes {X : Scheme.{0}} {M F : X.Modules} (χ : M ⟶ F) {W W' : X.Opens}
    (h : W' ≤ W) (s : Γ(M, W)) : χ.app W' (moduleRes M h s) = moduleRes F h (χ.app W s) :=
  ConcreteCategory.congr_hom (χ.mapPresheaf.naturality (homOfLE h).op) s

section ChartTwist

variable {X : Scheme.{0}} {ι : Type} {U : ι → X.Opens} (g : ChartCocycle U)

/-- The twist of a morphism acts componentwise on compatible tuples. -/
def moduleChartSecMap {F G : X.Modules} (φ : F ⟶ G) (W : X.Opens) :
    ModuleChartSec U g F W →ₗ[Γ(X, W)] ModuleChartSec U g G W where
  toFun s := ⟨fun i => φ.app (W ⊓ U i) (s.1 i), by
    intro i j
    show moduleRes G _ (φ.app _ (s.1 i)) = resO _ _ • moduleRes G _ (φ.app _ (s.1 j))
    rw [← hom_app_moduleRes, ← hom_app_moduleRes, s.compat i j, Scheme.Modules.Hom.app_smul]⟩
  map_add' s t := ModuleChartSec.ext' fun i => map_add _ _ _
  map_smul' r s := ModuleChartSec.ext' fun i => Scheme.Modules.Hom.app_smul φ _ _

@[simp] lemma moduleChartSecMap_apply {F G : X.Modules} (φ : F ⟶ G) (W : X.Opens)
    (s : ModuleChartSec U g F W) (i : ι) :
    (moduleChartSecMap g φ W s).1 i = φ.app (W ⊓ U i) (s.1 i) := rfl

/-- **The twist of a morphism of modules.** -/
def moduleChartMap {F G : X.Modules} (φ : F ⟶ G) :
    moduleChartModule U g F ⟶ moduleChartModule U g G :=
  ⟨{ app := fun W => ModuleCat.ofHom (moduleChartSecMap g φ W.unop)
     naturality := fun {W W'} f => by
       ext s
       apply ModuleChartSec.ext'
       intro i
       exact hom_app_moduleRes φ (inf_le_inf_right (U i) f.unop.le) (s.1 i) }⟩

lemma moduleChartMap_app {F G : X.Modules} (φ : F ⟶ G) (W : X.Opens)
    (s : ModuleChartSec U g F W) : (moduleChartMap g φ).app W s = moduleChartSecMap g φ W s :=
  rfl

variable (U) in
/-- **The twist functor** `F ↦ F ⊗ L_g` of a chart cocycle `g`. -/
def twistFunctor : X.Modules ⥤ X.Modules where
  obj F := moduleChartModule U g F
  map φ := moduleChartMap g φ
  map_id F := by
    ext W s
    apply ModuleChartSec.ext'
    intro i
    rfl
  map_comp φ ψ := by
    ext W s
    apply ModuleChartSec.ext'
    intro i
    rfl

instance twistFunctor_additive : (twistFunctor U g).Additive where
  map_add {F G φ ψ} := by
    ext W s
    apply ModuleChartSec.ext'
    intro i
    rfl

/-- The chart coordinates intertwine the twisted morphism with the original one. -/
lemma moduleChartSections_twist {F G : X.Modules} (φ : F ⟶ G) (i : ι) {W : X.Opens}
    (hW : W ≤ U i) (s : ModuleChartSec U g F W) :
    moduleChartSections g G i hW (moduleChartSecMap g φ W s) =
      φ.app W (moduleChartSections g F i hW s) := by
  simp only [moduleChartSections_apply, moduleChartSecMap_apply]
  exact (hom_app_moduleRes φ (le_inf le_rfl hW) (s.1 i)).symm

/-- **The twist functor is exact.** -/
theorem twistFunctor_shortExact (hU : (⨆ i, U i) = ⊤) {S : ShortComplex X.Modules}
    (hS : S.ShortExact) : (S.map (twistFunctor U g)).ShortExact := by
  haveI := hS.mono_f
  haveI := hS.epi_g
  apply shortExact_of_sections
  · intro W s t hst
    apply ModuleChartSec.ext'
    intro i
    have := congrArg (fun z : ModuleChartSec U g S.X₂ W => z.1 i) hst
    exact app_injective_of_mono S.f _ this
  · intro W t ht
    have hzero : ∀ i, S.g.app (W ⊓ U i) (t.1 i) = 0 := fun i =>
      congrArg (fun z : ModuleChartSec U g S.X₃ W => z.1 i) ht
    choose a ha using fun i => exists_app_eq_of_shortExact hS (W ⊓ U i) (t.1 i) (hzero i)
    refine ⟨⟨a, ?_⟩, ?_⟩
    · intro i j
      apply app_injective_of_mono S.f
      rw [hom_app_moduleRes, ha i, Scheme.Modules.Hom.app_smul, hom_app_moduleRes, ha j]
      exact t.compat i j
    · apply ModuleChartSec.ext'
      intro i
      exact ha i
  · intro W t x hx
    have hxU : x ∈ ⨆ i, U i := by rw [hU]; trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hxU
    obtain ⟨V, hVWi, hxV, b, hb⟩ :=
      locally_surjective_of_epi S.g (W ⊓ U i) (t.1 i) x ⟨hx, hi⟩
    refine ⟨V, hVWi.trans inf_le_left, hxV,
      (moduleChartSections g S.X₂ i (hVWi.trans inf_le_right)).symm b, ?_⟩
    apply (moduleChartSections g S.X₃ i (hVWi.trans inf_le_right)).injective
    change moduleChartSections g S.X₃ i _ (moduleChartSecMap g S.g V _) =
      moduleChartSections g S.X₃ i _ (moduleChartRes (hVWi.trans inf_le_left) t)
    rw [moduleChartSections_twist, LinearEquiv.apply_symm_apply, hb, moduleChartSections_apply,
      moduleChartRes_apply, moduleRes_comp]

end ChartTwist

section ChartOfChart

variable {X : Scheme.{0}} {ι : Type} {U : ι → X.Opens} {g g' g'' : ChartCocycle U}
  (hg : ∀ i j, g''.transition i j = g.transition i j * g'.transition i j)

include hg in
/-- Sections of the twist of a chart module by another cocycle are chart sections of the product
cocycle, through the coordinate of each chart. -/
def chartOfChartEquiv (W : X.Opens) :
    ModuleChartSec U g (chartModule U g') W ≃ₗ[Γ(X, W)] ChartSec U g'' W where
  toFun s := ⟨fun i => chartSections g' i (inf_le_right : W ⊓ U i ≤ U i) (s.1 i), by
    intro i j
    have h1 := chartSections_res g' i (inf_le_right : W ⊓ U i ≤ U i)
      (twoChart_le₁ (U i) (U j) W) (s.1 i)
    have h2 := chartSections_res g' j (inf_le_right : W ⊓ U j ≤ U j)
      (twoChart_le₂ (U i) (U j) W) (s.1 j)
    have h3 := chartSections_transition g' i j (twoChart_le₃ (U i) (U j) W)
      (chartRes (twoChart_le₂ (U i) (U j) W) (s.1 j))
    have hc := congrArg (chartSections g' i ((twoChart_le₃ (U i) (U j) W).trans inf_le_left))
      (s.compat i j)
    change chartSections g' i _ (chartRes (twoChart_le₁ (U i) (U j) W) (s.1 i)) =
      chartSections g' i _ (resO _ (g.transition i j) •
        chartRes (twoChart_le₂ (U i) (U j) W) (s.1 j)) at hc
    rw [map_smul, h3, h2, h1] at hc
    change resO _ (chartSections g' i _ (s.1 i)) =
      resO _ (g''.transition i j) * resO _ (chartSections g' j _ (s.1 j))
    rw [hc, hg, map_mul, smul_eq_mul, mul_assoc]⟩
  invFun t := ⟨fun i => (chartSections g' i (inf_le_right : W ⊓ U i ≤ U i)).symm (t.1 i), by
    intro i j
    apply (chartSections g' i ((twoChart_le₃ (U i) (U j) W).trans inf_le_left)).injective
    have h1 := chartSections_res g' i (inf_le_right : W ⊓ U i ≤ U i)
      (twoChart_le₁ (U i) (U j) W) ((chartSections g' i inf_le_right).symm (t.1 i))
    have h2 := chartSections_res g' j (inf_le_right : W ⊓ U j ≤ U j)
      (twoChart_le₂ (U i) (U j) W) ((chartSections g' j inf_le_right).symm (t.1 j))
    have h3 := chartSections_transition g' i j (twoChart_le₃ (U i) (U j) W)
      (chartRes (twoChart_le₂ (U i) (U j) W) ((chartSections g' j inf_le_right).symm (t.1 j)))
    change chartSections g' i _ (chartRes (twoChart_le₁ (U i) (U j) W)
        ((chartSections g' i _).symm (t.1 i))) =
      chartSections g' i _ (resO _ (g.transition i j) •
        chartRes (twoChart_le₂ (U i) (U j) W) ((chartSections g' j _).symm (t.1 j)))
    rw [map_smul, h3, h2, h1, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      smul_eq_mul, ← mul_assoc, ← map_mul, ← hg]
    exact t.compat i j⟩
  map_add' s t := ChartSec.ext' fun i => map_add _ _ _
  map_smul' r s := ChartSec.ext' fun i => by
    change chartSections g' i (inf_le_right : W ⊓ U i ≤ U i)
        (resO (inf_le_left : W ⊓ U i ≤ W) r • s.1 i) =
      resO inf_le_left r * chartSections g' i _ (s.1 i)
    rw [map_smul, smul_eq_mul]
  left_inv s := ModuleChartSec.ext' fun i => LinearEquiv.symm_apply_apply _ _
  right_inv t := ChartSec.ext' fun i => LinearEquiv.apply_symm_apply _ _

include hg in
/-- **Twisting a chart line bundle multiplies cocycles:**
`moduleChartModule U g (chartModule U g') ≅ chartModule U (g g')`. -/
def chartOfChartIso : moduleChartModule U g (chartModule U g') ≅ chartModule U g'' :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun W => (chartOfChartEquiv hg W.unop).toModuleIso)
      (by
        intro W₁ W₂ f
        ext s
        apply ChartSec.ext'
        intro i
        change chartSections g' i _ (chartRes (inf_le_inf_right (U i) f.unop.le) (s.1 i)) =
          resO (inf_le_inf_right (U i) f.unop.le) (chartSections g' i _ (s.1 i))
        rw [← chartSections_res]))

end ChartOfChart

section Projective

open ArithCoh.TwistGeneration ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.PNCoh

local instance twistFunctorHasFiniteBiproducts (X : Scheme.{0}) :
    HasFiniteBiproducts X.Modules := HasFiniteBiproducts.of_hasFiniteProducts

variable (R : Type) [CommRing R] (N : ℕ)

/-- **The projective twist functor** `F ↦ F(n)`, whose objects are the existing `PNTwistedModule`. -/
abbrev PNTwistFunctor (n : ℤ) : (space R N).Modules ⥤ (space R N).Modules :=
  twistFunctor (standardOpen R N) (coordinatePowerCocycle R N n)

@[simp] lemma PNTwistFunctor_obj (F : (space R N).Modules) (n : ℤ) :
    (PNTwistFunctor R N n).obj F = PNTwistedModule R N F n := rfl

lemma coordinatePowerCocycle_add (a n : ℤ) (i j : Fin (N + 1)) :
    (coordinatePowerCocycle R N (a + n)).transition i j =
      (coordinatePowerCocycle R N n).transition i j *
        (coordinatePowerCocycle R N a).transition i j := by
  change Units.val (coordinateRatioUnit R N i j ^ (a + n)) =
    Units.val (coordinateRatioUnit R N i j ^ n) * Units.val (coordinateRatioUnit R N i j ^ a)
  rw [zpow_add, Units.val_mul, mul_comm]

/-- **`O(a)(n) ≅ O(a + n)`.** -/
def PNTwistedModule_PNTwist (a n : ℤ) :
    PNTwistedModule R N (PNTwist R N a) n ≅ PNTwist R N (a + n) :=
  chartOfChartIso (coordinatePowerCocycle_add R N a n)

/-- The twist of a finite sum of twists is the sum of the shifted twists. -/
def twistedTwistSumIso {A : Type} [Fintype A] (b : A → ℤ) (n : ℤ) :
    PNTwistedModule R N (twistSum R N b) n ≅ ⨁ (fun a => PNTwist R N (b a + n)) :=
  (PNTwistFunctor R N n).mapIso (biproduct.isoCoproduct _).symm ≪≫
    (PNTwistFunctor R N n).mapBiproduct _ ≪≫
    biproduct.mapIso (fun a => PNTwistedModule_PNTwist R N (b a) n)

set_option maxHeartbeats 800000 in
/-- Cohomology of a finite biproduct vanishes when it vanishes on every summand: the sum of the
cohomology maps of the inclusions is onto. -/
theorem biproduct_cohomology_subsingleton {X : Scheme.{0}} {S : Type} [CommRing S]
    (φ : S →+* Γ(X, ⊤)) {A : Type} [Fintype A] (F : A → X.Modules) (q : ℕ)
    (hF : ∀ a, Subsingleton (HR φ (F a) q)) : Subsingleton (HR φ (⨁ F) q) := by
  classical
  let g : (∀ a, HR φ (F a) q) →ₗ[S] HR φ (⨁ F) q :=
    ∑ a, (cohomologyLinearMap φ (biproduct.ι F a) q).comp (LinearMap.proj a)
  have hg : ∀ x, g (fun a => cohomologyLinearMap φ (biproduct.π F a) q x) = x := by
    intro x
    change (∑ a, (cohomologyLinearMap φ (biproduct.ι F a) q).comp
      (LinearMap.proj a)) _ = x
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      cohomologyLinearMap_apply]
    simp_rw [← H'map_comp, ← Functor.map_comp]
    rw [← H'map_sum, ← Functor.map_sum, biproduct.total, CategoryTheory.Functor.map_id,
      H'map_id]
  have key : ∀ x : HR φ (⨁ F) q, x = 0 := by
    intro x
    rw [← hg x]
    have h0 : (fun a => cohomologyLinearMap φ (biproduct.π F a) q x) = 0 :=
      funext fun a => Subsingleton.elim _ _
    rw [h0, map_zero]
  exact ⟨fun x y => (key x).trans (key y).symm⟩

/-- `H^q(ℙᴺ, O(m)) = 0` for `q > 0`, except in the top degree `q = N` with `m ≤ -(N + 1)`. -/
theorem pnTwist_Hq_subsingleton (hN : 0 < N) (m : ℤ) {q : ℕ} (hq : 0 < q)
    (hm : q = N → -((N : ℤ) + 1) < m) :
    Subsingleton (HR (baseHom (structureMap R N)) (PNTwist R N m) q) := by
  rcases lt_trichotomy q N with h | rfl | h
  · exact pn_sheafHq_subsingleton_middle m hq h
  · exact pn_sheafHN_subsingleton hN m (hm rfl)
  · exact pn_sheafHq_subsingleton_gt_dim m h

/-- **Twisted sums of twists are acyclic** in positive degrees, given the top-degree bound. -/
theorem twistedTwistSum_Hq_subsingleton (hN : 0 < N) {A : Type} [Fintype A] (b : A → ℤ)
    (n : ℤ) {q : ℕ} (hq : 0 < q) (hb : q = N → ∀ a, -((N : ℤ) + 1) < b a + n) :
    Subsingleton (HR (baseHom (structureMap R N)) (PNTwistedModule R N (twistSum R N b) n) q) := by
  haveI := biproduct_cohomology_subsingleton (baseHom (structureMap R N))
    (fun a => PNTwist R N (b a + n)) q
    (fun a => pnTwist_Hq_subsingleton R N hN (b a + n) hq (fun h => hb h a))
  exact (HR_linearEquiv_of_iso (baseHom (structureMap R N)) (twistedTwistSumIso R N b n) q)
    |>.toEquiv.subsingleton

end Projective

end ArithCoh.ProjectiveFiniteness
