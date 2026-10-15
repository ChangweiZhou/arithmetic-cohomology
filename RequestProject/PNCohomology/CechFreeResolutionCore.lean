module

public import RequestProject.SheafCohomology.H0SectionsCore
public import RequestProject.PNCohomology.SheafCechMapCore
public import RequestProject.PNCohomology.CechSystemExactnessCore
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.SplitIfs

/-! Original positive Cech-to-Ext comparison declarations on the existing resolution and cochains.
Verification status is recorded by source-bound receipts under verification/.
This cut does not assert smart-truncation exactness, finite models or signed determinant coherence. -/

@[expose] public section
noncomputable section
universe u u'
namespace ArithCoh.CechRes
open CategoryTheory Limits Opposite TopologicalSpace Finset Abelian
  ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.CechSys
variable {X : TopCat.{u}}

/-- Abelian sheaves on `X`. -/
abbrev Sh (X : TopCat.{u}) := Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}

instance (X : TopCat.{u}) : HasFiniteBiproducts (Sh X) := Abelian.hasFiniteBiproducts

/-- The free abelian sheaf `ℤ[W]`. -/
abbrev fy (W : Opens X) : Sh X := freeYoneda (Opens.grothendieckTopology X) W

/-- The map `ℤ[W'] ⟶ ℤ[W]` for `W' ≤ W`. -/
abbrev fyMap {W W' : Opens X} (h : W' ≤ W) : fy W' ⟶ fy W :=
  (yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
      presheafToSheaf (Opens.grothendieckTopology X) _).map (homOfLE h)

/-- Sections of `G` over `W` as morphisms out of `ℤ[W]`. -/
abbrev sec (W : Opens X) (G : Sh X) : (fy W ⟶ G) ≃+ G.val.obj (op W) := homAddEquivSections W G

lemma sec_apply (W : Opens X) (G : Sh X) (g : fy W ⟶ G) : sec W G g = g.val.app (op W) (gen W) :=
  homAddEquivSections_apply W G g

lemma sec_fyMap {W W' : Opens X} (h : W' ≤ W) (G : Sh X) (g : fy W ⟶ G) :
    sec W' G (fyMap h ≫ g) = sres G h (sec W G g) := by
  rw [sec_apply, sec_apply, Sheaf.comp_val, NatTrans.comp_app, ConcreteCategory.comp_apply]
  erw [freeYoneda_map_gen (homOfLE h)]
  exact ConcreteCategory.congr_hom (g.val.naturality (homOfLE h).op) (gen W)

lemma sec_comp (W : Opens X) {G G' : Sh X} (g : fy W ⟶ G) (f : G ⟶ G') :
    sec W G' (g ≫ f) = f.val.app (op W) (sec W G g) := by
  rw [sec_apply, sec_apply]
  rfl

variable {ι : Type u'} [LinearOrder ι] [Fintype ι] (O : OpenSys X ι)

/-- Index sets of cardinality `p`. -/
abbrev Idx (ι : Type u') (p : ℕ) := {I : Finset ι // I.card = p}

/-- The summands of `K p`. -/
abbrev summand (p : ℕ) (I : Idx ι p) : Sh X := fy (O.O I.1)

/-- **The Čech resolution** `K p = ⨁_{|I| = p} ℤ[O I]`. -/
abbrev K (p : ℕ) : Sh X := ⨁ summand O p

omit [Fintype ι] in
lemma card_erase_idx {p : ℕ} (J : Idx ι (p + 1)) (i : J.1) : (J.1.erase i.1).card = p := by
  rw [card_erase_of_mem i.2, J.2]; rfl

/-- **The Čech differential** on the resolution. -/
def dK (p : ℕ) : K O (p + 1) ⟶ K O p :=
  biproduct.desc fun J => ∑ i ∈ J.1.attach, sgn i.1 (J.1.erase i.1) •
    (fyMap (O.anti (erase_subset i.1 J.1)) ≫ biproduct.ι (summand O p) ⟨_, card_erase_idx J i⟩)

/-- A morphism `K p ⟶ G` as a Čech cochain of cardinality `p`. -/
def toCoch {G : Sh X} (p : ℕ) (g : K O p ⟶ G) : (sys G O).Cochain := fun I =>
  if h : I.card = p then sec _ G (biproduct.ι (summand O p) ⟨I, h⟩ ≫ g) else 0

lemma toCoch_pos {G : Sh X} (p : ℕ) (g : K O p ⟶ G) (I : Finset ι) (h : I.card = p) :
    toCoch O p g I = sec _ G (biproduct.ι (summand O p) ⟨I, h⟩ ≫ g) := dif_pos h

lemma toCoch_conc {G : Sh X} (p : ℕ) (g : K O p ⟶ G) : (sys G O).Conc p (toCoch O p g) :=
  fun _ hI => dif_neg hI

lemma toCoch_add {G : Sh X} (p : ℕ) (g g' : K O p ⟶ G) :
    toCoch O p (g + g') = toCoch O p g + toCoch O p g' := by
  funext I
  simp only [toCoch, Pi.add_apply]
  split_ifs
  · rw [Preadditive.comp_add, map_add]
  · rw [add_zero]

lemma toCoch_comp {G G' : Sh X} (p : ℕ) (g : K O p ⟶ G) (f : G ⟶ G') :
    toCoch O p (g ≫ f) = mapCochain f O (toCoch O p g) := by
  funext I
  simp only [toCoch, mapCochain]
  split_ifs
  · rw [← Category.assoc, sec_comp]
  · rw [map_zero]

lemma toCoch_injective {G : Sh X} (p : ℕ) : Function.Injective (toCoch O p (G := G)) := by
  intro g g' h
  refine biproduct.hom_ext' _ _ fun I => (sec _ G).injective ?_
  have := congrFun h I.1
  rwa [toCoch_pos O p g I.1 I.2, toCoch_pos O p g' I.1 I.2] at this

lemma toCoch_surjective {G : Sh X} (p : ℕ) (c : (sys G O).Cochain) (hc : (sys G O).Conc p c) :
    ∃ g : K O p ⟶ G, toCoch O p g = c := by
  refine ⟨biproduct.desc fun I => (sec _ G).symm (c I.1), funext fun I => ?_⟩
  by_cases h : I.card = p
  · rw [toCoch_pos O p _ I h, biproduct.ι_desc, AddEquiv.apply_symm_apply]
  · rw [toCoch, dif_neg h, hc I h]

/-- **The differential of the resolution is the Čech differential.** -/
theorem toCoch_d {G : Sh X} (p : ℕ) (g : K O p ⟶ G) :
    toCoch O (p + 1) (dK O p ≫ g) = (sys G O).d (toCoch O p g) := by
  funext J
  by_cases hJ : J.card = p + 1
  · rw [toCoch_pos O _ _ J hJ, dK, biproduct.ι_desc_assoc, Preadditive.sum_comp, map_sum,
      System.d_apply, ← sum_attach J]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Preadditive.zsmul_comp, map_zsmul, Category.assoc, sec_fyMap, sys_ρ,
      toCoch_pos O p g _ (card_erase_idx ⟨J, hJ⟩ i)]
  · rw [toCoch, dif_neg hJ, System.Conc.d (toCoch_conc O p g) J hJ]

/-- **`d ∘ d = 0`** for the Čech resolution. -/
theorem dK_dK (p : ℕ) : dK O (p + 1) ≫ dK O p = 0 := by
  apply toCoch_injective O (p + 2)
  have h : toCoch O (p + 2) (dK O (p + 1) ≫ dK O p ≫ 𝟙 _) =
      (sys _ O).d ((sys _ O).d (toCoch O p (𝟙 (K O p)))) := by
    rw [toCoch_d, toCoch_d]
  rw [System.d_d, Category.comp_id] at h
  rw [h]
  funext I
  simp [toCoch]

end ArithCoh.CechRes
