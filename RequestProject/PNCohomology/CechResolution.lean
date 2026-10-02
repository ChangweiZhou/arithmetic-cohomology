module

public import RequestProject.PNCohomology.ExtResolution
public import RequestProject.PNCohomology.SheafCech
public import RequestProject.SheafCohomology.H0Sections
public import RequestProject.SheafCohomology.MayerVietorisNaturality

/-!
# Iteration 3 (VII): the Čech resolution and the all-degree Čech ↔ derived comparison

Let `O` be a finite system of opens (`OpenSys`, `O I = ⋂_{i ∈ I} Uᵢ` inside `O ∅`) on a
topological space `X`.  We build the **Čech resolution**

  `K p = ⨁_{|I| = p} ℤ[O I]`,   `d p : K (p+1) ⟶ K p`   (alternating sum of the maps `ℤ[O J] ⟶ ℤ[O (J∖i)]`)

in the abelian category of abelian sheaves, where `ℤ[W]` is the free abelian sheaf on `W`
(`Hom(ℤ[W], G) = G(W)`).  Then `Hom(K p, G)` is the group of Čech cochains of `G` of cardinality
`p` (`toCoch`, `toCoch_bijective`) and `d` becomes the alternating Čech differential
(`toCoch_d`).

* `dK_dK`: `d ∘ d = 0`, from the Čech identity `System.d_d`;
* `epi_π`: the resolution is exact, because `Hom(K •, I)` is exact for injective `I`
  (`injective_exactAt`) and `O ∅ = ⋃ O {i}`;
* **`cechClass_surjective`, `cechClass_eq_zero_iff` (C2)**: if `H^j(O I, F) = 0` for every
  nonempty `I` and `j > 0`, then the Čech cocycles of cardinality `m + 2` modulo coboundaries
  compute Mathlib's derived-functor cohomology `F.H' (m + 1) (O ∅)` — for every `m`;
* `cechClass_map`: naturality in the sheaf (used for `R`-linearity).
-/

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

/-! ### Exactness of the resolution -/

variable [EnoughInjectives (Sh X)]

/-- **The Čech resolution is exact**: every `π p` is an epimorphism, provided `O ∅` is covered by
the `O {i}`. -/
theorem epi_π (hcov : O.O ∅ ≤ ⨆ i, O.O {i}) (p : ℕ) :
    Epi (ExtRes.π (K O) (dK O) (dK_dK O) p) := by
  refine ExtRes.epi_π (K O) (dK O) (dK_dK O) ?_ ?_ p
  · intro I _ g hg
    apply toCoch_injective O 0
    have h1 := toCoch_d O 0 g
    rw [hg] at h1
    have hz : toCoch O 0 (0 : K O 0 ⟶ I) = 0 := by
      funext J; simp [toCoch]
    rw [hz]
    funext J
    by_cases hJ : J = ∅
    · subst hJ
      refine (show TopCat.Sheaf AddCommGrpCat.{u} X from I).eq_of_locally_eq'
        (fun i : ι => O.O {i}) _ (fun i => homOfLE (O.anti (empty_subset _))) hcov _ _ fun i => ?_
      have h2 := congrFun h1 {i}
      rw [System.d_apply, sum_singleton, System.ρ_congr (S := sys I O) (erase_singleton i) _
        (empty_subset _) (toCoch O 0 g)] at h2
      simp only [erase_singleton, sgn_empty, one_smul, sys_ρ] at h2
      have h3 : toCoch O (0 + 1) (0 : K O (0 + 1) ⟶ I) {i} = 0 := by simp [toCoch]
      rw [h3] at h2
      show sres I (O.anti (empty_subset {i})) (toCoch O 0 g ∅) =
        sres I (O.anti (empty_subset {i})) ((0 : (sys I O).Cochain) ∅)
      rw [← h2, Pi.zero_apply, map_zero]
    · exact toCoch_conc O 0 g J (by simpa using hJ)
  · intro I _ p g hg
    have hc := toCoch_conc O (p + 1) g
    have hdc : (sys I O).d (toCoch O (p + 1) g) = 0 := by
      rw [← toCoch_d, hg]; funext J; simp [toCoch]
    obtain ⟨b, hb, hdb⟩ := injective_exactAt I O p _ hc hdc
    obtain ⟨h, rfl⟩ := toCoch_surjective O p b hb
    exact ⟨h, toCoch_injective O (p + 1) (by rw [toCoch_d, hdb])⟩

/-! ### The comparison theorem (C2) -/

/-- The unique index set of cardinality `0`. -/
def idx0 : Idx ι 0 := ⟨∅, card_empty⟩

omit [LinearOrder ι] [Fintype ι] in
lemma idx0_unique (I : Idx ι 0) : I = idx0 := Subtype.ext (card_eq_zero.1 I.2)

/-- `ℤ[O ∅] ≅ K 0`. -/
def k0Iso : fy (O.O ∅) ≅ K O 0 where
  hom := biproduct.ι (summand O 0) idx0
  inv := biproduct.π (summand O 0) idx0
  hom_inv_id := biproduct.ι_π_self _ _
  inv_hom_id := biproduct.hom_ext' _ _ fun j => by
    obtain rfl := idx0_unique j
    rw [← Category.assoc, biproduct.ι_π_self, Category.id_comp, Category.comp_id]

variable [HasExt.{u} (Sh X)] (hcov : O.O ∅ ≤ ⨆ i, O.O {i})

omit [EnoughInjectives (Sh X)] [HasExt.{u} (Sh X)] in
lemma dK_comp_eq_zero {F : Sh X} (m : ℕ) (g : K O (m + 2) ⟶ F)
    (hdc : (sys F O).d (toCoch O (m + 2) g) = 0) : dK O (m + 2) ≫ g = 0 := by
  apply toCoch_injective O (m + 3)
  rw [toCoch_d, hdc]
  funext J; simp [toCoch]

/-- The class of a morphism-level Čech cocycle. -/
def cechClassHom {F : Sh X} (m : ℕ) (g : K O (m + 2) ⟶ F) (hg : dK O (m + 2) ≫ g = 0) :
    F.H' (m + 1) (O.O ∅) :=
  (Ext.mk₀ (k0Iso O).hom).comp
    (ExtRes.extMap (K O) (dK O) (dK_dK O) (epi_π O hcov) m g hg) (zero_add _)

/-- **The Čech-to-derived comparison map**: a Čech cocycle of `F` of cardinality `m + 2` (Čech
degree `m + 1`) defines a class in Mathlib's sheaf cohomology `H^{m+1}(O ∅, F)`. -/
def cechClass {F : Sh X} (m : ℕ) (c : (sys F O).Cochain) (hc : (sys F O).Conc (m + 2) c)
    (hdc : (sys F O).d c = 0) : F.H' (m + 1) (O.O ∅) :=
  cechClassHom O hcov m (toCoch_surjective O (m + 2) c hc).choose
    (dK_comp_eq_zero O m _ (by rw [(toCoch_surjective O (m + 2) c hc).choose_spec, hdc]))

lemma cechClass_toCoch {F : Sh X} (m : ℕ) (g : K O (m + 2) ⟶ F) (hc) (hdc) :
    cechClass O hcov m (toCoch O (m + 2) g) hc hdc =
      cechClassHom O hcov m g (dK_comp_eq_zero O m g hdc) := by
  have h := toCoch_injective O (m + 2) (toCoch_surjective O (m + 2) _ hc).choose_spec
  unfold cechClass
  congr 1

omit [EnoughInjectives (Sh X)] in
lemma mk₀_k0_comp_bijective {F : Sh X} (n : ℕ) :
    Function.Bijective (fun x : Ext (K O 0) F n => (Ext.mk₀ (k0Iso O).hom).comp x (zero_add n)) := by
  refine ⟨fun x y hxy => ?_, fun x => ⟨(Ext.mk₀ (k0Iso O).inv).comp x (zero_add n), ?_⟩⟩
  · have := congrArg (fun z => (Ext.mk₀ (k0Iso O).inv).comp z (zero_add n)) hxy
    simp only [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, Iso.inv_hom_id,
      Ext.mk₀_id_comp] at this
    exact this
  · simp only [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, Iso.hom_inv_id,
      Ext.mk₀_id_comp]

omit [EnoughInjectives (Sh X)] in
/-- `Ext^j(K (p+1), F) = 0` for `j > 0` when `F` has no higher cohomology on the `O I`. -/
lemma ext_K_eq_zero {F : Sh X}
    (hacyc : ∀ I : Finset ι, I.Nonempty → ∀ j, 0 < j → Subsingleton (F.H' j (O.O I)))
    (p j : ℕ) (hj : 0 < j) (x : Ext (K O (p + 1)) F j) : x = 0 := by
  apply (Ext.biproductAddEquiv (biproduct.isBilimit (summand O (p + 1))) F j).injective
  rw [map_zero]
  funext I
  have hI : I.1.Nonempty := card_pos.1 (by rw [I.2]; omega)
  haveI := hacyc I.1 hI j hj
  exact Subsingleton.elim (α := F.H' j (O.O I.1)) _ _

variable {O hcov} {F : Sh X}
  (hacyc : ∀ I : Finset ι, I.Nonempty → ∀ j, 0 < j → Subsingleton (F.H' j (O.O I)))
include hacyc

/-- **(C2) Surjectivity**: every class of `H^{m+1}(O ∅, F)` comes from a Čech cocycle. -/
theorem cechClass_surjective (m : ℕ) (x : F.H' (m + 1) (O.O ∅)) :
    ∃ (c : (sys F O).Cochain) (hc : (sys F O).Conc (m + 2) c) (hdc : (sys F O).d c = 0),
      cechClass O hcov m c hc hdc = x := by
  obtain ⟨y, rfl⟩ := (mk₀_k0_comp_bijective O (m + 1)).2 x
  obtain ⟨g, hg, rfl⟩ := ExtRes.extMap_surjective (K O) (dK O) (dK_dK O) (epi_π O hcov)
    (ext_K_eq_zero O hacyc) m y
  have hdc : (sys F O).d (toCoch O (m + 2) g) = 0 := by
    rw [← toCoch_d, hg]; funext J; simp [toCoch]
  exact ⟨_, toCoch_conc O _ g, hdc, cechClass_toCoch O hcov m g _ hdc⟩

/-- **(C2) Injectivity**: a Čech cocycle has zero class in `H^{m+1}(O ∅, F)` iff it is a Čech
coboundary. -/
theorem cechClass_eq_zero_iff (m : ℕ) (c : (sys F O).Cochain) (hc : (sys F O).Conc (m + 2) c)
    (hdc : (sys F O).d c = 0) :
    cechClass O hcov m c hc hdc = 0 ↔ ∃ b, (sys F O).Conc (m + 1) b ∧ (sys F O).d b = c := by
  obtain ⟨g, rfl⟩ := toCoch_surjective O (m + 2) c hc
  rw [cechClass_toCoch, cechClassHom]
  rw [show (0 : F.H' (m + 1) (O.O ∅)) = (Ext.mk₀ (k0Iso O).hom).comp (0 : Ext (K O 0) F (m + 1))
    (zero_add _) from (Ext.comp_zero _ _ _ _ _).symm]
  rw [(mk₀_k0_comp_bijective O (m + 1)).1.eq_iff,
    ExtRes.extMap_eq_zero_iff (K O) (dK O) (dK_dK O) (epi_π O hcov) (ext_K_eq_zero O hacyc)]
  constructor
  · rintro ⟨ψ, rfl⟩
    exact ⟨_, toCoch_conc O _ ψ, (toCoch_d O _ ψ).symm⟩
  · rintro ⟨b, hb, hdb⟩
    obtain ⟨ψ, rfl⟩ := toCoch_surjective O (m + 1) b hb
    exact ⟨ψ, toCoch_injective O _ (by rw [toCoch_d, hdb])⟩

omit hacyc

/-- Additivity of the comparison map. -/
theorem cechClass_add (m : ℕ) (c c' : (sys F O).Cochain) (hc : (sys F O).Conc (m + 2) c)
    (hc' : (sys F O).Conc (m + 2) c') (hdc : (sys F O).d c = 0) (hdc' : (sys F O).d c' = 0) :
    cechClass O hcov m (c + c') (hc.add hc') (by rw [map_add, hdc, hdc', add_zero]) =
      cechClass O hcov m c hc hdc + cechClass O hcov m c' hc' hdc' := by
  obtain ⟨g, rfl⟩ := toCoch_surjective O (m + 2) c hc
  obtain ⟨g', rfl⟩ := toCoch_surjective O (m + 2) c' hc'
  have e := toCoch_add O (m + 2) g g'
  have : cechClass O hcov m (toCoch O (m + 2) g + toCoch O (m + 2) g') (hc.add hc')
      (by rw [map_add, hdc, hdc', add_zero]) =
      cechClass O hcov m (toCoch O (m + 2) (g + g')) (toCoch_conc O _ _)
        (by rw [e, map_add, hdc, hdc', add_zero]) := by
    congr 1; simp [e]
  rw [this, cechClass_toCoch, cechClass_toCoch, cechClass_toCoch, cechClassHom, cechClassHom,
    cechClassHom, ← Ext.comp_add]
  congr 1
  exact ExtRes.extMap_add _ _ _ _ _ _ _ _ _

/-- **Naturality** of the comparison map in the sheaf. -/
theorem cechClass_map {G : Sh X} (f : F ⟶ G) (m : ℕ) (c : (sys F O).Cochain)
    (hc : (sys F O).Conc (m + 2) c) (hdc : (sys F O).d c = 0) :
    cechClass O hcov m (mapCochain f O c) (Conc.mapCochain hc)
        (by rw [d_mapCochain, hdc, mapCochain_zero]) =
      H'map f (m + 1) (O.O ∅) (cechClass O hcov m c hc hdc) := by
  obtain ⟨g, rfl⟩ := toCoch_surjective O (m + 2) c hc
  have e := toCoch_comp O (m + 2) g f
  have : cechClass O hcov m (mapCochain f O (toCoch O (m + 2) g)) (Conc.mapCochain hc)
        (by rw [d_mapCochain, hdc, mapCochain_zero]) =
      cechClass O hcov m (toCoch O (m + 2) (g ≫ f)) (toCoch_conc O _ _)
        (by rw [e, d_mapCochain, hdc, mapCochain_zero]) := by
    congr 1; simp [e]
  rw [this, cechClass_toCoch, cechClass_toCoch, cechClassHom, cechClassHom, H'map_apply,
    Ext.comp_assoc_of_third_deg_zero]
  congr 1
  exact ExtRes.extMap_comp _ _ _ _ _ _ _ _

end ArithCoh.CechRes
