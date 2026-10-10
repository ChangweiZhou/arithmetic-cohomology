module

public import RequestProject.Mumford.DoubleCechInjectiveRows
public import RequestProject.Mumford.DoubleCechAugmented

/-! The bottom row is the actual single Čech resolution after genuine column descent. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits Finset
open ArithCoh.SheafCech ArithCoh.CechSys

namespace ArithCoh.Mumford.DoubleCechBottomExact
open DoubleCechFreeResolution DoubleCechInjectiveRows DoubleCechAugmented

variable {X : TopCat.{0}} {ι κ : Type}
  [LinearOrder ι] [LinearOrder κ] [Fintype ι] [Fintype κ]
  (O : OpenSys X ι) (V : OpenSys X κ)

abbrev globalOpens := horizontalOpens O V ∅
abbrev globalTerm (p : ℕ) := CechRes.K (globalOpens O V) (p + 1)

/-- Restriction of a genuine global-column free generator to a singleton rectangle. -/
def verticalAugmentation (p : ℕ) : freeTerm O V p 0 ⟶ globalTerm O V p :=
  biproduct.desc fun t =>
    CechRes.fyMap (inf_le_inf le_rfl (V.anti (empty_subset _))) ≫
      biproduct.ι (CechRes.summand (globalOpens O V) (p + 1)) t.2

theorem cech_zero_component (S : OpenSys X κ) (j : κ) (T : CechRes.Idx κ 0)
    (h : S.O {j} ≤ S.O T.val) :
    (CechRes.fyMap h ≫ biproduct.ι (CechRes.summand S 0) T) ≫
      (CechRes.k0Iso S).inv = CechRes.fyMap (S.anti (empty_subset {j})) := by
  obtain rfl := CechRes.idx0_unique T
  simp only [CechRes.k0Iso, Category.assoc, biproduct.ι_π_self, Category.comp_id]

@[reassoc] theorem cech_first_component (S : OpenSys X κ) (J : CechRes.Idx κ 1) :
    biproduct.ι (CechRes.summand S 1) J ≫ CechRes.dK S 0 ≫ (CechRes.k0Iso S).inv =
      CechRes.fyMap (S.anti (empty_subset J.val)) := by
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp J.property
  have hJ : J = ⟨{j}, by simp⟩ := Subtype.ext hj
  subst J
  have ha : ({j} : Finset κ).attach = {⟨j, by simp⟩} := by
    ext x
    simp only [Finset.mem_attach, Finset.mem_singleton, true_iff]
    exact Subtype.ext (Finset.mem_singleton.mp x.property)
  rw [CechRes.dK, biproduct.ι_desc_assoc, ha, Finset.sum_singleton]
  simp only [Finset.erase_singleton, sgn_empty, one_smul]
  exact cech_zero_component S j
    ⟨({j} : Finset κ).erase j, by simp⟩ (S.anti (Finset.erase_subset j {j}))

@[reassoc] theorem fyMap_comp {W W' W'' : TopologicalSpace.Opens X}
    (h : W' ≤ W) (h' : W'' ≤ W') :
    CechRes.fyMap h' ≫ CechRes.fyMap h = CechRes.fyMap (h'.trans h) := by
  unfold CechRes.fyMap
  rw [← Functor.map_comp]
  rfl

theorem verticalAugmentation_columns (F : CechRes.Sh X) (p : ℕ)
    (g : globalTerm O V p ⟶ F) (I : CechRes.Idx ι (p + 1)) :
    freeToColumns O V F p 0 (verticalAugmentation O V p ≫ g) I =
      CechRes.dK (verticalOpens O V I.val) 0 ≫ (CechRes.k0Iso (verticalOpens O V I.val)).inv ≫
        biproduct.ι (CechRes.summand (globalOpens O V) (p + 1)) I ≫ g := by
  rw [freeToColumns_apply]
  apply biproduct.hom_ext'
  intro J
  rw [biproduct.ι_desc, verticalAugmentation, biproduct.ι_desc_assoc]
  simp only [Category.assoc]
  change CechRes.fyMap _ ≫
      biproduct.ι (CechRes.summand (globalOpens O V) (p + 1)) I ≫ g =
    biproduct.ι (CechRes.summand (verticalOpens O V I.val) 1) J ≫
      CechRes.dK (verticalOpens O V I.val) 0 ≫
        (CechRes.k0Iso (verticalOpens O V I.val)).inv ≫
          biproduct.ι (CechRes.summand (globalOpens O V) (p + 1)) I ≫ g
  simp only [cech_first_component_assoc]
  rfl

/-- Horizontal faces commute with the genuine column augmentation. -/
theorem verticalAugmentation_horizontal (p : ℕ) :
    horizontalBoundary O V p 0 ≫ verticalAugmentation O V p =
      verticalAugmentation O V (p + 1) ≫ CechRes.dK (globalOpens O V) (p + 1) := by
  apply biproduct.hom_ext'
  intro t
  simp only [horizontalBoundary, verticalAugmentation, CechRes.dK,
    biproduct.ι_desc, biproduct.ι_desc_assoc, Preadditive.sum_comp,
    Preadditive.comp_sum, Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  simp only [← Category.assoc, fyMap_comp]

theorem verticalAugmentation_closed (p : ℕ) :
    verticalBoundary O V p 0 ≫ verticalAugmentation O V p = 0 := by
  let F := globalTerm O V p
  apply (freeToColumns O V F p 1).injective
  funext I
  rw [freeToColumns_vertical, map_zero]
  have h := verticalAugmentation_columns O V F p (𝟙 _) I
  rw [Category.comp_id] at h
  rw [h, ← Category.assoc, CechRes.dK_dK]
  simp

theorem verticalOpens_cover (hV : V.O ∅ ≤ ⨆ j, V.O {j}) (I : Finset ι) :
    (verticalOpens O V I).O ∅ ≤ ⨆ j, (verticalOpens O V I).O {j} := by
  simpa only [verticalOpens, rectangle, inf_iSup_eq] using inf_le_inf_left (O.O I) hV

variable [EnoughInjectives (CechRes.Sh X)]

/-- The actual cover makes the global-column lift unique. -/
theorem verticalAugmentation_hom_injective
    (hV : V.O ∅ ≤ ⨆ j, V.O {j}) (F : CechRes.Sh X) (p : ℕ)
    (g : globalTerm O V p ⟶ F) (hg : verticalAugmentation O V p ≫ g = 0) : g = 0 := by
  apply biproduct.hom_ext'
  intro I
  let S := verticalOpens O V I.val
  haveI : Epi (CechRes.dK S 0) := CechRes.epi_π S (verticalOpens_cover O V hV I.val) 0
  have h := congrArg (fun k => freeToColumns O V F p 0 k I) hg
  change freeToColumns O V F p 0 (verticalAugmentation O V p ≫ g) I =
    freeToColumns O V F p 0 0 I at h
  rw [verticalAugmentation_columns, map_zero] at h
  have he : (CechRes.k0Iso S).inv ≫
      biproduct.ι (CechRes.summand (globalOpens O V) (p + 1)) I ≫ g = 0 :=
    (cancel_epi (CechRes.dK S 0)).mp (by simpa only [comp_zero] using h)
  have hf := congrArg (fun k => (CechRes.k0Iso S).hom ≫ k) he
  simpa only [← Category.assoc, Iso.hom_inv_id, Category.id_comp, comp_zero] using hf

variable (F : CechRes.Sh X) [Injective F]

theorem injective_cech_hom_exact {τ : Type} [LinearOrder τ] [Fintype τ]
    (S : OpenSys X τ) (q : ℕ)
    (g : CechRes.K S (q + 1) ⟶ F) (hg : CechRes.dK S (q + 1) ≫ g = 0) :
    ∃ h : CechRes.K S q ⟶ F, g = CechRes.dK S q ≫ h := by
  have hdc : (sys F S).d (CechRes.toCoch S (q + 1) g) = 0 := by
    rw [← CechRes.toCoch_d, hg]
    funext J
    simp [CechRes.toCoch]
  obtain ⟨b, hb, hdb⟩ := injective_exactAt F S q _ (CechRes.toCoch_conc S (q + 1) g) hdc
  obtain ⟨h, rfl⟩ := CechRes.toCoch_surjective S q b hb
  refine ⟨h, CechRes.toCoch_injective S (q + 1) ?_⟩
  rw [CechRes.toCoch_d, hdb]

/-- Actual injective gluing into the global-column term, with no supplied descent map. -/
theorem bottom_global_lift (p : ℕ) (g : freeTerm O V p 0 ⟶ F)
    (hg : verticalBoundary O V p 0 ≫ g = 0) :
    ∃ h : globalTerm O V p ⟶ F, g = verticalAugmentation O V p ≫ h := by
  have hlift : ∀ I : CechRes.Idx ι (p + 1),
      ∃ h : CechRes.K (verticalOpens O V I.val) 0 ⟶ F,
        freeToColumns O V F p 0 g I = CechRes.dK (verticalOpens O V I.val) 0 ≫ h := by
    intro I
    apply injective_cech_hom_exact F (verticalOpens O V I.val) 0
    rw [← freeToColumns_vertical, hg, map_zero]
    rfl
  choose h hh using hlift
  refine ⟨biproduct.desc (fun I => (CechRes.k0Iso (verticalOpens O V I.val)).hom ≫ h I), ?_⟩
  apply (freeToColumns O V F p 0).injective
  funext I
  rw [verticalAugmentation_columns, biproduct.ι_desc, Iso.inv_hom_id_assoc, hh I]

theorem augmentation_factorization :
    augmentationTerm O V = verticalAugmentation O V 0 ≫
      CechRes.dK (globalOpens O V) 0 ≫ (CechRes.k0Iso (globalOpens O V)).inv := by
  apply biproduct.hom_ext'
  intro t
  rw [augmentationTerm, biproduct.ι_desc, verticalAugmentation, biproduct.ι_desc_assoc]
  simp only [Category.assoc]
  rw [cech_first_component, fyMap_comp]

/-- Both closed bottom faces give an actual horizontal Čech primitive. -/
theorem bottom_exact (hV : V.O ∅ ≤ ⨆ j, V.O {j}) (p : ℕ)
    (g : freeTerm O V (p + 1) 0 ⟶ F)
    (hv : verticalBoundary O V (p + 1) 0 ≫ g = 0)
    (hh : horizontalBoundary O V (p + 1) 0 ≫ g = 0) :
    ∃ h : freeTerm O V p 0 ⟶ F,
      verticalBoundary O V p 0 ≫ h = 0 ∧ g = horizontalBoundary O V p 0 ≫ h := by
  obtain ⟨c, hc⟩ := bottom_global_lift O V F (p + 1) g hv
  have hdc : CechRes.dK (globalOpens O V) (p + 2) ≫ c = 0 := by
    apply verticalAugmentation_hom_injective O V hV F (p + 2)
    rw [← Category.assoc, ← verticalAugmentation_horizontal, Category.assoc, ← hc]
    exact hh
  obtain ⟨b, hb⟩ := injective_cech_hom_exact F (globalOpens O V) (p + 1) c hdc
  refine ⟨verticalAugmentation O V p ≫ b, ?_, ?_⟩
  · rw [← Category.assoc, verticalAugmentation_closed, zero_comp]
  · rw [hc, hb, ← Category.assoc, ← verticalAugmentation_horizontal, Category.assoc]

/-- The doubly closed degree-zero coefficient comes from a genuine global section. -/
theorem bottom_zero (hV : V.O ∅ ≤ ⨆ j, V.O {j})
    (g : freeTerm O V 0 0 ⟶ F)
    (hv : verticalBoundary O V 0 0 ≫ g = 0)
    (hh : horizontalBoundary O V 0 0 ≫ g = 0) :
    ∃ h : CechRes.fy (rectangle O V ∅ ∅) ⟶ F, g = augmentationTerm O V ≫ h := by
  obtain ⟨c, hc⟩ := bottom_global_lift O V F 0 g hv
  have hdc : CechRes.dK (globalOpens O V) 1 ≫ c = 0 := by
    apply verticalAugmentation_hom_injective O V hV F 1
    rw [← Category.assoc, ← verticalAugmentation_horizontal, Category.assoc, ← hc]
    exact hh
  obtain ⟨b, hb⟩ := injective_cech_hom_exact F (globalOpens O V) 0 c hdc
  refine ⟨(CechRes.k0Iso (globalOpens O V)).hom ≫ b, ?_⟩
  rw [augmentation_factorization, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    ← hb, ← hc]

end ArithCoh.Mumford.DoubleCechBottomExact
