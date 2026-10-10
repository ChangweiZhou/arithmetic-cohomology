module

public import RequestProject.Mumford.DoubleCechFreeResolution

/-! Actual injective lifts in the genuine free rectangle columns. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits Finset
open ArithCoh.SheafCech ArithCoh.CechSys

namespace ArithCoh.Mumford.DoubleCechInjectiveRows
open DoubleCechFreeResolution
universe u
variable {X : TopCat.{u}} {ι κ : Type u}
  [LinearOrder ι] [LinearOrder κ] [Fintype ι] [Fintype κ]
  (O : OpenSys X ι) (V : OpenSys X κ) (F : CechRes.Sh X)

/-- Grouping by the actual horizontal intersection gives ordinary free Čech columns. -/
def freeToColumns (p q : ℕ) : (freeTerm O V p q ⟶ F) ≃+
    (∀ I : CechRes.Idx ι (p + 1), CechRes.K (verticalOpens O V I.val) (q + 1) ⟶ F) where
  toFun g I := biproduct.desc fun J =>
    biproduct.ι (freeSummand O V p q) (J, I) ≫ g
  invFun c := biproduct.desc fun t =>
    biproduct.ι (CechRes.summand (verticalOpens O V t.2.val) (q + 1)) t.1 ≫ c t.2
  left_inv g := by
    apply biproduct.hom_ext'
    intro t
    simp only [biproduct.ι_desc]
  right_inv c := by
    funext I
    apply biproduct.hom_ext'
    intro J
    simp only [biproduct.ι_desc]
  map_add' g h := by
    funext I
    apply biproduct.hom_ext'
    intro J
    simp only [Pi.add_apply, biproduct.ι_desc, Preadditive.comp_add]

@[simp] theorem freeToColumns_apply (p q : ℕ) (g : freeTerm O V p q ⟶ F)
    (I : CechRes.Idx ι (p + 1)) :
    freeToColumns O V F p q g I =
      biproduct.desc (fun J => biproduct.ι (freeSummand O V p q) (J, I) ≫ g) := rfl

/-- This regrouping preserves the original vertical face morphisms exactly. -/
theorem freeToColumns_vertical (p q : ℕ) (g : freeTerm O V p q ⟶ F)
    (I : CechRes.Idx ι (p + 1)) :
    freeToColumns O V F p (q + 1) (verticalBoundary O V p q ≫ g) I =
      CechRes.dK (verticalOpens O V I.val) (q + 1) ≫ freeToColumns O V F p q g I := by
  rw [freeToColumns_apply, freeToColumns_apply]
  apply biproduct.hom_ext'
  intro J
  simp only [CechRes.dK, verticalBoundary, biproduct.ι_desc, biproduct.ι_desc_assoc,
    Preadditive.sum_comp, Preadditive.zsmul_comp, Category.assoc]

variable [Injective F]

/-- Positive-degree column exactness follows from actual injective Čech lifts. -/
theorem vertical_injective_exact (p q : ℕ) (g : freeTerm O V p (q + 1) ⟶ F)
    (hg : verticalBoundary O V p (q + 1) ≫ g = 0) :
    ∃ h : freeTerm O V p q ⟶ F, g = verticalBoundary O V p q ≫ h := by
  have hlift : ∀ I : CechRes.Idx ι (p + 1),
      ∃ h : CechRes.K (verticalOpens O V I.val) (q + 1) ⟶ F,
        freeToColumns O V F p (q + 1) g I =
          CechRes.dK (verticalOpens O V I.val) (q + 1) ≫ h := by
    intro I
    let S := verticalOpens O V I.val
    let c := freeToColumns O V F p (q + 1) g I
    have hc : CechRes.dK S (q + 2) ≫ c = 0 := by
      rw [← freeToColumns_vertical, hg, map_zero]
      rfl
    have hdc : (sys F S).d (CechRes.toCoch S (q + 2) c) = 0 := by
      rw [← CechRes.toCoch_d, hc]
      funext J
      simp [CechRes.toCoch]
    obtain ⟨b, hb, hdb⟩ := injective_exactAt F S (q + 1)
      _ (CechRes.toCoch_conc S (q + 2) c) hdc
    obtain ⟨h, rfl⟩ := CechRes.toCoch_surjective S (q + 1) b hb
    refine ⟨h, CechRes.toCoch_injective S (q + 2) ?_⟩
    rw [CechRes.toCoch_d, hdb]
  choose h hh using hlift
  refine ⟨(freeToColumns O V F p q).symm h, ?_⟩
  apply (freeToColumns O V F p (q + 1)).injective
  funext I
  rw [freeToColumns_vertical, hh I]
  congr 1
  exact (congrFun ((freeToColumns O V F p q).apply_symm_apply h) I).symm

end ArithCoh.Mumford.DoubleCechInjectiveRows
