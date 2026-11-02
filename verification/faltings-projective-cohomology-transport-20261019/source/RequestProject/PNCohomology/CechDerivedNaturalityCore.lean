module

public import RequestProject.PNCohomology.CechDerivedClassCore
public import RequestProject.SheafCohomology.SheafActionCohomologyCore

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
variable {ι : Type u'} [LinearOrder ι] [Fintype ι] {O : OpenSys X ι}
variable [EnoughInjectives (Sh X)] [HasExt.{u} (Sh X)]
variable {hcov : O.O ∅ ≤ ⨆ i, O.O {i}} {F : Sh X}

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
