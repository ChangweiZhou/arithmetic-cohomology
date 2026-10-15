module

public import RequestProject.PNCohomology.CechDerivedClassCore
public import RequestProject.PNCohomology.ExtResolutionAcyclicCore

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
variable {ι : Type u'} [LinearOrder ι] [Fintype ι] (O : OpenSys X ι)
variable [EnoughInjectives (Sh X)]
variable [HasExt.{u} (Sh X)] (hcov : O.O ∅ ≤ ⨆ i, O.O {i})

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

end ArithCoh.CechRes
