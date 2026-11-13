module

public import RequestProject.PNCohomology.CechFreeResolutionCore
public import RequestProject.PNCohomology.ExtResolutionStagesCore
public import RequestProject.PNCohomology.InjectiveCechExactCore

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

end ArithCoh.CechRes
