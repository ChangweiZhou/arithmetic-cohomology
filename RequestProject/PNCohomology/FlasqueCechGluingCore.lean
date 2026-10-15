module

public import RequestProject.PNCohomology.SheafStandardSystemCore
public import RequestProject.PNCohomology.CechSystemExactnessCore
public import RequestProject.PNCohomology.CechSystemPairCore

/-! Original Cech exactness foundations retained on the actual cochains and sheaf restrictions.
Verification status is recorded in source-bound receipts under verification/.
No affine derived-cohomology, positive Cech comparison or finite-model conclusion is asserted here. -/

@[expose] public section
noncomputable section
universe u u'
namespace ArithCoh.SheafCech
open CategoryTheory Opposite TopologicalSpace Finset ArithCoh.SheafCoh ArithCoh.CechSys
variable {X : TopCat.{u}} {ι : Type u'} [LinearOrder ι]
variable (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})

/-- **Degree-0 gluing for flasque sheaves.** -/
theorem glue0 (hF : Flasque F) (O : OpenSys X ι) (T : Finset ι) (c : (sys F O).Cochain)
    (hc : (sys F O).Conc 1 c) (hcoc : ∀ J ⊆ T, (sys F O).d c J = 0) :
    ∃ b, (sys F O).Conc 0 b ∧ (sys F O).Supp T b ∧ ∀ J ⊆ T, (sys F O).d b J = c J := by
  classical
  let V : T → Opens X := fun i => O.O {i.1}
  -- agreement on overlaps
  have agree : ∀ (i j : T) (W : Opens X) (h1 : W ≤ V i) (h2 : W ≤ V j),
      sres F h1 (c {i.1}) = sres F h2 (c {j.1}) := by
    have key : ∀ (i j : T), i.1 < j.1 → ∀ (W : Opens X) (h1 : W ≤ V i) (h2 : W ≤ V j),
        sres F h1 (c {i.1}) = sres F h2 (c {j.1}) := by
      intro i j hij W h1 h2
      have hsub : ({i.1, j.1} : Finset ι) ⊆ T := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact i.2
        · exact j.2
      have h0 := hcoc _ hsub
      rw [System.d_pair _ c hij, sub_eq_zero] at h0
      have hW : W ≤ O.O {i.1, j.1} := by
        rw [insert_eq, O.union]; exact le_inf h1 h2
      have := congrArg (sres F hW) h0
      simp only [sys_ρ, sres_sres] at this
      exact this.symm
    intro i j W h1 h2
    rcases lt_trichotomy i.1 j.1 with h | h | h
    · exact key i j h W h1 h2
    · have : i = j := Subtype.ext h
      subst this; rfl
    · exact (key j i h W h2 h1).symm
  have hcompat : TopCat.Presheaf.IsCompatible F.val V (fun i => c {i.1}) := by
    intro i j
    exact agree i j _ inf_le_left inf_le_right
  obtain ⟨s₀, hs₀, -⟩ := (show TopCat.Sheaf AddCommGrpCat.{u} X from F).existsUnique_gluing' V
    (iSup V) (fun i => homOfLE (le_iSup V i)) le_rfl _ hcompat
  have hle : iSup V ≤ O.O ∅ := iSup_le fun i => O.anti (empty_subset _)
  obtain ⟨s, hs⟩ := hF _ _ hle s₀
  obtain ⟨b, hb⟩ : ∃ b : (sys F O).Cochain,
      b = fun I => if I = ∅ then (sys F O).ρ (empty_subset I) s else 0 := ⟨_, rfl⟩
  have hb0 : (sys F O).Conc 0 b := by
    intro I hI
    have : I ≠ ∅ := fun h => hI (by simp [h])
    simp [hb, this]
  refine ⟨b, hb0, ?_, ?_⟩
  · intro I hI
    have : I ≠ ∅ := fun h => hI (by simp [h])
    simp [hb, this]
  · intro J hJ
    by_cases hJ1 : J.card = 1
    · obtain ⟨i, rfl⟩ := card_eq_one.1 hJ1
      rw [System.d_apply, sum_singleton]
      rw [System.ρ_congr (S := sys F O) (erase_singleton i) _ (empty_subset _) b]
      simp only [hb, erase_singleton, sgn_empty, one_smul, if_true, sys_ρ, sres_sres]
      have hi : i ∈ T := hJ (mem_singleton_self i)
      have := hs₀ ⟨i, hi⟩
      rw [← hs] at this
      change sres F _ (sres F hle s) = c {i} at this
      rw [sres_sres] at this
      exact this
    · rw [System.Conc.d hb0 J hJ1, hc J hJ1]

end ArithCoh.SheafCech
