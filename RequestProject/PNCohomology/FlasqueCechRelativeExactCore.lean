module

public import RequestProject.PNCohomology.FlasqueCechGluingCore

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

/-- **Flasque sheaves: relative Čech exactness** on the subsets of `T`, in every degree. -/
theorem flasque_exact_rel (hF : Flasque F) (T : Finset ι) :
    ∀ (O : OpenSys X ι) (q : ℕ) (c : (sys F O).Cochain), (sys F O).Conc (q + 1) c →
      (sys F O).Supp T c → (∀ J ⊆ T, (sys F O).d c J = 0) →
      ∃ b, (sys F O).Conc q b ∧ (sys F O).Supp T b ∧ ∀ J ⊆ T, (sys F O).d b J = c J := by
  classical
  induction T using Finset.induction_on_max with
  | h0 =>
    intro O q c hc _ _
    refine ⟨0, fun _ _ => rfl, fun _ _ => rfl, fun J hJ => ?_⟩
    rw [subset_empty.1 hJ, map_zero]
    exact (hc ∅ (by simp)).symm
  | step a s ha ih =>
    intro O q c hc hs hcoc
    cases q with
    | zero => exact glue0 F hF O _ c hc hcoc
    | succ q =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    -- the part of `c` on the subsets of `s`
    let c' : (sys F O).Cochain := fun I => if I ⊆ s then c I else 0
    have hc' : (sys F O).Conc (q + 2) c' := fun I hI => by simp [c', hc I hI]
    have hs' : (sys F O).Supp s c' := fun I hI => by simp [c', hI]
    have hdc' : ∀ J ⊆ s, (sys F O).d c' J = (sys F O).d c J := by
      intro J hJ
      rw [System.d_apply, System.d_apply]
      refine sum_congr rfl fun i _ => ?_
      simp [c', (erase_subset i J).trans hJ]
    have hcoc' : ∀ J ⊆ s, (sys F O).d c' J = 0 := fun J hJ => by
      rw [hdc' J hJ]; exact hcoc J (hJ.trans (subset_insert a s))
    obtain ⟨b', hb'c, hb's, hb'⟩ := ih O (q + 1) c' hc' hs' hcoc'
    -- the shifted system and the corrected `a`-part
    let O'' := O.shift a
    let e : (sys F O'').Cochain := fun I => if I ⊆ s then
      c (insert a I) - (-1 : ℤ) ^ (q + 1) • (sys F O).ρ (subset_insert a I) (b' I) else 0
    have hec : (sys F O'').Conc (q + 1) e := by
      intro I hI
      by_cases hIs : I ⊆ s
      · have haI : a ∉ I := fun h => has (hIs h)
        simp only [e, hIs, if_true]
        rw [hc (insert a I) (by rw [card_insert_of_notMem haI]; omega), hb'c I hI, map_zero,
          smul_zero, sub_zero]
      · simp [e, hIs]
    have hes : (sys F O'').Supp s e := fun I hI => by simp [e, hI]
    have hecoc : ∀ J ⊆ s, (sys F O'').d e J = 0 := by
      intro J hJ
      by_cases hJc : J.card = q + 2
      · have haJ : ∀ x ∈ J, x < a := fun x hx => ha x (hJ hx)
        have hcJ := hcoc (insert a J) (insert_subset_insert a hJ)
        rw [System.d_insert_max _ c haJ] at hcJ
        have hdb := hb' J hJ
        simp only [c', hJ, if_true] at hdb
        rw [System.d_apply]
        have hterm : ∀ i ∈ J, sgn i (J.erase i) • (sys F O'').ρ (erase_subset i J) (e (J.erase i)) =
            sgn i (J.erase i) • (sys F O).ρ (insert_subset_insert a (erase_subset i J))
              (c (insert a (J.erase i))) -
            (-1 : ℤ) ^ (q + 1) • sgn i (J.erase i) •
              (sys F O).ρ ((erase_subset i J).trans (subset_insert a J)) (b' (J.erase i)) := by
          intro i _
          simp only [e, (erase_subset i J).trans hJ, if_true, map_sub, map_zsmul, smul_sub,
            sys_ρ]
          rw [smul_comm]
          erw [sres_sres]
          rfl
        rw [sum_congr rfl hterm, sum_sub_distrib, ← smul_sum]
        have hsum : ∑ i ∈ J, sgn i (J.erase i) •
            (sys F O).ρ ((erase_subset i J).trans (subset_insert a J)) (b' (J.erase i)) =
            (sys F O).ρ (subset_insert a J) (c J) := by
          rw [← hdb, System.d_apply, map_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [map_zsmul, System.ρ_comp]
        rw [hsum]
        have h2 : ∑ x ∈ J, sgn x (J.erase x) • (sys F O).ρ
            (insert_subset_insert a (erase_subset x J)) (c (insert a (J.erase x))) =
            -((-1 : ℤ) ^ (q + 2) • (sys F O).ρ (subset_insert a J) (c J)) := by
          rw [hJc] at hcJ
          exact eq_neg_of_add_eq_zero_right hcJ
        rw [h2, pow_succ (-1 : ℤ) (q + 1), mul_neg_one, neg_smul, neg_neg, sub_self]
      · exact System.Conc.d hec J hJc
    obtain ⟨b'', hb''c, hb''s, hb''⟩ := ih O'' q e hec hes hecoc
    -- assemble the primitive
    let b : (sys F O).Cochain := fun I => if I ⊆ s then b' I else
      if h : a ∈ I ∧ I.erase a ⊆ s then
        (sys F O).ρ (insert_erase h.1).subset (b'' (I.erase a)) else 0
    have hbc : (sys F O).Conc (q + 1) b := by
      intro I hI
      by_cases hIs : I ⊆ s
      · simp [b, hIs, hb'c I hI]
      · simp only [b, hIs, if_false]
        split_ifs with h
        · rw [hb''c (I.erase a) (by rw [card_erase_of_mem h.1]; have := card_pos.2 ⟨a, h.1⟩; omega),
            map_zero]
        · rfl
    refine ⟨b, hbc, ?_, ?_⟩
    · intro I hI
      have hIs : ¬ I ⊆ s := fun h => hI (h.trans (subset_insert a s))
      have h2 : ¬ (a ∈ I ∧ I.erase a ⊆ s) := by
        rintro ⟨h1, h2⟩
        apply hI
        intro x hx
        by_cases hxa : x = a
        · rw [hxa]; exact mem_insert_self a s
        · exact mem_insert_of_mem (h2 (mem_erase.2 ⟨hxa, hx⟩))
      simp [b, hIs, h2]
    · intro J hJ
      by_cases hJs : J ⊆ s
      · have : (sys F O).d b J = (sys F O).d b' J := by
          rw [System.d_apply, System.d_apply]
          refine sum_congr rfl fun i _ => ?_
          simp [b, (erase_subset i J).trans hJs]
        rw [this, hb' J hJs]
        simp [c', hJs]
      · have haJ : a ∈ J := by
          by_contra h
          exact hJs fun x hx => (mem_insert.1 (hJ hx)).resolve_left (fun hxa => h (hxa ▸ hx))
        obtain ⟨I, hIs, rfl⟩ : ∃ I, I ⊆ s ∧ J = insert a I := by
          refine ⟨J.erase a, ?_, (insert_erase haJ).symm⟩
          intro x hx
          exact (mem_insert.1 (hJ (mem_of_mem_erase hx))).resolve_left (ne_of_mem_erase hx)
        have haI : a ∉ I := fun h => has (hIs h)
        by_cases hIc : I.card = q + 1
        · have haI' : ∀ x ∈ I, x < a := fun x hx => ha x (hIs hx)
          rw [System.d_insert_max _ b haI']
          have hbI : b I = b' I := by simp [b, hIs]
          have hbins : ∀ i ∈ I, (sys F O).ρ (insert_subset_insert a (erase_subset i I))
              (b (insert a (I.erase i))) =
              (sys F O'').ρ (erase_subset i I) (b'' (I.erase i)) := by
            intro i _
            have hn : ¬ insert a (I.erase i) ⊆ s := fun h => has (h (mem_insert_self _ _))
            have hm : a ∈ insert a (I.erase i) ∧ (insert a (I.erase i)).erase a ⊆ s := by
              refine ⟨mem_insert_self _ _, ?_⟩
              rw [erase_insert (fun h => haI (mem_of_mem_erase h))]
              exact (erase_subset i I).trans hIs
            have hb1 : b (insert a (I.erase i)) = (sys F O).ρ (insert_erase hm.1).subset
                (b'' ((insert a (I.erase i)).erase a)) := by
              simp only [b, hn, if_false]
              rw [dif_pos hm]
            rw [hb1, System.ρ_comp]
            have he : (insert a (I.erase i)).erase a = I.erase i :=
              erase_insert (fun h => haI (mem_of_mem_erase h))
            exact System.ρ_congr (S := sys F O'') he (by rw [he]; exact erase_subset i I)
              (erase_subset i I) b''
          rw [hbI, sum_congr rfl fun i hi => by rw [hbins i hi]]
          have hd'' := hb'' I hIs
          rw [System.d_apply] at hd''
          rw [hd'']
          simp only [e, hIs, if_true, hIc]
          abel
        · have h1 : (sys F O).d b (insert a I) = 0 :=
            System.Conc.d hbc _ (by rw [card_insert_of_notMem haI]; omega)
          rw [h1, hc _ (by rw [card_insert_of_notMem haI]; omega)]

end ArithCoh.SheafCech
