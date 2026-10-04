module

public import RequestProject.PNSerreDuality.LaurentRetraction

/-! The top Laurent residue on O(-2) over P1, with an explicit boundary primitive. -/

@[expose] public section
noncomputable section

open Finset ArithCoh.CechSys ArithCoh.Laurent

namespace ArithCoh.PNSerre

def p1TopResidue : (constSys (Fin 2) ℤ).Cochain →ₗ[ℤ] ℤ where
  toFun c := c univ (topExp 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma p1TopExponent_unique {α : Fin 2 → ℤ} (hs : ∑ i, α i = -2)
    (hn : ∀ i, α i < 0) : α = topExp 1 := by
  have h0 := hn 0
  have h1 := hn 1
  simp only [Fin.sum_univ_two] at hs
  funext i
  fin_cases i
  · change α 0 = -1
    omega
  · change α 1 = -1
    omega

lemma p1TopExponent_neg : ArithCoh.Laurent.neg (topExp 1) = univ := by
  ext i
  simp [ArithCoh.Laurent.neg, topExp]

lemma p1NegPart_top (c : (constSys (Fin 2) ℤ).Cochain)
    (hc : AdmC (-2) c) :
    ArithCoh.Laurent.negPart (c univ) = Finsupp.single (topExp 1) (p1TopResidue c) := by
  ext α
  by_cases ha : α = topExp 1
  · subst α
    simp only [negPart_apply, p1TopExponent_neg, if_true, Finsupp.single_eq_same]
    rfl
  · have hz : ArithCoh.Laurent.negPart (c univ) α = 0 := by
      rw [negPart_apply]
      split_ifs with hn
      · by_contra hne
        have hs := (hc univ α (Finsupp.mem_support_iff.mpr hne)).1
        exact ha (p1TopExponent_unique hs (fun i => mem_neg.mp (hn.symm ▸ mem_univ i)))
      · rfl
    rw [hz]
    simp [Finsupp.single_apply, ha, Ne.symm ha]

lemma p1TopResidue_d (c : (constSys (Fin 2) ℤ).Cochain)
    (hc : AdmC (-2) c) : p1TopResidue ((constSys (Fin 2) ℤ).d c) = 0 := by
  have h := congrArg (fun p : L (Fin 2) ℤ => p (topExp 1)) (negPart_d_univ hc)
  simpa only [negPart_apply, p1TopExponent_neg, if_true, Finsupp.zero_apply] using h

lemma p1TopResidue_topC (r : ℤ) :
    p1TopResidue (topC (Finsupp.single (topExp 1) r)) = r := by
  change topC (Finsupp.single (topExp 1) r) univ (topExp 1) = r
  rw [topC_univ, Finsupp.single_eq_same]

lemma p1TopRepresentative_mem (r : ℤ) :
    topC (Finsupp.single (topExp 1) r) ∈ laurentTerm ℤ 1 (-2) 1 := by
  apply HNsub_le_laurentTerm
  apply topC_mem_HNsub
  intro α hα
  have ha : α = topExp 1 := mem_singleton.1 (Finsupp.support_single_subset hα)
  subst α
  apply mem_negFin.mpr
  constructor
  · intro i
    exact show (-1 : ℤ) < 0 by decide
  · simp [topExp]

/-- Every top cochain differs from its residue representative by the boundary
of the already constructed Laurent contraction. -/
theorem p1TopResidue_decomposition (c : (constSys (Fin 2) ℤ).Cochain)
    (hc : c ∈ laurentTerm ℤ 1 (-2) 1) :
    c = (constSys (Fin 2) ℤ).d (hFun ℤ 1 1 c) +
      topC (Finsupp.single (topExp 1) (p1TopResidue c)) := by
  have hd : (constSys (Fin 2) ℤ).d c = 0 :=
    eq_zero_of_mem_laurentTerm_gt (laurentTerm_d hc) (by decide)
  have h := retraction_identity (R := ℤ) (N := 1) (by decide) hc
  rw [hd, map_zero, zero_add, show projFun ℤ 1 1 = projN ℤ 1 by norm_num [projFun],
    projN_apply, p1NegPart_top c hc.1] at h
  exact h

lemma p1TopPrimitive_mem (c : (constSys (Fin 2) ℤ).Cochain)
    (hc : c ∈ laurentTerm ℤ 1 (-2) 1) :
    hFun ℤ 1 1 c ∈ laurentTerm ℤ 1 (-2) 0 := hFun_mem hc

end ArithCoh.PNSerre
