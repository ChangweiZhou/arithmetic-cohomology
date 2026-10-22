module

public import RequestProject.PNSerreDuality.LaurentTotal

/-!
# Degree-local total trace maps

A total cochain in degree `k` has columns only in `[k-N,k]`, even when the polynomial
complex has infinitely many columns. The primal and transposed dual totals therefore have
finite column support in each degree. The residue pairing uses `[-k,N-k]` in dual degree `k`;
one common finite window proves the differential identity in adjacent degrees.

This file constructs the actual all-degree chain map. It does not identify the S3B
augmentation or assert K-projectivity or a quasi-isomorphism.
-/

@[expose] public section
noncomputable section

open CategoryTheory Finset ArithCoh.CechSys ArithCoh.Laurent

namespace ArithCoh.PNSerre

variable {R : Type} [CommRing R] {N : ℕ}

/-- A total cochain is zero outside its finite column window. -/
lemma totTerm_eq_zero_of_outside (P : PolyData R N) {inc : ℤ → ℕ → Prop} {k : ℤ}
    {x : Amb R N} (hx : x ∈ totTerm P inc k) (j : ℤ) (l : ℕ)
    (hj : j ∉ Icc (k - N) k) : x j l = 0 := by
  by_cases hi : inc j l
  · have hm := (hx j l).1 hi
    by_cases hlo : k - N ≤ j
    · exact eq_zero_of_mem_laurentTerm_neg hm (by simp only [mem_Icc] at hj; omega)
    · exact eq_zero_of_mem_laurentTerm_gt hm (by omega)
  · exact (hx j l).2 hi

/-- The support assertion for either choice of total signs. -/
lemma totTerm_column_support (P : PolyData R N) {inc : ℤ → ℕ → Prop} {k : ℤ}
    {x : Amb R N} (hx : x ∈ totTerm P inc k) (j : ℤ) (l : ℕ) (hne : x j l ≠ 0) :
    j ∈ Icc (k - N) k := by
  by_contra hj
  exact hne (totTerm_eq_zero_of_outside P hx j l hj)

/-- Enlarging or shrinking a sum window does not change the pairing when it still contains
all nonzero primal columns. -/
lemma totPairing_eq_of_support (P : PolyData R N) (B C : Finset ℤ) (k : ℤ) (y x : Amb R N)
    (hB : ∀ j l, x j l ≠ 0 → j ∈ B) (hC : ∀ j l, x j l ≠ 0 → j ∈ C) :
    totPairing R N P B k y x = totPairing R N P C k y x := by
  classical
  rw [totPairing_apply, totPairing_apply]
  have hsupp (j : ℤ)
      (hj : (∑ l ∈ range (P.rank j), laurentPairing (N - k - j).toNat (x j l) (y (-j) l)) ≠ 0) :
      j ∈ B ∧ j ∈ C := by
    obtain ⟨l, -, hl⟩ := exists_ne_zero_of_sum_ne_zero hj
    have hx : x j l ≠ 0 := by
      intro h0
      rw [h0, laurentPairing_zero_left] at hl
      exact hl rfl
    exact ⟨hB j l hx, hC j l hx⟩
  exact Finset.sum_bij_ne_zero (fun a _ _ => a) (fun a _ ha => (hsupp a ha).2)
    (fun _ _ _ _ _ _ hab => hab)
    (fun b _ hb => ⟨b, (hsupp b hb).1, hb, rfl⟩) (fun _ _ _ => rfl)

/-- The same total differential identity needs only the supports of the two cochains. -/
theorem totPairing_chain_of_support (P : PolyData R N) {inc : ℤ → ℕ → Prop} (ok : IncOK P inc)
    (B : Finset ℤ) (i : ℤ) (y x : Amb R N)
    (hBx : ∀ j l, x j l ≠ 0 → j ∈ B)
    (hBy : ∀ j l, y (-j) l ≠ 0 → j ∈ B)
    (hy : y ∈ (totG R N P inc ok).X i) (hx : x ∈ (totT R N P inc ok).X (N - (i + 1))) :
    totPairing R N P B (i + 1) ((totG R N P inc ok).D i y) x =
      ((N - i : ℤ).negOnePow : ℤ) •
        totPairing R N P B i y ((totT R N P inc ok).D (N - (i + 1)) x) := by
  set ε : ℤ := ((N - i : ℤ).negOnePow : ℤ) with hε
  -- membership in components
  have hxm : ∀ j l, inc j l → x j l ∈ laurentTerm R N (P.deg j) (N - (i + 1) - j) :=
    fun j l h => (hx j l).1 h
  have hx0 : ∀ j l, ¬ inc j l → x j l = 0 := fun j l h => (hx j l).2 h
  have hym : ∀ j l, inc j l → y (-j) l ∈ laurentTerm R N (P.dual.deg (-j)) (i - -j) :=
    fun j l h => (hy (-j) l).1 (by simpa using h)
  have hy0 : ∀ j l, ¬ inc j l → y (-j) l = 0 := fun j l h => (hy (-j) l).2 (by simpa using h)
  -- expand the dual differential, dropping the slot condition
  have hL : ∀ j l, laurentPairing (N - (i + 1) - j).toNat (x j l)
      ((totG R N P inc ok).D i y (-j) l) =
      laurentPairing (N - (i + 1) - j).toNat (x j l) ((constSys (Fin (N + 1)) R).d (y (-j) l)) +
        ε • ∑ l' ∈ range (P.rank (j + 1)), laurentPairing (N - i - (j + 1)).toNat
          (mulCochain (P.mat (j + 1) l' l) (x j l)) (y (-(j + 1)) l') := by
    intro j l
    change laurentPairing _ (x j l) (totD P.dual (fun j l => inc (-j) l) (fun _ => 1)
      (((N : ℤ) - i).negOnePow) y (-j) l) = _
    rw [totD_apply]
    by_cases hjl : inc j l
    · rw [if_pos (by simpa using hjl), laurentPairing_add_right', laurentPairing_zsmul_right,
        laurentPairing_zsmul_right, Units.val_one, one_smul, laurentPairing_sum_right]
      congr 2
      rw [show P.dual.rank (-j - 1) = P.rank (j + 1) by simp [PolyData.dual_rank]; ring_nf]
      refine sum_congr rfl fun l' _ => ?_
      rw [PolyData.dual_mat, ← laurentPairing_mulCochain,
        show (N : ℤ) - (i + 1) - j = N - i - (j + 1) by ring, show 1 - -j = j + 1 by ring,
        show -j - 1 = -(j + 1) by ring]
    · rw [hx0 j l hjl, laurentPairing_zero_left, laurentPairing_zero_left]
      simp [laurentPairing_zero_left, mulCochain_zero]
  -- expand the primal differential, dropping the slot condition
  have hR : ∀ j l, laurentPairing (N - i - j).toNat ((totT R N P inc ok).D (N - (i + 1)) x j l)
      (y (-j) l) =
      laurentPairing (N - i - j).toNat ((j.negOnePow : ℤ) • (constSys (Fin (N + 1)) R).d (x j l))
        (y (-j) l) +
        ∑ l' ∈ range (P.rank (j - 1)), laurentPairing (N - i - j).toNat
          (mulCochain (P.mat j l l') (x (j - 1) l')) (y (-j) l) := by
    intro j l
    change laurentPairing _ (totD P inc (fun j => j.negOnePow) 1 x j l) (y (-j) l) = _
    rw [totD_apply]
    by_cases hjl : inc j l
    · rw [if_pos hjl, laurentPairing_add_left, laurentPairing_zsmul_left, Units.val_one,
        one_smul, laurentPairing_sum_left]
    · rw [if_neg hjl, hy0 j l hjl, laurentPairing_zero_right, laurentPairing_zero_right]
      simp [laurentPairing_zero_right]
  rw [totPairing_apply, totPairing_apply]
  simp_rw [hL, hR]
  simp only [sum_add_distrib, smul_add, smul_sum]
  congr 1
  · -- vertical parts, termwise
    refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
    by_cases hjl : inc j l
    · have := slotPairing_chain (P.deg j) (P.dual.deg (-j)) j i (y (-j) l) (x j l)
        (hym j l hjl) (hxm j l hjl)
      rw [Units.val_one, one_smul] at this
      rw [this]
    · rw [hx0 j l hjl, hy0 j l hjl]
      simp [laurentPairing_zero_right, map_zero]
  · -- horizontal parts: shift the column index
    set h : ℤ → R := fun j => ∑ l ∈ range (P.rank j), ∑ l' ∈ range (P.rank (j + 1)),
      ε • laurentPairing (N - i - (j + 1)).toNat (mulCochain (P.mat (j + 1) l' l) (x j l))
        (y (-(j + 1)) l') with hh
    have hsupp : ∀ j, h j ≠ 0 → j ∈ B ∧ j + 1 ∈ B := by
      intro j hne
      obtain ⟨l, -, hl⟩ := exists_ne_zero_of_sum_ne_zero hne
      obtain ⟨l', -, hl'⟩ := exists_ne_zero_of_sum_ne_zero hl
      refine ⟨hBx j l ?_, hBy (j + 1) l' ?_⟩
      · intro hc
        rw [hc, mulCochain_zero, laurentPairing_zero_left, smul_zero] at hl'
        exact hl' rfl
      · intro hc
        rw [hc, laurentPairing_zero_right, smul_zero] at hl'
        exact hl' rfl
    change ∑ j ∈ B, h j = _
    rw [← sum_shift_one B h hsupp]
    refine sum_congr rfl fun j _ => ?_
    simp only [hh, show j - 1 + 1 = j by ring]
    rw [sum_comm]


/-- The residue pairing with a finite window that depends on total degree. -/
def localTotPairing (P : PolyData R N) (k : ℤ) : Amb R N →ₗ[R] Amb R N →ₗ[R] R :=
  totPairing R N P (Icc (-k) (N - k)) k

/-- Adjacent degree windows yield the actual shifted-dual differential identity. -/
theorem localTotPairing_chain (P : PolyData R N) {inc : ℤ → ℕ → Prop} (ok : IncOK P inc)
    (i : ℤ) (y x : Amb R N)
    (hy : y ∈ (totG R N P inc ok).X i)
    (hx : x ∈ (totT R N P inc ok).X (N - (i + 1))) :
    localTotPairing P (i + 1) ((totG R N P inc ok).D i y) x =
      ((N - i : ℤ).negOnePow : ℤ) •
        localTotPairing P i y ((totT R N P inc ok).D (N - (i + 1)) x) := by
  let B := Icc (-i - 1) (N - i)
  have hBx : ∀ j l, x j l ≠ 0 → j ∈ B := by
    intro j l hne
    have h := totTerm_column_support P hx j l hne
    simp only [mem_Icc] at h ⊢
    dsimp [B]
    simp only [mem_Icc]
    omega
  have hBy : ∀ j l, y (-j) l ≠ 0 → j ∈ B := by
    intro j l hne
    have h := totTerm_column_support P.dual hy (-j) l hne
    simp only [mem_Icc] at h
    dsimp [B]
    simp only [mem_Icc]
    omega
  have hDx := (totT R N P inc ok).D_mem (N - (i + 1)) x hx
  have hleft : localTotPairing P (i + 1) ((totG R N P inc ok).D i y) x =
      totPairing R N P B (i + 1) ((totG R N P inc ok).D i y) x := by
    apply totPairing_eq_of_support
    · intro j l hne
      have h := totTerm_column_support P hx j l hne
      simp only [mem_Icc] at h ⊢
      omega
    · exact hBx
  have hright : localTotPairing P i y ((totT R N P inc ok).D (N - (i + 1)) x) =
      totPairing R N P B i y ((totT R N P inc ok).D (N - (i + 1)) x) := by
    apply totPairing_eq_of_support
    · intro j l hne
      have h := totTerm_column_support P hDx j l hne
      simp only [mem_Icc] at h ⊢
      omega
    · intro j l hne
      have h := totTerm_column_support P hDx j l hne
      simp only [mem_Icc] at h
      dsimp [B]
      simp only [mem_Icc]
      omega
  rw [hleft, hright]
  exact totPairing_chain_of_support P ok B i y x hBx hBy hy hx

variable (R N) in
/-- The trace-induced cochain map for arbitrary polynomial data, with no finite global column
bound. Both total terms have finite column windows in every degree. -/
def localTotTraceMap (P : PolyData R N) (inc : ℤ → ℕ → Prop) (ok : IncOK P inc) :
    (totG R N P inc ok).complex ⟶ dualCx (totT R N P inc ok).complex N :=
  GradedCx.toDualCx (totG R N P inc ok) (totT R N P inc ok) N (localTotPairing P)
    (fun i y x hy hx => localTotPairing_chain P ok i y x hy hx)

lemma localTotTraceMap_apply (P : PolyData R N) (inc : ℤ → ℕ → Prop) (ok : IncOK P inc)
    (k : ℤ) (y : (totG R N P inc ok).X k) (x : (totT R N P inc ok).X (N - k)) :
    ((localTotTraceMap R N P inc ok).f k).hom y x =
      ∑ j ∈ Icc (-k) (N - k), ∑ l ∈ range (P.rank j),
        laurentPairing (N - k - j).toNat (x.1 j l) (y.1 (-j) l) :=
  totPairing_apply P _ k y.1 x.1

/-- On a globally finite slot set the new map is literally the previously defined map. -/
theorem localTotTraceMap_eq_totTraceMap (P : PolyData R N) (inc : ℤ → ℕ → Prop)
    (ok : IncOK P inc) (B : Finset ℤ) (hB : ∀ j l, inc j l → j ∈ B) :
    localTotTraceMap R N P inc ok = totTraceMap R N P inc ok B hB := by
  refine HomologicalComplex.hom_ext _ _ fun k => ModuleCat.hom_ext (LinearMap.ext fun y =>
    LinearMap.ext fun x => ?_)
  change localTotPairing P k y.1 x.1 = totPairing R N P B k y.1 x.1
  apply totPairing_eq_of_support
  · intro j l hne
    have h := totTerm_column_support P x.2 j l hne
    simp only [mem_Icc] at h ⊢
    omega
  · intro j l hne
    apply hB j l
    by_contra hj
    exact hne ((x.2 j l).2 hj)

end ArithCoh.PNSerre
