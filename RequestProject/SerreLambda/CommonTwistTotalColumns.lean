module

public import RequestProject.SerreLambda.CommonTwistTotalSheafResolution

/-! Actual common-column insertion and the original Laurent differential. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex Finset
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Curves ArithCoh.SheafCoh
  ArithCoh.TwistGeneration ArithCoh.Laurent ArithCoh.PNSerre

namespace ArithCoh.SerreLambda
variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F G : (space R N).Modules) [F.IsFinitePresentation] [G.IsFinitePresentation]
  (f : F ⟶ G) (hN : 0 < N)

open scoped Classical in
def commonTwistTotalColumnInsert (m q : ℕ) (k : ℤ) (hk : k + m = q) :
    actualModuleCochains (commonTwistTerm R N F G f m) q →ₗ[R] (commonTwistTotalCech R N F G f hN).X k where
  toFun c := ⟨fun j l => if hj : j = -(m : ℤ) then
    if hl : l < (commonTwistPresentation R N F G f m).rank then
      (twistSumCechLaurentEquiv (R := R) (N := N)
        (fun _ : Fin (commonTwistPresentation R N F G f m).rank =>
          -((commonTwistPresentation R N F G f m).degree : ℤ)) q c ⟨l, hl⟩).1 else 0 else 0, by
    intro j l
    dsimp only
    constructor
    · intro _
      split_ifs with hj hl
      · change _ ∈ laurentTerm R N (commonTwistDeg R N F G f j) (k - j)
        rw [commonTwistDeg_nat R N F G f m hj, show k - j = q by omega]
        exact (twistSumCechLaurentEquiv (R := R) (N := N)
          (fun _ : Fin (commonTwistPresentation R N F G f m).rank =>
            -((commonTwistPresentation R N F G f m).degree : ℤ)) q c ⟨l, hl⟩).2
      · exact zero_mem _
      · exact zero_mem _
    · intro hnot
      split_ifs with hj hl
      · exfalso
        apply hnot
        change l < commonTwistRank R N F G f j
        rwa [commonTwistRank_nat R N F G f m hj]
      · rfl
      · rfl⟩
  map_add' c d := by
    classical
    apply Subtype.ext
    funext j l
    let e := twistSumCechLaurentEquiv (R := R) (N := N)
      (fun _ : Fin (commonTwistPresentation R N F G f m).rank =>
        -((commonTwistPresentation R N F G f m).degree : ℤ)) q
    change (if hj : j = -(m : ℤ) then
        if hl : l < (commonTwistPresentation R N F G f m).rank then
          (e (c + d) ⟨l, hl⟩).1 else 0 else 0) =
      (if hj : j = -(m : ℤ) then
        if hl : l < (commonTwistPresentation R N F G f m).rank then
          (e c ⟨l, hl⟩).1 else 0 else 0) +
      (if hj : j = -(m : ℤ) then
        if hl : l < (commonTwistPresentation R N F G f m).rank then
          (e d ⟨l, hl⟩).1 else 0 else 0)
    by_cases hj : j = -(m : ℤ) <;>
      by_cases hl : l < (commonTwistPresentation R N F G f m).rank <;> simp [hj, hl]
  map_smul' r c := by
    classical
    apply Subtype.ext
    funext j l
    let e := twistSumCechLaurentEquiv (R := R) (N := N)
      (fun _ : Fin (commonTwistPresentation R N F G f m).rank =>
        -((commonTwistPresentation R N F G f m).degree : ℤ)) q
    change (if hj : j = -(m : ℤ) then
        if hl : l < (commonTwistPresentation R N F G f m).rank then
          (e (r • c) ⟨l, hl⟩).1 else 0 else 0) =
      r • (if hj : j = -(m : ℤ) then
        if hl : l < (commonTwistPresentation R N F G f m).rank then
          (e c ⟨l, hl⟩).1 else 0 else 0)
    by_cases hj : j = -(m : ℤ) <;>
      by_cases hl : l < (commonTwistPresentation R N F G f m).rank <;> simp [hj, hl]

lemma commonTwistTotalColumnInsert_other (m q : ℕ) (k : ℤ) (hk : k + m = q)
    (c : actualModuleCochains (commonTwistTerm R N F G f m) q) {j : ℤ}
    (hj : j ≠ -(m : ℤ)) (l : ℕ) : (commonTwistTotalColumnInsert R N F G f hN m q k hk c).1 j l = 0 := by
  simp [commonTwistTotalColumnInsert, hj]

lemma commonTwistTotalColumnInsert_same (m q : ℕ) (k : ℤ) (hk : k + m = q)
    (c : actualModuleCochains (commonTwistTerm R N F G f m) q)
    (l : Fin (commonTwistPresentation R N F G f m).rank) :
    (commonTwistTotalColumnInsert R N F G f hN m q k hk c).1 (-(m : ℤ)) l =
      (twistSumCechLaurentEquiv (R := R) (N := N)
        (fun _ : Fin (commonTwistPresentation R N F G f m).rank =>
          -((commonTwistPresentation R N F G f m).degree : ℤ)) q c l).1 := by
  simp [commonTwistTotalColumnInsert, l.2]

lemma commonTwistColumnActual_insert (m q : ℕ) (k : ℤ) (hk : k + m = q)
    (c : actualModuleCochains (commonTwistTerm R N F G f m) q) :
    commonTwistColumnActual R N F G f hN m q k hk (commonTwistTotalColumnInsert R N F G f hN m q k hk c) = c := by
  apply (twistSumCechLaurentEquiv (R := R) (N := N)
    (fun _ : Fin (commonTwistPresentation R N F G f m).rank =>
      -((commonTwistPresentation R N F G f m).degree : ℤ)) q).injective
  rw [commonTwistColumnActual_laurent]
  funext l
  apply Subtype.ext
  exact commonTwistTotalColumnInsert_same R N F G f hN m q k hk c l

/-- The actual total differential in any nonpositive S3B column. -/
lemma commonTwistTotal_d_column (m : ℕ) (k : ℤ) (x : (commonTwistTotalCech R N F G f hN).X k)
    (l : Fin (commonTwistPresentation R N F G f m).rank) :
    (((commonTwistTotalCech R N F G f hN).d k (k + 1)).hom x).1 (-(m : ℤ)) l =
      ((-(m : ℤ)).negOnePow : ℤ) • (constSys (Fin (N + 1)) R).d (x.1 (-(m : ℤ)) l) +
      ∑ l' : Fin (commonTwistPresentation R N F G f (m + 1)).rank,
        mulCochain (twistSumMat R N (commonTwistDifferential R N F G f m) l l')
          (x.1 (-((m + 1 : ℕ) : ℤ)) l') := by
  classical
  let P := commonTwistPolyData R N F G f hN
  change (if k + 1 = k + 1 then totD P (allSlots P) (fun j => j.negOnePow) 1 x.1 else 0)
    (-(m : ℤ)) l = _
  rw [if_pos rfl, totD_apply, if_pos (show allSlots P (-(m : ℤ)) l from by
    change l.1 < commonTwistRank R N F G f (-(m : ℤ))
    rw [commonTwistRank_nat R N F G f m rfl]
    exact l.2)]
  simp only [Units.val_one, one_smul]
  congr 1
  rw [show -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) by omega]
  change ∑ l' ∈ Finset.range (commonTwistRank R N F G f (-((m + 1 : ℕ) : ℤ))),
      mulCochain (commonTwistMat R N F G f (-(m : ℤ)) l l') (x.1 (-((m + 1 : ℕ) : ℤ)) l') = _
  rw [commonTwistRank_nat R N F G f (m + 1) rfl]
  rw [← Fin.sum_univ_eq_sum_range (fun l' =>
    mulCochain (commonTwistMat R N F G f (-(m : ℤ)) l l') (x.1 (-((m + 1 : ℕ) : ℤ)) l'))]
  apply Finset.sum_congr rfl
  intro l' _
  rw [commonTwistMat_nat R N F G f m rfl l l' l.2 l'.2]

/-- Inserting another original column does not change this one. -/
theorem commonTwistTotalColumnActual_insert_other
    (m m' q q' : ℕ) (k : ℤ) (hk : k + m = q) (hk' : k + m' = q')
    (hmm' : m ≠ m') (c : actualModuleCochains (commonTwistTerm R N F G f m') q') :
    commonTwistColumnActual R N F G f hN m q k hk
      (commonTwistTotalColumnInsert R N F G f hN m' q' k hk' c) = 0 := by
  apply (twistSumCechLaurentEquiv (R := R) (N := N)
    (fun _ : Fin (commonTwistPresentation R N F G f m).rank =>
      -((commonTwistPresentation R N F G f m).degree : ℤ)) q).injective
  rw [commonTwistColumnActual_laurent, map_zero]
  funext l
  apply Subtype.ext
  exact commonTwistTotalColumnInsert_other R N F G f hN m' q' k hk' c
    (j := -(m : ℤ)) (by omega) l

/-- Actual extraction and reconstruction retain all original slots, including
those outside the genuine rank where both sides vanish. -/
theorem commonTwistTotalColumnInsert_actual_same (m q : ℕ) (k : ℤ) (hk : k + m = q)
    (x : (commonTwistTotalCech R N F G f hN).X k) (l : ℕ) :
    (commonTwistTotalColumnInsert R N F G f hN m q k hk
      (commonTwistColumnActual R N F G f hN m q k hk x)).1 (-(m : ℤ)) l =
        x.1 (-(m : ℤ)) l := by
  classical
  by_cases hl : l < (commonTwistPresentation R N F G f m).rank
  · have h := commonTwistTotalColumnInsert_same R N F G f hN m q k hk
      (commonTwistColumnActual R N F G f hN m q k hk x) ⟨l, hl⟩
    rw [commonTwistColumnActual_laurent] at h
    exact h
  · have hx : x.1 (-(m : ℤ)) l = 0 := by
      apply (x.2 (-(m : ℤ)) l).2
      change ¬ l < commonTwistRank R N F G f (-(m : ℤ))
      rwa [commonTwistRank_nat R N F G f m rfl]
    simp [commonTwistTotalColumnInsert, hl, hx]

end ArithCoh.SerreLambda
