module

public import RequestProject.PNSerreDuality.S3BCechCone

/-! Actual single-column insertion and its differential, for the S3B cone correction. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex Finset
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.TwistGeneration
  ArithCoh.Laurent

namespace ArithCoh.PNSerre

variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F : (space R N).Modules) [F.IsFinitePresentation] (hN : 0 < N)

open scoped Classical in
def s3bColumnInsert (m q : ℕ) (k : ℤ) (hk : k + m = q) :
    actualModuleCochains (resolutionTerm R N F m) q →ₗ[R] (s3bTotalCech R N F hN).X k where
  toFun c := ⟨fun j l => if hj : j = -(m : ℤ) then
    if hl : l < (resolutionPresentation R N F m).rank then
      (twistSumCechLaurentEquiv (R := R) (N := N)
        (fun _ : Fin (resolutionPresentation R N F m).rank =>
          -((resolutionPresentation R N F m).degree : ℤ)) q c ⟨l, hl⟩).1 else 0 else 0, by
    intro j l
    dsimp only
    constructor
    · intro _
      split_ifs with hj hl
      · change _ ∈ laurentTerm R N (s3bDeg R N F j) (k - j)
        rw [s3bDeg_nat R N F m hj, show k - j = q by omega]
        exact (twistSumCechLaurentEquiv (R := R) (N := N)
          (fun _ : Fin (resolutionPresentation R N F m).rank =>
            -((resolutionPresentation R N F m).degree : ℤ)) q c ⟨l, hl⟩).2
      · exact zero_mem _
      · exact zero_mem _
    · intro hnot
      split_ifs with hj hl
      · exfalso
        apply hnot
        change l < s3bRank R N F j
        rwa [s3bRank_nat R N F m hj]
      · rfl
      · rfl⟩
  map_add' c d := by
    classical
    apply Subtype.ext
    funext j l
    by_cases hj : j = -(m : ℤ) <;>
      by_cases hl : l < (resolutionPresentation R N F m).rank <;> simp [hj, hl]
  map_smul' r c := by
    classical
    apply Subtype.ext
    funext j l
    by_cases hj : j = -(m : ℤ) <;>
      by_cases hl : l < (resolutionPresentation R N F m).rank <;> simp [hj, hl]

lemma s3bColumnInsert_other (m q : ℕ) (k : ℤ) (hk : k + m = q)
    (c : actualModuleCochains (resolutionTerm R N F m) q) {j : ℤ}
    (hj : j ≠ -(m : ℤ)) (l : ℕ) : (s3bColumnInsert R N F hN m q k hk c).1 j l = 0 := by
  simp [s3bColumnInsert, hj]

lemma s3bColumnInsert_same (m q : ℕ) (k : ℤ) (hk : k + m = q)
    (c : actualModuleCochains (resolutionTerm R N F m) q)
    (l : Fin (resolutionPresentation R N F m).rank) :
    (s3bColumnInsert R N F hN m q k hk c).1 (-(m : ℤ)) l =
      (twistSumCechLaurentEquiv (R := R) (N := N)
        (fun _ : Fin (resolutionPresentation R N F m).rank =>
          -((resolutionPresentation R N F m).degree : ℤ)) q c l).1 := by
  simp [s3bColumnInsert, l.2]

lemma s3bColumnActual_insert (m q : ℕ) (k : ℤ) (hk : k + m = q)
    (c : actualModuleCochains (resolutionTerm R N F m) q) :
    s3bColumnActual R N F hN m q k hk (s3bColumnInsert R N F hN m q k hk c) = c := by
  apply (twistSumCechLaurentEquiv (R := R) (N := N)
    (fun _ : Fin (resolutionPresentation R N F m).rank =>
      -((resolutionPresentation R N F m).degree : ℤ)) q).injective
  rw [s3bColumnActual_laurent]
  funext l
  apply Subtype.ext
  exact s3bColumnInsert_same R N F hN m q k hk c l

lemma s3bColumnInsert_d_below (m q : ℕ) (k : ℤ) (hk : k + m = q)
    (c : actualModuleCochains (resolutionTerm R N F m) q) (j : ℤ) (l : ℕ)
    (hj : k + 1 - j < q) :
    (((s3bTotalCech R N F hN).d k (k + 1)).hom
      (s3bColumnInsert R N F hN m q k hk c)).1 j l = 0 := by
  classical
  let P := s3bPolyData R N F hN
  change (if k + 1 = k + 1 then totD P (allSlots P) (fun j => j.negOnePow) 1
      (s3bColumnInsert R N F hN m q k hk c).1 else 0) j l = 0
  rw [if_pos rfl, totD_apply]
  split_ifs with hinc
  · rw [s3bColumnInsert_other R N F hN m q k hk c (j := j) (by omega) l,
      map_zero, smul_zero, zero_add, Units.val_one, one_smul]
    apply Finset.sum_eq_zero
    intro l' _
    rw [s3bColumnInsert_other R N F hN m q k hk c (j := j - 1) (by omega) l', mulCochain_zero]
  · rfl

/-- The actual total differential in any nonpositive S3B column. -/
lemma s3bTotal_d_column (m : ℕ) (k : ℤ) (x : (s3bTotalCech R N F hN).X k)
    (l : Fin (resolutionPresentation R N F m).rank) :
    (((s3bTotalCech R N F hN).d k (k + 1)).hom x).1 (-(m : ℤ)) l =
      ((-(m : ℤ)).negOnePow : ℤ) • (constSys (Fin (N + 1)) R).d (x.1 (-(m : ℤ)) l) +
      ∑ l' : Fin (resolutionPresentation R N F (m + 1)).rank,
        mulCochain (twistSumMat R N (s3bTwistDifferential R N F m) l l')
          (x.1 (-((m + 1 : ℕ) : ℤ)) l') := by
  classical
  let P := s3bPolyData R N F hN
  change (if k + 1 = k + 1 then totD P (allSlots P) (fun j => j.negOnePow) 1 x.1 else 0)
    (-(m : ℤ)) l = _
  rw [if_pos rfl, totD_apply, if_pos (show allSlots P (-(m : ℤ)) l from by
    change l.1 < s3bRank R N F (-(m : ℤ))
    rw [s3bRank_nat R N F m rfl]
    exact l.2)]
  simp only [Units.val_one, one_smul]
  congr 1
  rw [show -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) by omega]
  change ∑ l' ∈ Finset.range (s3bRank R N F (-((m + 1 : ℕ) : ℤ))),
      mulCochain (s3bMat R N F (-(m : ℤ)) l l') (x.1 (-((m + 1 : ℕ) : ℤ)) l') = _
  rw [s3bRank_nat R N F (m + 1) rfl]
  rw [← Fin.sum_univ_eq_sum_range (fun l' =>
    mulCochain (s3bMat R N F (-(m : ℤ)) l l') (x.1 (-((m + 1 : ℕ) : ℤ)) l'))]
  apply Finset.sum_congr rfl
  intro l' _
  rw [s3bMat_nat R N F m rfl l l' l.2 l'.2]

lemma s3bColumnInsert_horizontal (m q : ℕ) (k : ℤ) (hk : k + (m + 1 : ℕ) = q)
    (a : actualModuleCochains (resolutionTerm R N F (m + 1)) q) :
    s3bColumnActual R N F hN m q (k + 1) (by omega)
        (((s3bTotalCech R N F hN).d k (k + 1)).hom
          (s3bColumnInsert R N F hN (m + 1) q k hk a)) =
      moduleCechLinearMap (s3bTwistDifferential R N F m) q a := by
  apply (twistSumCechLaurentEquiv (R := R) (N := N)
    (fun _ : Fin (resolutionPresentation R N F m).rank =>
      -((resolutionPresentation R N F m).degree : ℤ)) q).injective
  rw [s3bColumnActual_laurent]
  funext l
  apply Subtype.ext
  have hm := twistSumCechLaurentEquiv_map (R := R) (N := N)
    (fun _ : Fin (resolutionPresentation R N F (m + 1)).rank =>
      -((resolutionPresentation R N F (m + 1)).degree : ℤ))
    (fun _ : Fin (resolutionPresentation R N F m).rank =>
      -((resolutionPresentation R N F m).degree : ℤ))
    (s3bTwistDifferential R N F m) q a l
  apply Eq.trans ?_ hm.symm
  have hd := s3bTotal_d_column R N F hN m k (s3bColumnInsert R N F hN (m + 1) q k hk a) l
  rw [s3bColumnInsert_other R N F hN (m + 1) q k hk a (j := -(m : ℤ)) (by omega) l,
    map_zero, smul_zero, zero_add] at hd
  apply hd.trans
  apply Finset.sum_congr rfl
  intro l' _
  exact congrArg (fun z => mulCochain (twistSumMat R N (s3bTwistDifferential R N F m) l l') z)
    (s3bColumnInsert_same R N F hN (m + 1) q k hk a l')

lemma s3bDifferential_column_eq_zero (m q : ℕ) (k : ℤ) (hk : k + (m + 1 : ℕ) = q)
    (x : (s3bTotalCech R N F hN).X k)
    (hdx : ((s3bTotalCech R N F hN).d k (k + 1)).hom x = 0)
    (hprev : ∀ l, x.1 (-(m : ℤ)) l = 0) :
    moduleCechLinearMap (s3bTwistDifferential R N F m) q
      (s3bColumnActual R N F hN (m + 1) q k hk x) = 0 := by
  apply (twistSumCechLaurentEquiv (R := R) (N := N)
    (fun _ : Fin (resolutionPresentation R N F m).rank =>
      -((resolutionPresentation R N F m).degree : ℤ)) q).injective
  rw [map_zero]
  funext l
  apply Subtype.ext
  have hm := twistSumCechLaurentEquiv_map (R := R) (N := N)
    (fun _ : Fin (resolutionPresentation R N F (m + 1)).rank =>
      -((resolutionPresentation R N F (m + 1)).degree : ℤ))
    (fun _ : Fin (resolutionPresentation R N F m).rank =>
      -((resolutionPresentation R N F m).degree : ℤ))
    (s3bTwistDifferential R N F m) q (s3bColumnActual R N F hN (m + 1) q k hk x) l
  rw [s3bColumnActual_laurent] at hm
  have hd := s3bTotal_d_column R N F hN m k x l
  simp only [hdx, Submodule.coe_zero, Pi.zero_apply, hprev, map_zero, smul_zero, zero_add] at hd
  exact hm.trans hd.symm

def s3bResolvedCoordinates (q : ℕ) (k : ℤ) (hk : k = q) :
    (sheafCechComplexZ (baseAction (pnBase R N) F) (pnSys R N)).X k ≃ₗ[R]
      actualModuleCochains F q :=
  ((sheafCechComplex (baseAction (pnBase R N) F) (pnSys R N)).extendXIso
    ComplexShape.embeddingUpNat hk.symm).toLinearEquiv

lemma s3bAugmentation_f_coordinates (q : ℕ) (k : ℤ) (hk : k = q)
    (x : (s3bTotalCech R N F hN).X k) :
    s3bResolvedCoordinates R N F q k hk (((s3bAugmentation R N F hN).f k).hom x) =
      moduleCechLinearMap (resolutionπ R N F 0) q
        (s3bColumnActual R N F hN 0 q k (by omega) x) := by
  subst k
  exact congrArg (fun f => (f.f q).hom x)
    (ComplexShape.embeddingUpNat.homRestrict_liftExtend (s3bAugmentationNat R N F hN)
      (s3bAugmentationNat_hasLift R N F hN))

lemma s3bAugmentation_f_eq_zero_of_column_zero (k : ℤ) (x : (s3bTotalCech R N F hN).X k)
    (hz : ∀ l, x.1 0 l = 0) : ((s3bAugmentation R N F hN).f k).hom x = 0 := by
  by_cases hk : k < 0
  · haveI := (ModuleCat.isZero_iff_subsingleton).mp (s3bResolvedCech_isZero R N F k (Or.inl hk))
    exact Subsingleton.elim _ _
  · obtain ⟨q, rfl⟩ : ∃ q : ℕ, k = (q : ℤ) := ⟨k.toNat, by omega⟩
    apply (s3bResolvedCoordinates R N F q q rfl).injective
    rw [map_zero, s3bAugmentation_f_coordinates]
    have hc : s3bColumnActual R N F hN 0 q q (by omega) x = 0 := by
      apply (twistSumCechLaurentEquiv (R := R) (N := N)
        (fun _ : Fin (resolutionPresentation R N F 0).rank =>
          -((resolutionPresentation R N F 0).degree : ℤ)) q).injective
      rw [s3bColumnActual_laurent, map_zero]
      funext l
      apply Subtype.ext
      exact hz l
    rw [hc, map_zero]

end ArithCoh.PNSerre
