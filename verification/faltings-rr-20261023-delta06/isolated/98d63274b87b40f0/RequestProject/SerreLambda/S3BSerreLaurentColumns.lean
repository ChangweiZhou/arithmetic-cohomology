module

public import RequestProject.PNSerreDuality.S3BDualSheafComplex
public import RequestProject.PNSerreDuality.S3BLocalTrace
public import RequestProject.PNSerreDuality.TwistSumCechLaurentEquiv
public import RequestProject.PNSerreDuality.S3BDualColumnSign

/-! The original global dual differential has the original transposed Laurent
matrix on actual Cech cochains, before the separately prescribed column sign. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Finset
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Curves ArithCoh.SheafCoh
  ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.Laurent ArithCoh.TwistGeneration

namespace ArithCoh.PNSerre

variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F : (space R N).Modules) [F.IsFinitePresentation] (hN : 0 < N)

/-- The unsigned literal coefficient equivalence in the original dual column. -/
def s3bDualCechLaurentEquiv (m q : ℕ) :
    actualModuleCochains (s3bAffineDualTerm R N F m) q ≃ₗ[R]
      (∀ b : Fin (resolutionPresentation R N F m).rank,
        laurentTerm R N (s3bAffineDualDegree R N F m) q) :=
  twistSumCechLaurentEquiv
    (fun _ : Fin (resolutionPresentation R N F m).rank =>
      s3bAffineDualDegree R N F m) q

/-- On the original Cech cochains the actual global map is exactly the
transposed matrix used by the already constructed all-column G_F. -/
theorem s3bDualCechLaurentEquiv_differential (m q : ℕ)
    (c : actualModuleCochains (s3bAffineDualTerm R N F m) q)
    (b : Fin (resolutionPresentation R N F (m + 1)).rank) :
    (s3bDualCechLaurentEquiv R N F (m + 1) q
      (moduleCechLinearMap (s3bDualSheafDifferential R N F m) q c) b).1 =
      ∑ b' : Fin (resolutionPresentation R N F m).rank,
        mulCochain ((s3bPolyData R N F hN).dual.mat ((m : ℤ) + 1) b b')
          (s3bDualCechLaurentEquiv R N F m q c b').1 := by
  funext I
  change ΛC (s3bAffineDualDegree R N F (m + 1))
      (fun J => (twistSumπ R N
        (fun _ : Fin (resolutionPresentation R N F (m + 1)).rank =>
          s3bAffineDualDegree R N F (m + 1)) b).app (stdInter R N J)
        ((s3bDualSheafDifferential R N F m).app (stdInter R N J) (c.1 J))) I =
    (∑ b' : Fin (resolutionPresentation R N F m).rank,
      mulCochain ((s3bPolyData R N F hN).dual.mat ((m : ℤ) + 1) b b')
        (ΛC (s3bAffineDualDegree R N F m) (fun J =>
          (twistSumπ R N (fun _ : Fin (resolutionPresentation R N F m).rank =>
            s3bAffineDualDegree R N F m) b').app (stdInter R N J) (c.1 J)))) I
  rw [Finset.sum_apply]
  by_cases hI : I.Nonempty
  · let a := hI.choose
    have ha : a ∈ I := hI.choose_spec
    rw [ΛC_pos _ _ hI, s3bDualSheafDifferential_app R N F _ a (Finset.inf_le ha)]
    simpa only [ΛC_pos _ _ hI, mulCochain] using
      s3bAffineDualDifferential_laurent R N F hN m hI ha (c.1 I) b
  · simp [ΛC, hI, mulCochain, toLaurentAlg_zero]

/-- Extract a retained positive dual column from the unchanged Laurent total. -/
def s3bDualColumnCoordinates (m q : ℕ) (k : ℤ) (hk : k = m + q) :
    (s3bDualTotalCech R N F hN).X k →ₗ[R]
      (∀ b : Fin (resolutionPresentation R N F m).rank,
        laurentTerm R N (s3bAffineDualDegree R N F m) q) where
  toFun x b := ⟨x.1 (m : ℤ) b, by
    have hm := (x.2 (m : ℤ) b).1 (show
      b.val < (s3bPolyData R N F hN).rank (-(m : ℤ)) from by
        change b.val < s3bRank R N F (-(m : ℤ))
        rw [s3bRank_nat R N F m rfl]
        exact b.isLt)
    change _ ∈ laurentTerm R N ((s3bPolyData R N F hN).dual.deg (m : ℤ))
      (k - m) at hm
    rw [s3bAffineDualDegree_eq_poly R N F hN m,
      show k - (m : ℤ) = q by omega] at hm
    exact hm⟩
  map_add' x y := by ext b; rfl
  map_smul' r x := by ext b; rfl

/-- Recover the actual complementary-twist cochain from that literal column. -/
def s3bDualColumnActual (m q : ℕ) (k : ℤ) (hk : k = m + q) :
    (s3bDualTotalCech R N F hN).X k →ₗ[R]
      actualModuleCochains (s3bAffineDualTerm R N F m) q :=
  (s3bDualCechLaurentEquiv R N F m q).symm.toLinearMap.comp
    (s3bDualColumnCoordinates R N F hN m q k hk)

theorem s3bDualColumnActual_laurent (m q : ℕ) (k : ℤ) (hk : k = m + q)
    (x : (s3bDualTotalCech R N F hN).X k) :
    s3bDualCechLaurentEquiv R N F m q
      (s3bDualColumnActual R N F hN m q k hk x) =
      s3bDualColumnCoordinates R N F hN m q k hk x :=
  LinearEquiv.apply_symm_apply _ _

open scoped Classical in
/-- Insert the actual cochains in their retained original column of G_F. -/
def s3bDualColumnInsert (m q : ℕ) (k : ℤ) (hk : k = m + q) :
    actualModuleCochains (s3bAffineDualTerm R N F m) q →ₗ[R]
      (s3bDualTotalCech R N F hN).X k where
  toFun c := ⟨fun j l => if hj : j = (m : ℤ) then
    if hl : l < (resolutionPresentation R N F m).rank then
      (s3bDualCechLaurentEquiv R N F m q c ⟨l, hl⟩).1 else 0 else 0, by
    intro j l
    dsimp only
    constructor
    · intro _
      split_ifs with hj hl
      · change _ ∈ laurentTerm R N ((s3bPolyData R N F hN).dual.deg j) (k - j)
        subst j
        rw [s3bAffineDualDegree_eq_poly R N F hN m,
          show k - (m : ℤ) = q by omega]
        exact (s3bDualCechLaurentEquiv R N F m q c ⟨l, hl⟩).2
      · exact zero_mem _
      · exact zero_mem _
    · intro hnot
      split_ifs with hj hl
      · exfalso
        apply hnot
        change l < s3bRank R N F (-j)
        subst j
        rwa [s3bRank_nat R N F m rfl]
      · rfl
      · rfl⟩
  map_add' c d := by
    classical
    apply Subtype.ext
    funext j l
    by_cases hj : j = (m : ℤ) <;>
      by_cases hl : l < (resolutionPresentation R N F m).rank <;> simp [hj, hl]
  map_smul' r c := by
    classical
    apply Subtype.ext
    funext j l
    by_cases hj : j = (m : ℤ) <;>
      by_cases hl : l < (resolutionPresentation R N F m).rank <;> simp [hj, hl]

theorem s3bDualColumnInsert_same (m q : ℕ) (k : ℤ) (hk : k = m + q)
    (c : actualModuleCochains (s3bAffineDualTerm R N F m) q)
    (b : Fin (resolutionPresentation R N F m).rank) :
    (s3bDualColumnInsert R N F hN m q k hk c).1 (m : ℤ) b =
      (s3bDualCechLaurentEquiv R N F m q c b).1 := by
  simp [s3bDualColumnInsert, b.isLt]

theorem s3bDualColumnInsert_other (m q : ℕ) (k : ℤ) (hk : k = m + q)
    (c : actualModuleCochains (s3bAffineDualTerm R N F m) q)
    (j : ℤ) (hj : j ≠ (m : ℤ)) (l : ℕ) :
    (s3bDualColumnInsert R N F hN m q k hk c).1 j l = 0 := by
  simp [s3bDualColumnInsert, hj]

theorem s3bDualColumnActual_insert (m q : ℕ) (k : ℤ) (hk : k = m + q)
    (c : actualModuleCochains (s3bAffineDualTerm R N F m) q) :
    s3bDualColumnActual R N F hN m q k hk
      (s3bDualColumnInsert R N F hN m q k hk c) = c := by
  apply (s3bDualCechLaurentEquiv R N F m q).injective
  rw [s3bDualColumnActual_laurent]
  funext b
  apply Subtype.ext
  exact s3bDualColumnInsert_same R N F hN m q k hk c b

/-- Negative dual columns vanish because the original primal rank there is zero. -/
theorem s3bDualTotal_column_neg (k j : ℤ) (hj : j < 0)
    (x : (s3bDualTotalCech R N F hN).X k) (l : ℕ) : x.1 j l = 0 := by
  apply (x.2 j l).2
  change ¬ l < s3bRank R N F (-j)
  simp only [s3bRank, if_neg (show ¬ -j ≤ 0 by omega), Nat.not_lt_zero, not_false_eq_true]

/-- The unchanged Laurent total has the original finite Cech support. -/
theorem s3bDualTotal_column_outside (k j : ℤ)
    (x : (s3bDualTotalCech R N F hN).X k) (l : ℕ)
    (hj : k - j < 0 ∨ (N : ℤ) < k - j) : x.1 j l = 0 := by
  apply totTerm_eq_zero_of_outside (s3bPolyData R N F hN).dual x.2 j l
  simp only [Finset.mem_Icc]
  omega

/-- Projection after insertion in a different positive column is zero. -/
theorem s3bDualColumnActual_insert_other (m q m' q' : ℕ) (k : ℤ)
    (hk : k = m + q) (hk' : k = m' + q') (hmm' : m ≠ m')
    (c : actualModuleCochains (s3bAffineDualTerm R N F m') q') :
    s3bDualColumnActual R N F hN m q k hk
      (s3bDualColumnInsert R N F hN m' q' k hk' c) = 0 := by
  apply (s3bDualCechLaurentEquiv R N F m q).injective
  rw [s3bDualColumnActual_laurent, map_zero]
  funext b
  apply Subtype.ext
  exact s3bDualColumnInsert_other R N F hN m' q' k hk' c
    (m : ℤ) (by exact_mod_cast hmm') b

/-- In every retained successor column, the literal dual total has its original
Cech differential and its original signed transpose matrix. -/
theorem s3bDualTotal_d_column_succ (m : ℕ) (k : ℤ)
    (x : (s3bDualTotalCech R N F hN).X k)
    (b : Fin (resolutionPresentation R N F (m + 1)).rank) :
    (((s3bDualTotalCech R N F hN).d k (k + 1)).hom x).1 ((m + 1 : ℕ) : ℤ) b =
      (constSys (Fin (N + 1)) R).d (x.1 ((m + 1 : ℕ) : ℤ) b) +
      (((N : ℤ) - k).negOnePow : ℤ) •
        ∑ b' : Fin (resolutionPresentation R N F m).rank,
          mulCochain ((s3bPolyData R N F hN).dual.mat ((m : ℤ) + 1) b b')
            (x.1 (m : ℤ) b') := by
  classical
  let P := s3bPolyData R N F hN
  change (if k + 1 = k + 1 then
      totD P.dual (fun j l => allSlots P (-j) l) (fun _ => 1)
        ((N : ℤ) - k).negOnePow x.1 else 0) ((m + 1 : ℕ) : ℤ) b = _
  rw [if_pos rfl, totD_apply, if_pos (show allSlots P (-((m + 1 : ℕ) : ℤ)) b from by
    change b.val < s3bRank R N F (-((m + 1 : ℕ) : ℤ))
    rw [s3bRank_nat R N F (m + 1) rfl]
    exact b.isLt)]
  simp only [Units.val_one, one_smul]
  congr 1
  rw [show ((m + 1 : ℕ) : ℤ) - 1 = m by omega]
  change _ • (∑ b' ∈ Finset.range ((s3bPolyData R N F hN).dual.rank (m : ℤ)),
    mulCochain ((s3bPolyData R N F hN).dual.mat ((m : ℤ) + 1) b b')
      (x.1 (m : ℤ) b')) = _
  rw [s3bAffineDualRank_eq_poly R N F hN m]
  rw [← Fin.sum_univ_eq_sum_range]

/-- The initial retained dual column has no incoming sheaf differential. -/
theorem s3bDualTotal_d_column_zero (k : ℤ)
    (x : (s3bDualTotalCech R N F hN).X k)
    (b : Fin (resolutionPresentation R N F 0).rank) :
    (((s3bDualTotalCech R N F hN).d k (k + 1)).hom x).1 0 b =
      (constSys (Fin (N + 1)) R).d (x.1 0 b) := by
  classical
  let P := s3bPolyData R N F hN
  change (if k + 1 = k + 1 then
      totD P.dual (fun j l => allSlots P (-j) l) (fun _ => 1)
        ((N : ℤ) - k).negOnePow x.1 else 0) 0 b = _
  rw [if_pos rfl, totD_apply, if_pos (show allSlots P (-0) b from by
    change b.val < s3bRank R N F (-((0 : ℕ) : ℤ))
    rw [s3bRank_nat R N F 0 rfl]
    exact b.isLt)]
  have hr : P.dual.rank (0 - 1) = 0 := by
    change s3bRank R N F (-(0 - 1)) = 0
    simp [s3bRank]
  simp only [Units.val_one, one_smul, hr, Finset.range_zero,
    Finset.sum_empty, smul_zero, add_zero]

end ArithCoh.PNSerre
