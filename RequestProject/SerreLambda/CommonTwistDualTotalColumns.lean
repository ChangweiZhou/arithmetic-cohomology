module

public import RequestProject.SerreLambda.CommonTwistDualSheafComplex
public import RequestProject.PNSerreDuality.TwistSumCechLaurentEquiv
public import RequestProject.PNSerreDuality.S3BDualColumnSign

/-! Actual common omega-dual sheaf columns in the unchanged Laurent total.
Every matrix is the original common differential transposed before signing. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Finset
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Curves ArithCoh.SheafCoh
  ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.Laurent ArithCoh.TwistGeneration ArithCoh.PNSerre

namespace ArithCoh.SerreLambda
variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F G : (space R N).Modules) [F.IsFinitePresentation] [G.IsFinitePresentation]
  (φ : F ⟶ G) (hN : 0 < N)

/-- The unsigned literal coefficient equivalence in the original dual column. -/
def commonTwistDualTotalCechLaurentEquiv (m q : ℕ) :
    actualModuleCochains (commonTwistDualSheafTerm R N F G φ m) q ≃ₗ[R]
      (∀ b : Fin (commonTwistPresentation R N F G φ m).rank,
        laurentTerm R N (commonTwistDualSheafDegree R N F G φ m) q) :=
  twistSumCechLaurentEquiv
    (fun _ : Fin (commonTwistPresentation R N F G φ m).rank =>
      commonTwistDualSheafDegree R N F G φ m) q

/-- On the original Cech cochains the actual global map is exactly the
transposed matrix used by the already constructed all-column G_F. -/
theorem commonTwistDualTotalCechLaurentEquiv_differential (m q : ℕ)
    (c : actualModuleCochains (commonTwistDualSheafTerm R N F G φ m) q)
    (b : Fin (commonTwistPresentation R N F G φ (m + 1)).rank) :
    (commonTwistDualTotalCechLaurentEquiv R N F G φ (m + 1) q
      (moduleCechLinearMap (commonTwistDualSheafDifferential R N F G φ m) q c) b).1 =
      ∑ b' : Fin (commonTwistPresentation R N F G φ m).rank,
        mulCochain ((commonTwistPolyData R N F G φ hN).dual.mat ((m : ℤ) + 1) b b')
          (commonTwistDualTotalCechLaurentEquiv R N F G φ m q c b').1 := by
  funext I
  change ΛC (commonTwistDualSheafDegree R N F G φ (m + 1))
      (fun J => (twistSumπ R N
        (fun _ : Fin (commonTwistPresentation R N F G φ (m + 1)).rank =>
          commonTwistDualSheafDegree R N F G φ (m + 1)) b).app (stdInter R N J)
        ((commonTwistDualSheafDifferential R N F G φ m).app (stdInter R N J) (c.1 J))) I =
    (∑ b' : Fin (commonTwistPresentation R N F G φ m).rank,
      mulCochain ((commonTwistPolyData R N F G φ hN).dual.mat ((m : ℤ) + 1) b b')
        (ΛC (commonTwistDualSheafDegree R N F G φ m) (fun J =>
          (twistSumπ R N (fun _ : Fin (commonTwistPresentation R N F G φ m).rank =>
            commonTwistDualSheafDegree R N F G φ m) b').app (stdInter R N J) (c.1 J)))) I
  rw [Finset.sum_apply]
  by_cases hI : I.Nonempty
  · let a := hI.choose
    have ha : a ∈ I := hI.choose_spec
    rw [ΛC_pos _ _ hI, commonTwistDualSheafDifferential_app R N F G φ _ a (Finset.inf_le ha)]
    simpa only [ΛC_pos _ _ hI, mulCochain] using
      commonTwistDualSheafSectionDifferential_laurent R N F G φ hN m hI ha (c.1 I) b
  · simp [ΛC, hI, mulCochain, toLaurentAlg_zero]

/-- Extract a retained positive dual column from the unchanged Laurent total. -/
def commonTwistDualTotalColumnCoordinates (m q : ℕ) (k : ℤ) (hk : k = m + q) :
    (commonTwistDualTotalCech R N F G φ hN).X k →ₗ[R]
      (∀ b : Fin (commonTwistPresentation R N F G φ m).rank,
        laurentTerm R N (commonTwistDualSheafDegree R N F G φ m) q) where
  toFun x b := ⟨x.1 (m : ℤ) b, by
    have hm := (x.2 (m : ℤ) b).1 (show
      b.val < (commonTwistPolyData R N F G φ hN).rank (-(m : ℤ)) from by
        change b.val < commonTwistRank R N F G φ (-(m : ℤ))
        rw [commonTwistRank_nat R N F G φ m rfl]
        exact b.isLt)
    change _ ∈ laurentTerm R N ((commonTwistPolyData R N F G φ hN).dual.deg (m : ℤ))
      (k - m) at hm
    rw [commonTwistDualSheafDegree_eq_poly R N F G φ hN m,
      show k - (m : ℤ) = q by omega] at hm
    exact hm⟩
  map_add' x y := by ext b; rfl
  map_smul' r x := by ext b; rfl

/-- Recover the actual complementary-twist cochain from that literal column. -/
def commonTwistDualTotalColumnActual (m q : ℕ) (k : ℤ) (hk : k = m + q) :
    (commonTwistDualTotalCech R N F G φ hN).X k →ₗ[R]
      actualModuleCochains (commonTwistDualSheafTerm R N F G φ m) q :=
  (commonTwistDualTotalCechLaurentEquiv R N F G φ m q).symm.toLinearMap.comp
    (commonTwistDualTotalColumnCoordinates R N F G φ hN m q k hk)

theorem commonTwistDualTotalColumnActual_laurent (m q : ℕ) (k : ℤ) (hk : k = m + q)
    (x : (commonTwistDualTotalCech R N F G φ hN).X k) :
    commonTwistDualTotalCechLaurentEquiv R N F G φ m q
      (commonTwistDualTotalColumnActual R N F G φ hN m q k hk x) =
      commonTwistDualTotalColumnCoordinates R N F G φ hN m q k hk x :=
  LinearEquiv.apply_symm_apply _ _

open scoped Classical in
/-- Insert the actual cochains in their retained original column of G_F. -/
def commonTwistDualTotalColumnInsert (m q : ℕ) (k : ℤ) (hk : k = m + q) :
    actualModuleCochains (commonTwistDualSheafTerm R N F G φ m) q →ₗ[R]
      (commonTwistDualTotalCech R N F G φ hN).X k where
  toFun c := ⟨fun j l => if hj : j = (m : ℤ) then
    if hl : l < (commonTwistPresentation R N F G φ m).rank then
      (commonTwistDualTotalCechLaurentEquiv R N F G φ m q c ⟨l, hl⟩).1 else 0 else 0, by
    intro j l
    dsimp only
    constructor
    · intro _
      split_ifs with hj hl
      · change _ ∈ laurentTerm R N ((commonTwistPolyData R N F G φ hN).dual.deg j) (k - j)
        subst j
        rw [commonTwistDualSheafDegree_eq_poly R N F G φ hN m,
          show k - (m : ℤ) = q by omega]
        exact (commonTwistDualTotalCechLaurentEquiv R N F G φ m q c ⟨l, hl⟩).2
      · exact zero_mem _
      · exact zero_mem _
    · intro hnot
      split_ifs with hj hl
      · exfalso
        apply hnot
        change l < commonTwistRank R N F G φ (-j)
        subst j
        rwa [commonTwistRank_nat R N F G φ m rfl]
      · rfl
      · rfl⟩
  map_add' c d := by
    classical
    apply Subtype.ext
    funext j l
    let e := commonTwistDualTotalCechLaurentEquiv R N F G φ m q
    change (if hj : j = (m : ℤ) then
        if hl : l < (commonTwistPresentation R N F G φ m).rank then
          (e (c + d) ⟨l, hl⟩).1 else 0 else 0) =
      (if hj : j = (m : ℤ) then
        if hl : l < (commonTwistPresentation R N F G φ m).rank then
          (e c ⟨l, hl⟩).1 else 0 else 0) +
      (if hj : j = (m : ℤ) then
        if hl : l < (commonTwistPresentation R N F G φ m).rank then
          (e d ⟨l, hl⟩).1 else 0 else 0)
    by_cases hj : j = (m : ℤ) <;>
      by_cases hl : l < (commonTwistPresentation R N F G φ m).rank <;> simp [hj, hl]
  map_smul' r c := by
    classical
    apply Subtype.ext
    funext j l
    let e := commonTwistDualTotalCechLaurentEquiv R N F G φ m q
    change (if hj : j = (m : ℤ) then
        if hl : l < (commonTwistPresentation R N F G φ m).rank then
          (e (r • c) ⟨l, hl⟩).1 else 0 else 0) =
      r • (if hj : j = (m : ℤ) then
        if hl : l < (commonTwistPresentation R N F G φ m).rank then
          (e c ⟨l, hl⟩).1 else 0 else 0)
    by_cases hj : j = (m : ℤ) <;>
      by_cases hl : l < (commonTwistPresentation R N F G φ m).rank <;> simp [hj, hl]

theorem commonTwistDualTotalColumnInsert_same (m q : ℕ) (k : ℤ) (hk : k = m + q)
    (c : actualModuleCochains (commonTwistDualSheafTerm R N F G φ m) q)
    (b : Fin (commonTwistPresentation R N F G φ m).rank) :
    (commonTwistDualTotalColumnInsert R N F G φ hN m q k hk c).1 (m : ℤ) b =
      (commonTwistDualTotalCechLaurentEquiv R N F G φ m q c b).1 := by
  simp [commonTwistDualTotalColumnInsert, b.isLt]

theorem commonTwistDualTotalColumnInsert_other (m q : ℕ) (k : ℤ) (hk : k = m + q)
    (c : actualModuleCochains (commonTwistDualSheafTerm R N F G φ m) q)
    (j : ℤ) (hj : j ≠ (m : ℤ)) (l : ℕ) :
    (commonTwistDualTotalColumnInsert R N F G φ hN m q k hk c).1 j l = 0 := by
  simp [commonTwistDualTotalColumnInsert, hj]

theorem commonTwistDualTotalColumnActual_insert (m q : ℕ) (k : ℤ) (hk : k = m + q)
    (c : actualModuleCochains (commonTwistDualSheafTerm R N F G φ m) q) :
    commonTwistDualTotalColumnActual R N F G φ hN m q k hk
      (commonTwistDualTotalColumnInsert R N F G φ hN m q k hk c) = c := by
  apply (commonTwistDualTotalCechLaurentEquiv R N F G φ m q).injective
  rw [commonTwistDualTotalColumnActual_laurent]
  funext b
  apply Subtype.ext
  exact commonTwistDualTotalColumnInsert_same R N F G φ hN m q k hk c b

/-- Negative dual columns vanish because the original primal rank there is zero. -/
theorem commonTwistDualTotal_column_neg (k j : ℤ) (hj : j < 0)
    (x : (commonTwistDualTotalCech R N F G φ hN).X k) (l : ℕ) : x.1 j l = 0 := by
  apply (x.2 j l).2
  change ¬ l < commonTwistRank R N F G φ (-j)
  simp only [commonTwistRank, if_neg (show ¬ -j ≤ 0 by omega), Nat.not_lt_zero, not_false_eq_true]

/-- The unchanged Laurent total has the original finite Cech support. -/
theorem commonTwistDualTotal_column_outside (k j : ℤ)
    (x : (commonTwistDualTotalCech R N F G φ hN).X k) (l : ℕ)
    (hj : k - j < 0 ∨ (N : ℤ) < k - j) : x.1 j l = 0 := by
  apply totTerm_eq_zero_of_outside (commonTwistPolyData R N F G φ hN).dual x.2 j l
  simp only [Finset.mem_Icc]
  omega

/-- Projection after insertion in a different positive column is zero. -/
theorem commonTwistDualTotalColumnActual_insert_other (m q m' q' : ℕ) (k : ℤ)
    (hk : k = m + q) (hk' : k = m' + q') (hmm' : m ≠ m')
    (c : actualModuleCochains (commonTwistDualSheafTerm R N F G φ m') q') :
    commonTwistDualTotalColumnActual R N F G φ hN m q k hk
      (commonTwistDualTotalColumnInsert R N F G φ hN m' q' k hk' c) = 0 := by
  apply (commonTwistDualTotalCechLaurentEquiv R N F G φ m q).injective
  rw [commonTwistDualTotalColumnActual_laurent, map_zero]
  funext b
  apply Subtype.ext
  exact commonTwistDualTotalColumnInsert_other R N F G φ hN m' q' k hk' c
    (m : ℤ) (by exact_mod_cast hmm') b

/-- In every retained successor column, the literal dual total has its original
Cech differential and its original signed transpose matrix. -/
theorem commonTwistDualTotal_d_column_succ (m : ℕ) (k : ℤ)
    (x : (commonTwistDualTotalCech R N F G φ hN).X k)
    (b : Fin (commonTwistPresentation R N F G φ (m + 1)).rank) :
    (((commonTwistDualTotalCech R N F G φ hN).d k (k + 1)).hom x).1 ((m + 1 : ℕ) : ℤ) b =
      (constSys (Fin (N + 1)) R).d (x.1 ((m + 1 : ℕ) : ℤ) b) +
      (((N : ℤ) - k).negOnePow : ℤ) •
        ∑ b' : Fin (commonTwistPresentation R N F G φ m).rank,
          mulCochain ((commonTwistPolyData R N F G φ hN).dual.mat ((m : ℤ) + 1) b b')
            (x.1 (m : ℤ) b') := by
  classical
  let P := commonTwistPolyData R N F G φ hN
  change (if k + 1 = k + 1 then
      totD P.dual (fun j l => allSlots P (-j) l) (fun _ => 1)
        ((N : ℤ) - k).negOnePow x.1 else 0) ((m + 1 : ℕ) : ℤ) b = _
  rw [if_pos rfl, totD_apply, if_pos (show allSlots P (-((m + 1 : ℕ) : ℤ)) b from by
    change b.val < commonTwistRank R N F G φ (-((m + 1 : ℕ) : ℤ))
    rw [commonTwistRank_nat R N F G φ (m + 1) rfl]
    exact b.isLt)]
  simp only [Units.val_one, one_smul]
  congr 1
  rw [show ((m + 1 : ℕ) : ℤ) - 1 = m by omega]
  change _ • (∑ b' ∈ Finset.range ((commonTwistPolyData R N F G φ hN).dual.rank (m : ℤ)),
    mulCochain ((commonTwistPolyData R N F G φ hN).dual.mat ((m : ℤ) + 1) b b')
      (x.1 (m : ℤ) b')) = _
  rw [commonTwistDualSheafRank_eq_poly R N F G φ hN m]
  rw [← Fin.sum_univ_eq_sum_range]

/-- The initial retained dual column has no incoming sheaf differential. -/
theorem commonTwistDualTotal_d_column_zero (k : ℤ)
    (x : (commonTwistDualTotalCech R N F G φ hN).X k)
    (b : Fin (commonTwistPresentation R N F G φ 0).rank) :
    (((commonTwistDualTotalCech R N F G φ hN).d k (k + 1)).hom x).1 0 b =
      (constSys (Fin (N + 1)) R).d (x.1 0 b) := by
  classical
  let P := commonTwistPolyData R N F G φ hN
  change (if k + 1 = k + 1 then
      totD P.dual (fun j l => allSlots P (-j) l) (fun _ => 1)
        ((N : ℤ) - k).negOnePow x.1 else 0) 0 b = _
  rw [if_pos rfl, totD_apply, if_pos (show allSlots P (-0) b from by
    change b.val < commonTwistRank R N F G φ (-((0 : ℕ) : ℤ))
    rw [commonTwistRank_nat R N F G φ 0 rfl]
    exact b.isLt)]
  have hr : P.dual.rank (0 - 1) = 0 := by
    change commonTwistRank R N F G φ (-(0 - 1)) = 0
    simp [commonTwistRank]
  simp only [Units.val_one, one_smul, hr, Finset.range_zero,
    Finset.sum_empty, smul_zero, add_zero]

end ArithCoh.SerreLambda
