import RequestProject.Mumford.UniversalWeierstrass.TwistN
import RequestProject.Mumford.UniversalWeierstrass.Omega

/-!
# The affine chart modulo `H = x·F_x − y·F_y`: a weight decomposition

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §16 and the committed receipt.

On `O(D₊Z) = k[x, y]/(F)`, the element `H = x³ − a₄x + a₃y − 2a₆` has pole order `6` at `O`, with
leading coefficient one. Here `H = x·F_x − y·F_y` modulo `F`. Hence

  `O(D₊Z) = ⊕_{j<6} k·m_j ⊕ H·O(D₊Z)`,  `m = (1, x, x², y, xy, x²y)`,

with `decompZ` (existence) and `indepZ` (uniqueness). This is the input for computing the
Fitting ideal of the singular locus (`C2.lean`).
-/

open Polynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace ArithCoh.UniversalWeierstrass

variable {k : Type*} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)

/-! ### Leading terms -/

variable {W} in
lemma shifts_of_lc {h : OvRing W} {w : ℤ} (hh : h ∈ Fil W w) (hl : lc W w h = 1) :
    Shifts W (LinearMap.mulLeft k h) w where
  mem q := by
    rw [LinearMap.mulLeft_apply, add_comm]
    exact mul_mem_Fil hh (basis_mem_Fil q le_rfl)
  lead q := by
    rw [LinearMap.mulLeft_apply, add_comm, lc_mul hh (basis_mem_Fil q le_rfl), hl, lc_basis,
      one_mul]

variable {W} in
/-- A nonzero element has a top weight. -/
lemma exists_top {v : OvRing W} (hv : v ≠ 0) : ∃ t, v ∈ Fil W t ∧ lc W t v ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  apply hv
  obtain ⟨w₀, hw₀⟩ := exists_mem_Fil W v
  have hd : ∀ d : ℕ, v ∈ Fil W (w₀ - d) := by
    intro d
    induction d with
    | zero => simpa using hw₀
    | succ d ih =>
      have := mem_Fil_pred ih (hcon _ ih)
      rwa [show w₀ - (d : ℤ) - 1 = w₀ - ((d + 1 : ℕ) : ℤ) by push_cast; ring] at this
  refine (ovBasis W).repr.injective (Finsupp.ext fun q => ?_)
  rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
  exact mem_Fil.mp (hd (w₀ - wt q + 1).toNat) q (by omega)

lemma zSupport {g : ZRing W} {q : ℤ × Fin 3} (hq : (ovBasis W).repr (resZ W g) q ≠ 0) :
    0 ≤ q.1 := by
  by_contra h
  exact hq (repr_resZ_eq_zero W g q (by omega))

lemma wt_ne_one_of_nonneg {q : ℤ × Fin 3} (hq : 0 ≤ q.1) : wt q ≠ 1 := by
  obtain ⟨m, i⟩ := q
  have := i.isLt
  simp only [wt] at hq ⊢
  omega

lemma wtIdx_fst_nonneg {w : ℤ} (h0 : 0 ≤ w) (h1 : w ≠ 1) : 0 ≤ (wtIdx w).1 := by
  have h := wt_wtIdx w
  have hi := (wtIdx w).2.isLt
  simp only [wt] at h
  omega

/-! ### The chart elements -/

/-- `x` on `D₊(Z)`. -/
abbrev xZ : ZRing W := AdjoinRoot.root (zPoly W)

/-- Constants on `D₊(Z)`. -/
abbrev cZ (a : k) : ZRing W := algebraMap k (ZRing W) a

lemma resZ_xZ : resZ W (xZ W) = AdjoinRoot.root (ovPoly W) := resZ_root W

lemma resZ_yZ : resZ W (yZ W) = ovY W 1 := algebraMap_yZ W

lemma resZ_cZ (a : k) : resZ W (cZ W a) = algebraMap k (OvRing W) a := AlgHom.commutes _ _

/-- The monomials `1, x, x², y, xy, x²y`. -/
def monZ : Fin 6 → ZRing W := ![1, xZ W, xZ W ^ 2, yZ W, xZ W * yZ W, xZ W ^ 2 * yZ W]

/-- Their `D₊(Z)`-indices. -/
def monIdx : Fin 6 → ℕ × Fin 3 := ![(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)]

/-- Their weights `0, 2, 4, 3, 5, 7`. -/
def monWt : Fin 6 → ℤ := ![0, 2, 4, 3, 5, 7]

lemma monZ_eq (j : Fin 6) : monZ W j = zBasis W (monIdx j) := by
  fin_cases j <;> simp [monZ, monIdx, zBasis_apply, mul_comm]

lemma monIdx_injective : Function.Injective monIdx := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [monIdx]

lemma resZ_monZ (j : Fin 6) : resZ W (monZ W j) = ovBasis W (jZ (monIdx j)) := by
  rw [monZ_eq, resZ_basis]; rfl

lemma wt_monIdx (j : Fin 6) : wt (jZ (monIdx j)) = monWt j := by
  fin_cases j <;> simp [wt, jZ, monIdx, monWt]

/-- `H = x³ − a₄x + a₃y − 2a₆ = x·F_x − y·F_y` (mod `F`). -/
def HZ : ZRing W := xZ W ^ 3 - cZ W W.a₄ * xZ W + cZ W W.a₃ * yZ W - 2 * cZ W W.a₆

lemma resZ_HZ : resZ W (HZ W) = ovBasis W (2, 0) + W.a₁ • ovBasis W (1, 1) +
    (2 * W.a₃) • ovBasis W (1, 0) - W.a₂ • ovBasis W (0, 2) - (2 * W.a₄) • ovBasis W (0, 1) -
    (3 * W.a₆) • ovBasis W (0, 0) := by
  have hr := ov_relation W
  simp only [HZ, map_sub, map_add, map_mul, map_pow, map_ofNat, resZ_xZ, resZ_yZ, resZ_cZ,
    ovBasis_apply, Algebra.smul_def, map_mul, map_ofNat]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one, ovY_zero]
  rw [show ovY W 2 = ovY W 1 ^ 2 by rw [ovY_pow]; norm_num]
  linear_combination hr

lemma HZ_Fil : resZ W (HZ W) ∈ Fil W 6 ∧ lc W 6 (resZ W (HZ W)) = 1 := by
  rw [resZ_HZ]
  constructor
  · refine sub_mem (sub_mem (sub_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_) ?_
    · exact basis_mem_Fil _ (by simp [wt])
    all_goals exact Submodule.smul_mem _ _ (basis_mem_Fil _ (by simp [wt]))
  · rw [lc_apply, show wtIdx 6 = ((2 : ℤ), (0 : Fin 3)) by
      have h := wtIdx_wt ((2 : ℤ), (0 : Fin 3)); simpa [wt] using h]
    simp [Finsupp.single_apply]

lemma shifts_HZ : Shifts W (LinearMap.mulLeft k (resZ W (HZ W))) 6 :=
  shifts_of_lc (HZ_Fil W).1 (HZ_Fil W).2

/-! ### The decomposition `O(D₊Z) = ⊕ k·m_j ⊕ H·O(D₊Z)` -/

/-- `c ↦ ∑ c_j m_j`. -/
def linMon : (Fin 6 → k) →ₗ[k] ZRing W := Fintype.linearCombination k (monZ W)

lemma linMon_apply (c : Fin 6 → k) : linMon W c = ∑ i, c i • monZ W i := by
  simp [linMon, Fintype.linearCombination_apply]

lemma monWt_of (n : ℕ) (hn : n ∈ ({0, 2, 3, 4, 5, 7} : Finset ℕ)) :
    ∃ j, jZ (monIdx j) = wtIdx n := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by rw [show ((0 : ℕ) : ℤ) = monWt 0 from rfl, ← wt_monIdx, wtIdx_wt]⟩
  · exact ⟨1, by rw [show ((2 : ℕ) : ℤ) = monWt 1 from rfl, ← wt_monIdx, wtIdx_wt]⟩
  · exact ⟨3, by rw [show ((3 : ℕ) : ℤ) = monWt 3 from rfl, ← wt_monIdx, wtIdx_wt]⟩
  · exact ⟨2, by rw [show ((4 : ℕ) : ℤ) = monWt 2 from rfl, ← wt_monIdx, wtIdx_wt]⟩
  · exact ⟨4, by rw [show ((5 : ℕ) : ℤ) = monWt 4 from rfl, ← wt_monIdx, wtIdx_wt]⟩
  · exact ⟨5, by rw [show ((7 : ℕ) : ℤ) = monWt 5 from rfl, ← wt_monIdx, wtIdx_wt]⟩

/-- **Existence**: every function on `D₊(Z)` is `∑ c_j m_j + H·u`. -/
theorem decompZ (g : ZRing W) : ∃ (c : Fin 6 → k) (u : ZRing W), g = linMon W c + HZ W * u := by
  suffices key : ∀ n : ℕ, ∀ g : ZRing W, resZ W g ∈ Fil W ((n : ℤ) - 1) →
      ∃ (c : Fin 6 → k) (u : ZRing W), g = linMon W c + HZ W * u by
    obtain ⟨w, hw⟩ := exists_mem_Fil W (resZ W g)
    exact key (w + 1).toNat g (Fil_mono W (by omega) hw)
  intro n
  induction n with
  | zero =>
    intro g hg
    have : g = 0 := by
      apply resZ_injective W
      rw [map_zero]
      refine (ovBasis W).repr.injective (Finsupp.ext fun q => ?_)
      rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
      by_contra hne
      have h1 := zSupport W hne
      have h2 := mem_Fil.mp hg q (by obtain ⟨m, i⟩ := q; have := i.isLt; simp [wt] at h1 ⊢; omega)
      exact hne h2
    exact ⟨0, 0, by simp [this]⟩
  | succ n ih =>
    intro g hg
    rw [show ((n + 1 : ℕ) : ℤ) - 1 = n by push_cast; ring] at hg
    set c₀ := lc W n (resZ W g)
    by_cases hq : (wtIdx (n : ℤ)).1 < 0
    · have h0 : c₀ = 0 := by
        by_contra hne
        exact absurd (zSupport W hne) (by omega)
      exact ih g (mem_Fil_pred hg h0)
    push_neg at hq
    by_cases hS : n ∈ ({0, 2, 3, 4, 5, 7} : Finset ℕ)
    · obtain ⟨j, hj⟩ := monWt_of n hS
      obtain ⟨c, u, hcu⟩ := ih (g - c₀ • monZ W j) (by
        refine mem_Fil_pred ?_ ?_
        · rw [map_sub, map_smul, resZ_monZ, hj]
          exact sub_mem hg (Submodule.smul_mem _ _ (basis_mem_Fil _ (by rw [wt_wtIdx])))
        · rw [map_sub, map_smul, resZ_monZ, hj, map_sub, map_smul, show
            lc W n (ovBasis W (wtIdx n)) = 1 by have := lc_basis (W := W) (wtIdx n); rwa [wt_wtIdx] at this,
            smul_eq_mul, mul_one, sub_self])
      refine ⟨c + Pi.single j c₀, u, ?_⟩
      have hs : linMon W (Pi.single j c₀) = c₀ • monZ W j := by
        rw [linMon_apply]; simp [Pi.single_apply]
      rw [map_add, hs]
      rw [sub_eq_iff_eq_add] at hcu
      rw [hcu]; abel
    · have hn1 : (n : ℤ) ≠ 1 := by
        have := wt_ne_one_of_nonneg hq; rwa [wt_wtIdx] at this
      have h6 : 6 ≤ n ∧ n ≠ 7 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hS
        omega
      have hq' : 0 ≤ (wtIdx ((n : ℤ) - 6)).1 := wtIdx_fst_nonneg (by omega) (by omega)
      set z := zBasis W (zIdx (wtIdx ((n : ℤ) - 6)))
      have hz : resZ W z = ovBasis W (wtIdx ((n : ℤ) - 6)) := resZ_zIdx W _ hq'
      have hHz : resZ W (HZ W * z) ∈ Fil W n ∧ lc W n (resZ W (HZ W * z)) = 1 := by
        rw [map_mul, hz]
        have hb := basis_mem_Fil (W := W) (wtIdx ((n : ℤ) - 6)) le_rfl
        rw [wt_wtIdx] at hb
        have hm := mul_mem_Fil (HZ_Fil W).1 hb
        have hl := lc_mul (HZ_Fil W).1 hb
        rw [show (6 : ℤ) + ((n : ℤ) - 6) = n by ring] at hm hl
        refine ⟨hm, ?_⟩
        rw [hl, (HZ_Fil W).2, one_mul]
        have := lc_basis (W := W) (wtIdx ((n : ℤ) - 6)); rwa [wt_wtIdx] at this
      obtain ⟨c, u, hcu⟩ := ih (g - c₀ • (HZ W * z)) (by
        refine mem_Fil_pred ?_ ?_
        · rw [map_sub, map_smul]; exact sub_mem hg (Submodule.smul_mem _ _ hHz.1)
        · rw [map_sub, map_smul, map_sub, map_smul, hHz.2, smul_eq_mul, mul_one, sub_self])
      refine ⟨c, u + c₀ • z, ?_⟩
      rw [mul_add, ← add_assoc, ← hcu, mul_smul_comm]
      abel

/-- **Uniqueness**: `∑ c_j m_j = H·u` forces `u = 0` and `c = 0`. -/
theorem indepZ (c : Fin 6 → k) (u : ZRing W) (h : linMon W c = HZ W * u) : u = 0 ∧ c = 0 := by
  have hu : u = 0 := by
    by_contra hne
    have hne' : resZ W u ≠ 0 := fun h0 => hne (resZ_injective W (by rw [h0, map_zero]))
    obtain ⟨t, ht, hlc⟩ := exists_top hne'
    have hq := zSupport W hlc
    have ht1 : t ≠ 1 := by have := wt_ne_one_of_nonneg hq; rwa [wt_wtIdx] at this
    have ht0 : 0 ≤ t := by
      have h := wt_wtIdx t; have hi := (wtIdx t).2.isLt; simp only [wt] at h; omega
    have h1 : lc W (t + 6) (resZ W (HZ W * u)) = lc W t (resZ W u) := by
      rw [map_mul]; exact (shifts_HZ W).lc_eq ht
    have h2 : lc W (t + 6) (resZ W (linMon W c)) = 0 := by
      rw [linMon_apply, map_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, map_smul, resZ_monZ, lc_apply, Module.Basis.repr_self, Finsupp.single_apply,
        if_neg, smul_zero]
      intro e
      have := congrArg wt e
      rw [wt_wtIdx, wt_monIdx] at this
      fin_cases i <;> simp [monWt] at this <;> omega
    rw [h, h1] at h2
    exact hlc h2
  refine ⟨hu, ?_⟩
  rw [hu, mul_zero, linMon_apply] at h
  have hli := ((zBasis W).linearIndependent.comp _ monIdx_injective)
  rw [Fintype.linearIndependent_iff] at hli
  funext i
  exact hli c (by simpa [monZ_eq] using h) i

end ArithCoh.UniversalWeierstrass
