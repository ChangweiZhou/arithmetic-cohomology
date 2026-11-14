module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Index bookkeeping for subdividing a closed chain

A closed chain with `len + 1` segments, each cut into `n + 1` pieces, has
`subLen len n + 1 = (len + 1) (n + 1)` pieces; piece `j` is piece `mOf j` of segment `kOf j`
(`j = (n + 1) · kOf j + mOf j`). `step`: consecutive pieces are either consecutive pieces of the
same segment, or the last piece of segment `k` and the first of segment `k + 1`. `pairEquiv`
reindexes sums. `aff m t = (m + t)/(n + 1)` is the affine parameter of piece `m`.
-/

@[expose] public section

namespace ArithCoh.Theta.SpinRefine.Subdivide

variable (len n : ℕ)

/-- The number of pieces, minus one. -/
def subLen : ℕ := len * (n + 1) + n

theorem subLen_succ : subLen len n + 1 = (len + 1) * (n + 1) := by unfold subLen; ring

variable {len n}

theorem div_lt (j : Fin (subLen len n + 1)) : (j : ℕ) / (n + 1) < len + 1 :=
  (Nat.div_lt_iff_lt_mul (by omega : 0 < n + 1)).mpr (lt_of_lt_of_eq j.2 (subLen_succ len n))

/-- The segment of piece `j`. -/
def kOf (j : Fin (subLen len n + 1)) : Fin (len + 1) := ⟨(j : ℕ) / (n + 1), div_lt j⟩

/-- The position of piece `j` in its segment. -/
def mOf (j : Fin (subLen len n + 1)) : Fin (n + 1) := ⟨(j : ℕ) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

theorem pair_lt (k : Fin (len + 1)) (m : Fin (n + 1)) : (n + 1) * k + m < subLen len n + 1 := by
  rw [subLen_succ]
  have hk : (k : ℕ) + 1 ≤ len + 1 := k.2
  have := Nat.mul_le_mul_left (n + 1) hk
  have hm := m.2
  nlinarith

/-- Piece `m` of segment `k`. -/
def pair (k : Fin (len + 1)) (m : Fin (n + 1)) : Fin (subLen len n + 1) :=
  ⟨(n + 1) * k + m, pair_lt k m⟩

theorem div_mod_pair (k : Fin (len + 1)) (m : Fin (n + 1)) :
    ((n + 1) * k + m) / (n + 1) = k ∧ ((n + 1) * k + m) % (n + 1) = m :=
  (Nat.div_mod_unique (by omega : 0 < n + 1)).mpr ⟨by ring, m.2⟩

@[simp] theorem kOf_pair (k : Fin (len + 1)) (m : Fin (n + 1)) : kOf (pair k m) = k :=
  Fin.ext (div_mod_pair k m).1

@[simp] theorem mOf_pair (k : Fin (len + 1)) (m : Fin (n + 1)) : mOf (pair k m) = m :=
  Fin.ext (div_mod_pair k m).2

@[simp] theorem pair_kOf_mOf (j : Fin (subLen len n + 1)) : pair (kOf j) (mOf j) = j :=
  Fin.ext (by simp only [pair, kOf, mOf]; exact Nat.div_add_mod _ _)

/-- Pieces are pairs (segment, position). -/
def pairEquiv : Fin (len + 1) × Fin (n + 1) ≃ Fin (subLen len n + 1) where
  toFun x := pair x.1 x.2
  invFun j := (kOf j, mOf j)
  left_inv x := by simp
  right_inv j := by simp

theorem sum_pieces {β : Type*} [AddCommMonoid β] (F : Fin (len + 1) → ℕ → β) :
    ∑ j : Fin (subLen len n + 1), F (kOf j) (mOf j) =
      ∑ k : Fin (len + 1), ∑ m ∈ Finset.range (n + 1), F k m := by
  rw [← Fintype.sum_equiv pairEquiv (fun x => F x.1 x.2) _ (fun x => by simp [pairEquiv]),
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun k _ => Fin.sum_univ_eq_sum_range (F k) (n + 1)

/-- **Consecutive pieces.** -/
theorem step (j : Fin (subLen len n)) :
    (kOf j.succ = kOf j.castSucc ∧ (mOf j.succ : ℕ) = mOf j.castSucc + 1) ∨
      ∃ k : Fin len, kOf j.castSucc = k.castSucc ∧ kOf j.succ = k.succ ∧
        (mOf j.castSucc : ℕ) = n ∧ (mOf j.succ : ℕ) = 0 := by
  have hj : (j : ℕ) + 1 < subLen len n + 1 := by omega
  set q := (j : ℕ) / (n + 1)
  set r := (j : ℕ) % (n + 1)
  have hqr : r + (n + 1) * q = j := by rw [add_comm]; exact Nat.div_add_mod _ _
  have hr : r < n + 1 := Nat.mod_lt _ (Nat.succ_pos n)
  rcases Nat.lt_or_ge r n with h | h
  · have hu := (Nat.div_mod_unique (b := n + 1) (a := (j : ℕ) + 1) (d := q) (c := r + 1)
      (by omega : 0 < n + 1)).mpr ⟨by omega, by omega⟩
    left
    exact ⟨Fin.ext hu.1, hu.2⟩
  · have hrn : r = n := by omega
    have e : 0 + (n + 1) * (q + 1) = (j : ℕ) + 1 := by rw [← hqr, hrn]; ring
    have hu := (Nat.div_mod_unique (b := n + 1) (a := (j : ℕ) + 1) (d := q + 1) (c := 0)
      (by omega : 0 < n + 1)).mpr ⟨e, Nat.succ_pos n⟩
    have hq : q < len := by
      have h1 : (j : ℕ) + 1 ≤ subLen len n := j.2
      unfold subLen at h1
      by_contra hc
      push_neg at hc
      have := Nat.mul_le_mul_left (n + 1) (Nat.succ_le_succ hc)
      nlinarith
    right
    exact ⟨⟨q, hq⟩, rfl, Fin.ext hu.1, hrn, hu.2⟩

theorem last_div_mod : subLen len n / (n + 1) = len ∧ subLen len n % (n + 1) = n :=
  (Nat.div_mod_unique (by omega : 0 < n + 1)).mpr ⟨by unfold subLen; ring, by omega⟩

theorem kOf_last : kOf (Fin.last (subLen len n)) = Fin.last len := Fin.ext last_div_mod.1

theorem mOf_last : (mOf (Fin.last (subLen len n)) : ℕ) = n := last_div_mod.2

theorem kOf_zero : kOf (0 : Fin (subLen len n + 1)) = 0 := Fin.ext (Nat.zero_div _)

theorem mOf_zero : (mOf (0 : Fin (subLen len n + 1)) : ℕ) = 0 := Nat.zero_mod _

/-! ### The affine parameter of a piece -/

variable (n) in
/-- The affine parameter `(m + t)/(n + 1)` of piece `m`. -/
noncomputable def aff (m : ℕ) (t : ℝ) : ℝ := ((m : ℝ) + t) / ((n + 1 : ℕ) : ℝ)

theorem N_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity

theorem aff_one (m : ℕ) : aff n m 1 = aff n (m + 1) 0 := by simp [aff]

theorem aff_last : aff n n 1 = 1 := by
  unfold aff; rw [div_eq_one_iff_eq N_pos.ne']; push_cast; ring

theorem aff_zero_zero : aff n 0 0 = 0 := by simp [aff]

theorem aff_mem_Icc {m : ℕ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    aff n m t ∈ Set.Icc ((m : ℝ) / ((n + 1 : ℕ) : ℝ)) (((m : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)) :=
  ⟨div_le_div_of_nonneg_right (by linarith [ht.1]) N_pos.le,
    div_le_div_of_nonneg_right (by linarith [ht.2]) N_pos.le⟩

theorem aff_mem_unit {m : ℕ} (hm : m ≤ n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    aff n m t ∈ Set.Icc (0 : ℝ) 1 := by
  have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm
  refine ⟨div_nonneg (by linarith [ht.1, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) N_pos.le, ?_⟩
  unfold aff; rw [div_le_one N_pos]; push_cast; linarith [ht.2]

theorem aff_mem_Ico {m : ℕ} (hm : m < n + 1) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    aff n m t ∈ Set.Ico (0 : ℝ) 1 := by
  have hm' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast hm
  refine ⟨div_nonneg (by linarith [ht.1, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) N_pos.le, ?_⟩
  unfold aff; rw [div_lt_one N_pos]; push_cast; linarith [ht.2]

theorem aff_inj {m m' : ℕ} {s t : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (h : aff n m s = aff n m' t) : m = m' ∧ s = t := by
  have e : (m : ℝ) + s = m' + t := (div_left_inj' N_pos.ne').mp h
  rcases lt_trichotomy m m' with hlt | heq | hgt
  · have : (m : ℝ) + 1 ≤ m' := by exact_mod_cast hlt
    linarith [hs.2, ht.1]
  · subst heq; exact ⟨rfl, by linarith⟩
  · have : (m' : ℝ) + 1 ≤ m := by exact_mod_cast hgt
    linarith [hs.1, ht.2]

end ArithCoh.Theta.SpinRefine.Subdivide
