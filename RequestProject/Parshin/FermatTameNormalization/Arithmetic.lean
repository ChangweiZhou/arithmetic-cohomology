module
public import Mathlib

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.FermatTameNormalization

/-- The normalization weight is computed from contact, not supplied as an index. -/
def floorWeight (n m i : ℕ) : ℕ := i * m / n

def normalizationIndex (n m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, floorWeight n m i

theorem floorWeight_periodic {n : ℕ} (hn : 0 < n) (m i : ℕ) :
    floorWeight n (m + n) i = floorWeight n m i + i := by
  unfold floorWeight
  rw [Nat.mul_add, Nat.add_div_of_dvd_left (Nat.dvd_mul_left n i)]
  simp [Nat.mul_div_cancel _ hn]

/-- The multiplication carry is zero or one at every contact multiplicity. -/
theorem floorWeight_carry {n : ℕ} (hn : 0 < n) (m i j : ℕ) :
    ∃ c : ℕ, c ≤ 1 ∧
      floorWeight n m (i + j) = floorWeight n m i + floorWeight n m j + c := by
  refine ⟨if n ≤ (i * m) % n + (j * m) % n then 1 else 0, ?_, ?_⟩
  · split_ifs <;> omega
  · unfold floorWeight
    rw [Nat.add_mul]
    exact Nat.add_div hn

theorem contact_divisibility {n : ℕ} (hn : 0 < n) (m i : ℕ) :
    n ∣ i * m ↔ n / Nat.gcd n m ∣ i := by
  rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left n m)
    (Nat.gcd_pos_of_pos_left m hn)]
  simpa [Nat.mul_comm] using (Nat.dvd_gcd_mul_iff_dvd_mul (k := n) (n := m) (m := i)).symm

theorem positive_contact_card {n : ℕ} (hn : 0 < n) (m : ℕ) :
    ((Finset.Icc 1 (n - 1)).filter (fun i => n ∣ i * m)).card = Nat.gcd n m - 1 := by
  have heq : (Finset.Ioc 0 n).filter (fun i => n ∣ i * m) =
      insert n ((Finset.Icc 1 (n - 1)).filter (fun i => n ∣ i * m)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hi, hin⟩, hd⟩
      by_cases he : i = n
      · exact Or.inl he
      · exact Or.inr ⟨⟨by omega, by omega⟩, hd⟩
    · rintro (he | ⟨⟨hi, hin⟩, hd⟩)
      · subst i
        exact ⟨⟨hn, le_rfl⟩, Nat.dvd_mul_right n m⟩
      · exact ⟨⟨by omega, by omega⟩, hd⟩
  have hcard : ((Finset.Ioc 0 n).filter (fun i => n ∣ i * m)).card = Nat.gcd n m := by
    simp_rw [contact_divisibility hn]
    rw [Nat.Ioc_filter_dvd_card_eq_div,
      Nat.div_div_self (Nat.gcd_dvd_left n m) hn.ne']
  rw [heq, Finset.card_insert_of_notMem] at hcard
  · omega
  · simp only [Finset.mem_filter, Finset.mem_Icc]
    omega

theorem floor_pair {n : ℕ} (hn : 0 < n) (m i : ℕ) (hi : i ≤ n) :
    floorWeight n m i + floorWeight n m (n - i) + 1 =
      m + if n ∣ i * m then 1 else 0 := by
  have hsum : i * m + (n - i) * m = n * m := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hi]
  have hdiv := Nat.add_div (a := i * m) (b := (n - i) * m) hn
  rw [hsum, Nat.mul_div_right m hn] at hdiv
  have hmod : ((i * m) % n + ((n - i) * m) % n) % n = 0 := by
    rw [← Nat.add_mod, hsum, Nat.mul_mod_right]
  have ha := Nat.mod_lt (i * m) hn
  have hb := Nat.mod_lt ((n - i) * m) hn
  unfold floorWeight
  by_cases hd : n ∣ i * m
  · have hz := Nat.mod_eq_zero_of_dvd hd
    have hz' : ((n - i) * m) % n = 0 := by simpa [hz, Nat.mod_eq_of_lt hb] using hmod
    simp only [hz, hz', zero_add, Nat.not_le.mpr hn, if_false] at hdiv
    simp only [hd, if_true]
    omega
  · have hz : (i * m) % n ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
    have hlarge : n ≤ (i * m) % n + ((n - i) * m) % n := by
      by_contra h
      have hsmall : (i * m) % n + ((n - i) * m) % n < n := by omega
      rw [Nat.mod_eq_of_lt hsmall] at hmod
      omega
    simp only [hlarge, if_true] at hdiv
    simp only [hd, if_false, add_zero]
    omega

/-- General floor-sum identity, including zero contact and contacts divisible by n.
The subtraction-free form prevents natural-number underflow at m=0. -/
theorem twice_normalizationIndex {n : ℕ} (hn : 0 < n) (m : ℕ) :
    2 * normalizationIndex n m + n = (n - 1) * m + Nat.gcd n m := by
  let S := Finset.Icc 1 (n - 1)
  have hperm : (∑ i ∈ S, floorWeight n m (n - i)) = ∑ i ∈ S, floorWeight n m i := by
    apply Finset.sum_bij (fun i _ => n - i)
    · intro i hi
      simp only [S, Finset.mem_Icc] at hi ⊢
      omega
    · intro i hi j hj h
      simp only [S, Finset.mem_Icc] at hi hj
      omega
    · intro j hj
      refine ⟨n - j, ?_, ?_⟩
      · simp only [S, Finset.mem_Icc] at hj ⊢
        omega
      · simp only [S, Finset.mem_Icc] at hj
        omega
    · intro i _
      rfl
  have hpair := Finset.sum_congr (s₁ := S) (s₂ := S) rfl
    (fun i hi => floor_pair hn m i (by
      simp only [S, Finset.mem_Icc] at hi
      omega))
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    Finset.sum_ite,
    mul_one] at hpair
  rw [hperm] at hpair
  have hS : S.card = n - 1 := by simp [S, Nat.card_Icc]
  have hzeros := positive_contact_card hn m
  have hrange : Finset.range n = insert 0 S := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, S, Finset.mem_Icc]
    omega
  have hindex : normalizationIndex n m = ∑ i ∈ S, floorWeight n m i := by
    unfold normalizationIndex
    rw [hrange, Finset.sum_insert]
    · simp [floorWeight]
    · simp [S]
  change _ = _ at hpair
  simp only [hS] at hpair
  have hg := Nat.gcd_pos_of_pos_left m hn
  have hz : (S.filter fun i => n ∣ i * m).card = Nat.gcd n m - 1 := hzeros
  rw [hz] at hpair
  rw [hindex]
  omega

theorem floorWeight_complement {n : ℕ} (hn : 0 < n) (m i : ℕ) (hi : i ≤ n) :
    m - floorWeight n m i - floorWeight n m (n - i) =
      if n ∣ i * m then 0 else 1 := by
  have h := floor_pair hn m i hi
  split_ifs with hd
  · simp only [hd, if_true] at h
    omega
  · simp only [hd, if_false] at h
    omega

theorem zero_contact_card {n : ℕ} (hn : 0 < n) (m : ℕ) :
    ((Finset.range n).filter (fun i => n ∣ i * m)).card = Nat.gcd n m := by
  have heq : (Finset.range n).filter (fun i => n ∣ i * m) =
      insert 0 ((Finset.Icc 1 (n - 1)).filter (fun i => n ∣ i * m)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    constructor
    · rintro ⟨hi, hd⟩
      by_cases hz : i = 0
      · exact Or.inl hz
      · exact Or.inr ⟨⟨by omega, by omega⟩, hd⟩
    · rintro (hz | ⟨⟨hi, hil⟩, hd⟩)
      · subst i
        exact ⟨hn, by simp⟩
      · exact ⟨by omega, hd⟩
  rw [heq, Finset.card_insert_of_notMem]
  · rw [positive_contact_card hn]
    have hg := Nat.gcd_pos_of_pos_left m hn
    omega
  · simp

theorem bad_contact_card {n : ℕ} (hn : 0 < n) (m : ℕ) :
    ((Finset.range n).filter (fun i => ¬ n ∣ i * m)).card = n - Nat.gcd n m := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range n)
    (fun i => n ∣ i * m)
  rw [zero_contact_card hn, Finset.card_range] at h
  omega

theorem normalizationIndex_formula {n : ℕ} (hn : 0 < n) (m : ℕ) :
    normalizationIndex n m = ((n - 1) * m + Nat.gcd n m - n) / 2 := by
  have h := twice_normalizationIndex hn m
  have heq : (n - 1) * m + Nat.gcd n m - n = 2 * normalizationIndex n m := by omega
  rw [heq, Nat.mul_div_right _ (by decide : 0 < 2)]

theorem normalizationIndex_periodic {n : ℕ} (hn : 0 < n) (m : ℕ) :
    normalizationIndex n (m + n) = normalizationIndex n m + n * (n - 1) / 2 := by
  unfold normalizationIndex
  simp_rw [floorWeight_periodic hn]
  rw [Finset.sum_add_distrib, Finset.sum_range_id]

theorem normalizationIndex_translate {n : ℕ} (hn : 0 < n) (N r : ℕ) :
    normalizationIndex n (n * N + r) = N * (n * (n - 1) / 2) + normalizationIndex n r := by
  induction N with
  | zero => simp
  | succ N ih =>
    have heq : n * (N + 1) + r = (n * N + r) + n := by ring
    rw [heq, normalizationIndex_periodic hn, ih]
    ring

theorem quartic_index_table (N : ℕ) :
    normalizationIndex 4 (4 * N) = 6 * N ∧
    normalizationIndex 4 (4 * N + 1) = 6 * N ∧
    normalizationIndex 4 (4 * N + 2) = 6 * N + 2 ∧
    normalizationIndex 4 (4 * N + 3) = 6 * N + 3 := by
  have h0 := normalizationIndex_translate (n := 4) (by decide) N 0
  have h1 := normalizationIndex_translate (n := 4) (by decide) N 1
  have h2 := normalizationIndex_translate (n := 4) (by decide) N 2
  have h3 := normalizationIndex_translate (n := 4) (by decide) N 3
  have hc0 : normalizationIndex 4 0 = 0 := by
    norm_num [normalizationIndex, floorWeight, Finset.sum_range_succ]
  have hc1 : normalizationIndex 4 1 = 0 := by
    norm_num [normalizationIndex, floorWeight, Finset.sum_range_succ]
  have hc2 : normalizationIndex 4 2 = 2 := by
    norm_num [normalizationIndex, floorWeight, Finset.sum_range_succ]
  have hc3 : normalizationIndex 4 3 = 3 := by
    norm_num [normalizationIndex, floorWeight, Finset.sum_range_succ]
  norm_num only [hc0, hc1, hc2, hc3, Nat.add_zero] at h0 h1 h2 h3
  omega

theorem normalized_finite_identity {n : ℕ} (hn : 0 < n) (m : ℕ) :
    ((n : ℚ) - 1) / n * m =
      (1 - (Nat.gcd n m : ℚ) / n) + 2 / n * normalizationIndex n m := by
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hN : (2 : ℚ) * normalizationIndex n m + n =
      ((n : ℚ) - 1) * m + Nat.gcd n m := by
    have h := twice_normalizationIndex hn m
    have hsub : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    have hcast : (2 : ℚ) * normalizationIndex n m + n =
        ((n - 1 : ℕ) : ℚ) * m + Nat.gcd n m := by exact_mod_cast h
    simpa only [hsub] using hcast
  field_simp
  nlinarith

end ArithCoh.Parshin.FermatTameNormalization
