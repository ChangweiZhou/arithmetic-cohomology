module

public import RequestProject.Lattice.NoGo

/-!
# Minima filtrations and quantitative strictness (D.16, D.17)

For a lattice `Λ ⊂ ℝᵐ`, `F_t Λ_ℚ = span_ℚ {v ∈ Λ : ‖v‖ ≤ e^t}`.  For a coisometry `q : ℝᵐ → ℝᵏ`
(so that `ℝᵏ` carries the quotient norm) and a lattice `E`, with image `W = q(E)`:
`F_t^lift W_ℚ = q(F_t E_ℚ)` and `F_t^intr W_ℚ = span_ℚ {w ∈ W : ‖w‖ ≤ e^t}`.
-/

@[expose] public section

noncomputable section

open Module Submodule Real

namespace ArithCoh

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The minima filtration `F_t Λ_ℚ = span_ℚ {v ∈ Λ : ‖v‖ ≤ e^t}`. -/
def minFilt {m : ℕ} (Λ : Submodule ℤ (𝔼 m)) (t : ℝ) : Submodule ℚ (𝔼 m) :=
  span ℚ {v | v ∈ Λ ∧ ‖v‖ ≤ Real.exp t}

/-- The lifted filtration `F_t^lift W_ℚ = q(F_t E_ℚ)`. -/
def liftFilt {m k : ℕ} (E : Submodule ℤ (𝔼 m)) (q : (𝔼 m) →L[ℝ] (𝔼 k)) (t : ℝ) :
    Submodule ℚ (𝔼 k) :=
  (minFilt E t).map (q.toLinearMap.restrictScalars ℚ)

/-- The intrinsic filtration `F_t^intr W_ℚ` of the image lattice `W = q(E)`. -/
def intrFilt {m k : ℕ} (E : Submodule ℤ (𝔼 m)) (q : (𝔼 m) →L[ℝ] (𝔼 k)) (t : ℝ) :
    Submodule ℚ (𝔼 k) :=
  minFilt (E.map (q.toLinearMap.restrictScalars ℤ)) t

/-- **D.16 (quantitative strictness).** `q` is `C`-strict if `F_t^intr ⊆ F_{t+C}^lift` for all
`t`. -/
def IsStrict {m k : ℕ} (E : Submodule ℤ (𝔼 m)) (q : (𝔼 m) →L[ℝ] (𝔼 k)) (C : ℝ) : Prop :=
  ∀ t : ℝ, intrFilt E q t ≤ liftFilt E q (t + C)

/-- The quotient norm gives `F_t^lift ⊆ F_t^intr` (for any `q` of norm `≤ 1`, e.g. a
coisometry). -/
theorem liftFilt_le_intrFilt {m k : ℕ} (E : Submodule ℤ (𝔼 m)) (q : (𝔼 m) →L[ℝ] (𝔼 k))
    (hq : ∀ v, ‖q v‖ ≤ ‖v‖) (t : ℝ) : liftFilt E q t ≤ intrFilt E q t := by
  rw [liftFilt, minFilt, Submodule.map_span, intrFilt, minFilt]
  apply span_mono
  rintro _ ⟨v, ⟨hv, hvn⟩, rfl⟩
  exact ⟨⟨v, hv, rfl⟩, (hq v).trans hvn⟩

lemma mem_stdLattice_two {v : 𝔼 2} (hv : v ∈ stdLattice 2) : ∀ i, ∃ z : ℤ, v i = z := by
  rw [stdLattice, Basis.mem_span_iff_repr_mem] at hv
  intro i
  obtain ⟨z, hz⟩ := hv i
  exact ⟨z, by simpa using hz.symm⟩

lemma one_le_norm_of_mem_stdLattice {v : 𝔼 2} (hv : v ∈ stdLattice 2) (h0 : v ≠ 0) :
    1 ≤ ‖v‖ := by
  obtain ⟨a, ha⟩ := mem_stdLattice_two hv 0
  obtain ⟨b, hb⟩ := mem_stdLattice_two hv 1
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push_neg at h
    apply h0
    ext i
    fin_cases i
    · simp [ha, h.1]
    · simp [hb, h.2]
  have hn : ‖v‖ ^ 2 = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [ha, hb]
  have h1 : (1 : ℝ) ≤ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
    rcases hab with h | h
    · have : (1 : ℝ) ≤ (a : ℝ) ^ 2 := by
        have := Int.one_le_abs h
        have h' : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast this
        nlinarith [abs_nonneg (a : ℝ), sq_abs (a : ℝ)]
      nlinarith [sq_nonneg (b : ℝ)]
    · have : (1 : ℝ) ≤ (b : ℝ) ^ 2 := by
        have := Int.one_le_abs h
        have h' : (1 : ℝ) ≤ |(b : ℝ)| := by exact_mod_cast this
        nlinarith [abs_nonneg (b : ℝ), sq_abs (b : ℝ)]
      nlinarith [sq_nonneg (a : ℝ)]
  nlinarith [norm_nonneg v]

section Example

variable (n : ℕ)

/-- The generator `c_n e₀` of `W_n`, with `c_n = 1/√(1 + n²)`. -/
def nogoGen : 𝔼 1 := (1 / √(1 + (n : ℝ) ^ 2)) • EuclideanSpace.single 0 1

lemma nogoProj_single_zero :
    nogoProj n (EuclideanSpace.single 0 1) = nogoGen n := by
  ext i; fin_cases i; simp [nogoProj, nogoGen]

lemma norm_nogoGen : ‖nogoGen n‖ = 1 / √(1 + (n : ℝ) ^ 2) := by
  have : 0 < 1 / √(1 + (n : ℝ) ^ 2) := by positivity
  simp [nogoGen, norm_smul, abs_of_pos this]

lemma nogoGen_ne_zero : nogoGen n ≠ 0 := by
  have : √(1 + (n : ℝ) ^ 2) ≠ 0 := by positivity
  simp [nogoGen, this]

lemma nogoImage_eq :
    (stdLattice 2).map ((nogoProj n).toLinearMap.restrictScalars ℤ) = span ℤ {nogoGen n} := by
  rw [nogoProj_map, nogoProj_single_zero]

lemma log_nogoGen : Real.log ‖nogoGen n‖ = -(1 / 2 * Real.log (1 + (n : ℝ) ^ 2)) := by
  rw [norm_nogoGen, one_div, Real.log_inv, Real.log_sqrt (by positivity)]
  ring

lemma intrFilt_le_line (t : ℝ) :
    intrFilt (stdLattice 2) (nogoProj n) t ≤ span ℚ {nogoGen n} := by
  rw [intrFilt, minFilt, span_le, nogoImage_eq]
  rintro w ⟨hw, -⟩
  obtain ⟨z, rfl⟩ := mem_span_singleton.1 hw
  rw [SetLike.mem_coe, ← Int.cast_smul_eq_zsmul ℚ]
  exact Submodule.smul_mem _ _ (subset_span rfl)

lemma line_le_liftFilt {s : ℝ} (hs : 0 ≤ s) :
    span ℚ {nogoGen n} ≤ liftFilt (stdLattice 2) (nogoProj n) s := by
  rw [span_le, Set.singleton_subset_iff, liftFilt, SetLike.mem_coe]
  refine ⟨EuclideanSpace.single 0 1, subset_span ⟨?_, ?_⟩, ?_⟩
  · exact subset_span ⟨0, by simp⟩
  · simp [Real.one_le_exp_iff.2 hs]
  · simp [nogoProj_single_zero]

lemma intrFilt_ne_bot_iff (t : ℝ) :
    intrFilt (stdLattice 2) (nogoProj n) t ≠ ⊥ ↔ -(1 / 2 * Real.log (1 + (n : ℝ) ^ 2)) ≤ t := by
  rw [← log_nogoGen, intrFilt, minFilt, Ne, span_eq_bot, nogoImage_eq]
  have hc := norm_pos_iff.2 (nogoGen_ne_zero n)
  constructor
  · intro h
    push_neg at h
    obtain ⟨w, ⟨hw, hwn⟩, hw0⟩ := h
    obtain ⟨z, rfl⟩ := mem_span_singleton.1 hw
    have hz : z ≠ 0 := by rintro rfl; simp at hw0
    have : ‖nogoGen n‖ ≤ ‖z • nogoGen n‖ := by
      rw [← Int.cast_smul_eq_zsmul ℝ, norm_smul, Real.norm_eq_abs]
      have : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
      nlinarith
    rw [Real.log_le_iff_le_exp hc]
    linarith
  · intro h hall
    have := hall (nogoGen n) ⟨subset_span rfl, by
      rw [← Real.exp_log hc]; exact Real.exp_le_exp.2 h⟩
    exact nogoGen_ne_zero n this

lemma liftFilt_ne_bot_iff (s : ℝ) :
    liftFilt (stdLattice 2) (nogoProj n) s ≠ ⊥ ↔ 0 ≤ s := by
  constructor
  · intro h
    by_contra hs
    push_neg at hs
    apply h
    rw [liftFilt, minFilt, Submodule.map_span, span_eq_bot]
    rintro _ ⟨v, ⟨hv, hvn⟩, rfl⟩
    by_cases hv0 : v = 0
    · simp [hv0]
    · have := one_le_norm_of_mem_stdLattice hv hv0
      have : Real.exp s < 1 := Real.exp_lt_one_iff.2 hs
      linarith
  · intro hs hbot
    have := line_le_liftFilt n hs
    rw [hbot, le_bot_iff, span_singleton_eq_bot] at this
    exact nogoGen_ne_zero n this

/-- **D.17 (strictness can have unbounded cost).** For `q_n(x, y) = (x + n y)/√(1 + n²)` on
`E = ℤ²`: the intrinsic filtration becomes nonzero exactly at `t = -C_n`, the lift filtration
exactly at `t = 0`, and `q_n` is `C`-strict iff `C ≥ C_n = ½ log(1 + n²)`. -/
theorem strictness_example :
    (∀ t, intrFilt (stdLattice 2) (nogoProj n) t ≠ ⊥ ↔
      -(1 / 2 * Real.log (1 + (n : ℝ) ^ 2)) ≤ t) ∧
    (∀ t, liftFilt (stdLattice 2) (nogoProj n) t ≠ ⊥ ↔ 0 ≤ t) ∧
    (∀ C, IsStrict (stdLattice 2) (nogoProj n) C ↔ 1 / 2 * Real.log (1 + (n : ℝ) ^ 2) ≤ C) := by
  refine ⟨intrFilt_ne_bot_iff n, liftFilt_ne_bot_iff n, fun C => ⟨fun h => ?_, fun h t => ?_⟩⟩
  · set Cn := 1 / 2 * Real.log (1 + (n : ℝ) ^ 2)
    have h1 := (intrFilt_ne_bot_iff n (-Cn)).2 le_rfl
    have h2 : liftFilt (stdLattice 2) (nogoProj n) (-Cn + C) ≠ ⊥ := by
      intro hb
      apply h1
      have := h (-Cn)
      rw [hb] at this
      exact le_bot_iff.1 this
    have := (liftFilt_ne_bot_iff n _).1 h2
    linarith
  · by_cases ht : intrFilt (stdLattice 2) (nogoProj n) t = ⊥
    · rw [ht]; exact bot_le
    · have := (intrFilt_ne_bot_iff n t).1 ht
      exact (intrFilt_le_line n t).trans (line_le_liftFilt n (by linarith))

end Example

end ArithCoh
