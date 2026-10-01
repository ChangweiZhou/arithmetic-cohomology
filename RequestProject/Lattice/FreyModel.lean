module

public import Mathlib
public import RequestProject.Lattice.Frey

/-!
# The Frey quartic: tame model, splitting-field cost and branch-coordinate scale
(Frey.05, Frey.06, Frey.07)

* **Frey.05**: the chart identities of the tame model (inner chart, outer elliptic component,
  node chart), the unit computations at the nodes (so that `s` has no vertical zero or pole),
  and the boundary module `A⁴/A ≅ A³`.
* **Frey.06**: the discriminant cost bound, from the order discriminant
  `2^{r 2^r} ∏ |s_i|^{2^{r-1}}` of the multiquadratic order, and the fact that squarefree
  radicands divide the radical.
* **Frey.07**: the exact norm scaling exponents under `x = a u`, `z = a^{3/4} v`, the residue
  coordinates of the test tuples `(0, a, -b, a - b + j)`, the existence of a stable test tuple,
  and the resulting two-sided comparisons.
-/

@[expose] public section

noncomputable section

open Polynomial Real

namespace ArithCoh

/-! ## Frey.05 -/

/-- **Frey.05 (inner chart).** Substituting `x = q² X`, `z = q Z` in `z⁴ = x(x - q²)(x + u)`
gives `q⁴ (Z⁴ - X(X-1)(q² X + u))`. -/
theorem frey_inner_chart {R : Type*} [CommRing R] (q u X Z : R) :
    (q * Z) ^ 4 - (q ^ 2 * X) * (q ^ 2 * X - q ^ 2) * (q ^ 2 * X + u) =
      q ^ 4 * (Z ^ 4 - X * (X - 1) * (q ^ 2 * X + u)) := by ring

/-- **Frey.05 (outer special component).** With `x = w² - u` and `z² = w(w² - u)`, the special
fibre equation `z⁴ = x · x · (x + u)` holds and `w = z²/x`. -/
theorem frey_outer_component {R : Type*} [CommRing R] (u w : R) :
    (w * (w ^ 2 - u)) ^ 2 = (w ^ 2 - u) * (w ^ 2 - u) * ((w ^ 2 - u) + u) ∧
      w * (w ^ 2 - u) = w * (w ^ 2 - u) := ⟨by ring, rfl⟩

/-- **Frey.05 (node charts).** At the node (`z = v = 0`) the relation
`1 = h(h - v²)(z²h + u)` reads `h² u = 1`; its derivative with respect to `h` is `2uh`, a unit
when `2` is invertible (odd residue characteristic). The coefficient `¼(2h + z h_z - v h_v)` of
`s` in terms of `θ = dz/z` is `h/2` there, also a unit: `s` has no vertical zero or pole. -/
theorem frey_node_units {R : Type*} [CommRing R] (h u : R) (h2 : IsUnit (2 : R))
    (hrel : h * (h - 0 ^ 2) * (0 ^ 2 * h + u) = 1) :
    (derivative (X * (X - C ((0 : R) ^ 2)) * (C ((0 : R) ^ 2) * X + C u))).eval h = 2 * u * h ∧
      IsUnit (2 * u * h) ∧ IsUnit h ∧ IsUnit u := by
  have hhu : h * h * u = 1 := by simpa using hrel
  have hh : IsUnit h := isUnit_iff_exists_inv.2 ⟨h * u, by rw [← mul_assoc]; exact hhu⟩
  have hu : IsUnit u := isUnit_iff_exists_inv.2 ⟨h * h, by rw [mul_comm]; exact hhu⟩
  refine ⟨?_, (h2.mul hu).mul hh, hh, hu⟩
  simp [derivative_mul]
  ring

/-- **Frey.05 (the boundary module).** Branch values `(t₀, t_a, t_{-b}, t_∞) ∈ A⁴` modulo a common
constant: the map `t ↦ (t₀ - t_∞, t_a - t_∞, t_{-b} - t_∞)` is surjective onto `A³` with kernel
the constants, so `A⁴/A ≅ A³`. -/
theorem frey_boundary_module {A : Type*} [CommRing A] :
    let δ : (Fin 4 → A) →ₗ[A] (Fin 3 → A) :=
      { toFun := fun t => ![t 0 - t 3, t 1 - t 3, t 2 - t 3]
        map_add' := fun s t => by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun c t => by ext i; fin_cases i <;> simp <;> ring }
    Function.Surjective δ ∧ ∀ t, δ t = 0 ↔ ∃ c : A, t = fun _ => c := by
  intro δ
  refine ⟨fun y => ⟨![y 0, y 1, y 2, 0], ?_⟩, fun t => ⟨fun ht => ⟨t 3, ?_⟩, ?_⟩⟩
  · ext i; fin_cases i <;> simp [δ]
  · have h0 := congrFun ht 0
    have h1 := congrFun ht 1
    have h2 := congrFun ht 2
    simp [δ, sub_eq_zero] at h0 h1 h2
    funext i; fin_cases i <;> simp [h0, h1, h2]
  · rintro ⟨c, rfl⟩
    ext i; fin_cases i <;> simp [δ]

/-! ## Frey.06 -/

/-- The radical `rad n = ∏_{p ∣ n} p`. -/
def radical (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- A squarefree divisor of `n` divides `rad n`. -/
theorem squarefree_dvd_radical {s n : ℕ} (hs : Squarefree s) (hsn : s ∣ n) (hn : n ≠ 0) :
    s ∣ radical n := by
  rw [← Nat.prod_primeFactors_of_squarefree hs]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono hsn hn)

/-- For pairwise coprime `a, b, c` with squarefree divisors `s_a ∣ a`, `s_b ∣ b`, `s_c ∣ c`,
the product `s_a s_b s_c` divides `rad(abc)`. -/
theorem squarefree_parts_dvd_radical {a b c sa sb sc : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : Nat.Coprime a b) (hac : Nat.Coprime a c) (hbc : Nat.Coprime b c)
    (hsa : Squarefree sa) (hsb : Squarefree sb) (hsc : Squarefree sc)
    (hda : sa ∣ a) (hdb : sb ∣ b) (hdc : sc ∣ c) :
    sa * sb * sc ∣ radical (a * b * c) := by
  have habc : a * b * c ≠ 0 := by positivity
  have hsq : Squarefree (sa * sb * sc) := by
    have c1 : Nat.Coprime sa sb := (hab.coprime_dvd_left hda).coprime_dvd_right hdb
    have c2 : Nat.Coprime (sa * sb) sc :=
      Nat.Coprime.mul_left ((hac.coprime_dvd_left hda).coprime_dvd_right hdc)
        ((hbc.coprime_dvd_left hdb).coprime_dvd_right hdc)
    exact (Nat.squarefree_mul c2).2 ⟨(Nat.squarefree_mul c1).2 ⟨hsa, hsb⟩, hsc⟩
  exact squarefree_dvd_radical hsq (mul_dvd_mul (mul_dvd_mul hda hdb) hdc) habc

/-- **Frey.06 (cost of the explicit splitting field, arithmetic part).** Let `K₀` be the
multiquadratic field generated by `r ≤ 4` independent square roots `√s_i`, of degree `2^r ≤ 16`.
If the field discriminant divides the order discriminant `2^{r 2^r} ∏ |s_i|^{2^{r-1}}` and
`∏ |s_i| ≤ rad(abc)`, then `log |D_{K₀}| / [K₀ : ℚ] ≤ 4 log 2 + ½ log rad(abc)`. -/
theorem frey_field_cost {r : ℕ} (hr : r ≤ 4) (s : Fin r → ℤ) (hs : ∀ i, s i ≠ 0) (D : ℤ)
    (hD0 : D ≠ 0) (hD : D ∣ 2 ^ (r * 2 ^ r) * ∏ i, |s i| ^ (2 ^ (r - 1)))
    {rad : ℝ} (hrad : ((∏ i, |s i| : ℤ) : ℝ) ≤ rad) :
    (2 : ℝ) ^ r ≤ 16 ∧
      Real.log |(D : ℝ)| / 2 ^ r ≤ 4 * Real.log 2 + 1 / 2 * Real.log rad := by
  have h2r : (2 : ℝ) ^ r ≤ 16 := by
    calc (2 : ℝ) ^ r ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hr
      _ = 16 := by norm_num
  refine ⟨h2r, ?_⟩
  set P : ℤ := ∏ i, |s i|
  have hP : 0 < P := Finset.prod_pos fun i _ => abs_pos.2 (hs i)
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  have hN : 0 < 2 ^ (r * 2 ^ r) * ∏ i, |s i| ^ (2 ^ (r - 1)) :=
    mul_pos (by positivity) (Finset.prod_pos fun i _ => pow_pos (abs_pos.2 (hs i)) _)
  have hle : |D| ≤ 2 ^ (r * 2 ^ r) * ∏ i, |s i| ^ (2 ^ (r - 1)) :=
    Int.le_of_dvd hN ((abs_dvd D _).2 hD)
  have hprod : ∏ i, |s i| ^ (2 ^ (r - 1)) = P ^ (2 ^ (r - 1)) := by
    simp only [P, Finset.prod_pow]
  rw [hprod] at hle
  have hleR : |(D : ℝ)| ≤ 2 ^ (r * 2 ^ r) * (P : ℝ) ^ (2 ^ (r - 1)) := by
    have := (Int.cast_le (R := ℝ)).2 hle
    push_cast at this
    exact this
  have hDpos : 0 < |(D : ℝ)| := abs_pos.2 (by exact_mod_cast hD0)
  have hlog := Real.log_le_log hDpos hleR
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  have h2pos : (0 : ℝ) < 2 ^ r := by positivity
  rw [div_le_iff₀ h2pos]
  have hrad' : Real.log P ≤ Real.log rad := Real.log_le_log hPR hrad
  have hlogP : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast hP)
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hcast1 : ((r * 2 ^ r : ℕ) : ℝ) = r * 2 ^ r := by push_cast; ring
  rw [hcast1] at hlog
  have hr' : (r : ℝ) ≤ 4 := by exact_mod_cast hr
  have e1 : (r : ℝ) * 2 ^ r * Real.log 2 ≤ 4 * Real.log 2 * 2 ^ r := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr' h2pos.le) hl2
    linarith
  have e2 : ((2 ^ (r - 1) : ℕ) : ℝ) * Real.log P ≤ 1 / 2 * Real.log rad * 2 ^ r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h
      have hP1 : P = 1 := by simp [P]
      have hrad1 : (1 : ℝ) ≤ rad := by rw [hP1] at hrad; exact_mod_cast hrad
      rw [hP1]
      have := Real.log_nonneg hrad1
      simp; linarith
    · have hcast2 : ((2 ^ (r - 1) : ℕ) : ℝ) = 2 ^ r / 2 := by
        have : (2 : ℝ) ^ r = 2 ^ (r - 1) * 2 := by
          rw [← pow_succ]; congr 1; omega
        rw [this]; push_cast; ring
      rw [hcast2]
      calc 2 ^ r / 2 * Real.log P ≤ 2 ^ r / 2 * Real.log rad :=
            mul_le_mul_of_nonneg_left hrad' (by positivity)
        _ = _ := by ring
  linarith

/-! ## Frey.07 -/

/-- **Frey.07 (exact norm scaling).** Under `x = a u`, `z = a^{3/4} v` (`a > 0`):
`η_{a,b} = dx/(4z³)` scales by `a · (a^{3/4})^{-3} = a^{-5/4}`, `s = zη` by `a^{-1/2}`, the
connecting cocycle (divided by `s`) by `a^{1/2}`, and the first three bicanonical frame factors
`η², xη², x²η²` are `a^{-5/2}, a^{-3/2}, a^{-1/2}`. The squared norm therefore scales by `a`. -/
theorem frey_scaling_exponents {a : ℝ} (ha : 0 < a) :
    a * (a ^ (3 / 4 : ℝ)) ^ (-3 : ℝ) = a ^ (-5 / 4 : ℝ) ∧
    a ^ (3 / 4 : ℝ) * a ^ (-5 / 4 : ℝ) = a ^ (-1 / 2 : ℝ) ∧
    (a ^ (-1 / 2 : ℝ))⁻¹ = a ^ (1 / 2 : ℝ) ∧
    (a ^ (-5 / 4 : ℝ)) ^ (2 : ℝ) = a ^ (-5 / 2 : ℝ) ∧
    a * a ^ (-5 / 2 : ℝ) = a ^ (-3 / 2 : ℝ) ∧
    a ^ (2 : ℝ) * a ^ (-5 / 2 : ℝ) = a ^ (-1 / 2 : ℝ) ∧
    (a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a := by
  have e : ∀ x y : ℝ, a ^ x * a ^ y = a ^ (x + y) := fun x y => (rpow_add ha x y).symm
  have p : ∀ x y : ℝ, (a ^ x) ^ y = a ^ (x * y) := fun x y => (rpow_mul ha.le x y).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [p]
    conv_lhs => enter [1]; rw [← rpow_one a]
    rw [e]; norm_num
  · rw [e]; norm_num
  · rw [← rpow_neg ha.le]; norm_num
  · rw [p]; norm_num
  · conv_lhs => enter [1]; rw [← rpow_one a]
    rw [e]; norm_num
  · rw [e]; norm_num
  · rw [p]; norm_num

/-- **Frey.07 (residue coordinates of the test tuples).** The branch tuples
`(t₀, t_a, t_{-b}, t_∞) = (0, a, -b, a - b + j)` have residue coordinates `(U, V, W₀) = (0, 1, -j)`. -/
theorem frey_test_tuple_residues {a b : ℚ} (ha : 0 < a) (hb : 0 < b) (j : ℚ) :
    freyU a b 0 a (-b) = 0 ∧ freyV a b a (-b) = 1 ∧ freyW a b a (-b) (a - b + j) = -j := by
  have hc : a + b ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩ <;> simp only [freyU, freyV, freyW] <;> field_simp <;> ring

/-- **Frey.07 (fourth test value avoids the first three).** For at least one `j ∈ {0, 1, 2, 3}` the
fourth value `a - b + j` is different from each of `0`, `a`, `-b`.

AUDIT NOTE: this is *weaker* than the pairwise distinctness of the full tuple
`(0, a, -b, a - b + j)`: the hypothesis `0 < a` does not force `0, a, -b` to be distinct (e.g.
`b = 0`, see the regression examples below).  The complete statement, under the additional
hypothesis `0 < b`, is `frey_exists_stable_test_tuple_pairwise`.  The hypothesis `0 < a` is not
used by the proof and is kept only for backwards compatibility of this public name. -/
theorem frey_exists_stable_test_tuple {a b : ℤ} (ha : 0 < a) :
    ∃ j : ℤ, 0 ≤ j ∧ j ≤ 3 ∧ a - b + j ≠ 0 ∧ a - b + j ≠ a ∧ a - b + j ≠ -b := by
  by_cases h0 : a - b ≠ 0 ∧ a - b ≠ a ∧ a - b ≠ -b
  · exact ⟨0, le_rfl, by norm_num, by simpa using h0⟩
  by_cases h1 : a - b + 1 ≠ 0 ∧ a - b + 1 ≠ a ∧ a - b + 1 ≠ -b
  · exact ⟨1, by norm_num, by norm_num, h1⟩
  by_cases h2 : a - b + 2 ≠ 0 ∧ a - b + 2 ≠ a ∧ a - b + 2 ≠ -b
  · exact ⟨2, by norm_num, by norm_num, h2⟩
  refine ⟨3, by norm_num, le_rfl, ?_⟩
  push_neg at h0 h1 h2
  omega

/-- The fourth value `a - b + j` avoids `0`, `a` and `-b` for some `j ∈ {0, 1, 2, 3}` (no hypotheses
needed). -/
theorem frey_test_value_avoids (a b : ℤ) :
    ∃ j : ℤ, 0 ≤ j ∧ j ≤ 3 ∧ a - b + j ≠ 0 ∧ a - b + j ≠ a ∧ a - b + j ≠ -b := by
  by_cases h0 : a - b ≠ 0 ∧ a - b ≠ a ∧ a - b ≠ -b
  · exact ⟨0, le_rfl, by norm_num, by simpa using h0⟩
  by_cases h1 : a - b + 1 ≠ 0 ∧ a - b + 1 ≠ a ∧ a - b + 1 ≠ -b
  · exact ⟨1, by norm_num, by norm_num, h1⟩
  by_cases h2 : a - b + 2 ≠ 0 ∧ a - b + 2 ≠ a ∧ a - b + 2 ≠ -b
  · exact ⟨2, by norm_num, by norm_num, h2⟩
  refine ⟨3, by norm_num, le_rfl, ?_⟩
  push_neg at h0 h1 h2
  omega

/-- **Frey.07 (a stable test tuple exists, complete form).** If `0 < a` and `0 < b`, then for some
`j ∈ {0, 1, 2, 3}` the complete tuple `(0, a, -b, a - b + j)` is pairwise distinct (i.e. stable
in the sense of Frey.03). -/
theorem frey_exists_stable_test_tuple_pairwise {a b : ℤ} (ha : 0 < a) (hb : 0 < b) :
    ∃ j : ℤ, 0 ≤ j ∧ j ≤ 3 ∧ Function.Injective ![(0 : ℤ), a, -b, a - b + j] := by
  obtain ⟨j, hj0, hj3, h1, h2, h3⟩ := frey_test_value_avoids a b
  refine ⟨j, hj0, hj3, ?_⟩
  intro i k hik
  fin_cases i <;> fin_cases k <;> simp at hik ⊢ <;> omega

/-- Regression (degenerate case `b = 0`): the weak statement still holds, but the complete tuple
`(0, a, -b, a - b + j)` is never pairwise distinct, because `0 = -b`. -/
example : (∃ j : ℤ, 0 ≤ j ∧ j ≤ 3 ∧ (1 : ℤ) - 0 + j ≠ 0 ∧ (1 : ℤ) - 0 + j ≠ 1 ∧
    (1 : ℤ) - 0 + j ≠ -0) ∧
    ∀ j : ℤ, ¬ Function.Injective ![(0 : ℤ), 1, -0, 1 - 0 + j] := by
  refine ⟨frey_exists_stable_test_tuple (by norm_num), fun j h => ?_⟩
  have := @h 0 2 (by simp)
  exact absurd this (by decide)

/-- Regression (valid positive coprime case `a = 3`, `b = 5`): `j = 0` gives the pairwise distinct
tuple `(0, 3, -5, -2)`. -/
example : Function.Injective ![(0 : ℤ), 3, -5, 3 - 5 + 0] := by decide

example : ∃ j : ℤ, 0 ≤ j ∧ j ≤ 3 ∧ Function.Injective ![(0 : ℤ), 3, -5, 3 - 5 + j] :=
  frey_exists_stable_test_tuple_pairwise (by norm_num) (by norm_num)

/-- **Frey.07 (two-sided comparison).** Suppose the positive definite forms satisfy
`c₁ |t|² ≤ tᵀ H t ≤ c₂ |t|²` uniformly on the parameter interval, and `‖e_t‖² = a tᵀ H t` for the
difference vector `t` (the exact scaling formula). Then every nonzero integral branch difference
has `‖e_t‖² ≥ c₁ a`, and the difference vector `(-3, -2, -1)` of the tuple `(0, 1, 2, 3)` has
`‖e_t‖² ≤ 14 c₂ a`: the smallest stable norm is comparable to `√a`. In plane residue
coordinates a stable integral class has `|V| ≥ 1` and scaled second coordinate
`|a^{3/2} V| ≥ a^{3/2}`. -/
theorem frey_scale_comparison {a c₁ c₂ : ℝ} (ha : 0 < a) (hc₁ : 0 < c₁)
    (H : (Fin 3 → ℝ) → ℝ) (hH : ∀ t, c₁ * ∑ i, t i ^ 2 ≤ H t ∧ H t ≤ c₂ * ∑ i, t i ^ 2)
    (normSq : (Fin 3 → ℝ) → ℝ) (hnorm : ∀ t, normSq t = a * H t) :
    (∀ t : Fin 3 → ℤ, t ≠ 0 → c₁ * a ≤ normSq (fun i => (t i : ℝ))) ∧
      normSq ![-3, -2, -1] ≤ 14 * c₂ * a ∧
      ∀ V : ℤ, V ≠ 0 → a ^ (3 / 2 : ℝ) ≤ |a ^ (3 / 2 : ℝ) * V| := by
  refine ⟨fun t ht => ?_, ?_, fun V hV => ?_⟩
  · rw [hnorm]
    obtain ⟨i, hi⟩ : ∃ i, t i ≠ 0 := by
      by_contra h; push_neg at h; exact ht (funext h)
    have h1 : (1 : ℝ) ≤ ∑ j, ((t j : ℤ) : ℝ) ^ 2 := by
      have hti : (1 : ℝ) ≤ ((t i : ℤ) : ℝ) ^ 2 := by
        have : 1 ≤ (t i) ^ 2 := by
          have := Int.one_le_abs hi
          nlinarith [sq_abs (t i)]
        exact_mod_cast this
      calc (1 : ℝ) ≤ ((t i : ℤ) : ℝ) ^ 2 := hti
        _ ≤ _ := Finset.single_le_sum (f := fun j => ((t j : ℤ) : ℝ) ^ 2)
            (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have := (hH fun i => (t i : ℝ)).1
    have h2 : c₁ * 1 ≤ c₁ * ∑ j, ((t j : ℤ) : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h1 hc₁.le
    have h3 : c₁ ≤ H fun i => (t i : ℝ) := by linarith
    nlinarith
  · rw [hnorm]
    have := (hH ![-3, -2, -1]).2
    simp [Fin.sum_univ_three] at this
    nlinarith
  · have hV1 : (1 : ℝ) ≤ |(V : ℝ)| := by exact_mod_cast Int.one_le_abs hV
    rw [abs_mul, abs_of_pos (rpow_pos_of_pos ha _)]
    have := rpow_pos_of_pos ha (3 / 2 : ℝ)
    nlinarith

end ArithCoh
