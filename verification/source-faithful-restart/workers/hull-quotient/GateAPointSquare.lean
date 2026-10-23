import TateCurvesTheta.TateCurve.SphereBounds
import TateCurvesTheta.Analysis.UltrametricSqrt

/-!
# The marked evaluation points lift to the doubled cover (Gate A, premise `H`, analytic part)

`GateADoubleOriginal` presents the `2`-isogeny double covering `X'` of the original curve by the
chart `s² = x − e`, where `e = X(√q)` is the `x`-coordinate of the `2`-torsion point `√q = z^ℓ`
of the Tate curve. A rational point `P` of the curve lifts to a rational point of `X'` (away from
`e`) exactly when `x(P) − e` is a square in the base field.

This module proves the needed square property for the EtTh evaluation points
`u_j = −z^{2j}` (`0 ≤ 2j < ℓ`, `z^{2ℓ} = q`), in any complete ultrametric field with `‖2‖ = 1`
containing a square root `τ` of `−1`:

* `norm_X_sqrt_sub_le`: `X(√q) = 2√q/(1 − √q)² + O(q)`, hence `‖X(√q)‖ ≤ ‖√q‖`
  (`norm_X_sqrt_le`);
* `exists_sq_X_neg_one_sub`: `X(−1) − X(√q) = −¼ (1 + ε)` with `‖ε‖ < 1`, a square because
  `τ² = −1`;
* `exists_sq_X_annulus_sub`: for `‖√q‖ < ‖u‖ < 1` and `u = −s²`,
  `X(u) − X(√q) = u (1 + ε)` with `‖ε‖ < 1`, a square because `u = (τ s)²`;
* `exists_sq_X_evaluation_sub`: the combined statement for `u_j = −z^{2j}`.

The square class is exactly that of `−1`: without `τ` the conclusion fails in general, which is
why EtTh needs `√−1` in the base field.
-/

noncomputable section

namespace Iut.SourceFaithful.GateAPointSquare

open TateCurvesTheta

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable (t : TateParameter K)

omit [CompleteSpace K] in
theorem norm_one_sub_eq_one {x : K} (hx : ‖x‖ < 1) : ‖1 - x‖ = 1 := by
  rw [TateParameter.norm_one_sub_of_norm_ne_one hx.ne, max_eq_left hx.le]

section Sqrt
variable (v : Kˣ) (hv : (v : K) ^ 2 = t.q)
include hv

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem norm_sqrt_lt_one : ‖(v : K)‖ < 1 := by
  have h := t.norm_lt_one
  rw [← hv, norm_pow] at h
  by_contra hc
  exact absurd h (not_lt.2 (one_le_pow₀ (not_lt.1 hc)))

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem norm_q_lt_norm_sqrt : ‖(t.q : K)‖ < ‖(v : K)‖ := by
  rw [← hv, norm_pow, sq]
  have h0 : 0 < ‖(v : K)‖ := norm_pos_iff.2 v.ne_zero
  exact mul_lt_of_lt_one_left h0 (norm_sqrt_lt_one t v hv)

omit [IsUltrametricDist K] [CompleteSpace K] in
/-- The two leading terms of `X(√q)` coincide. -/
theorem Xterm_sqrt : t.Xterm v 0 + t.Xterm v (-1) = 2 * ((v : K) / (1 - v) ^ 2) := by
  have hv0 : (v : K) ≠ 0 := v.ne_zero
  have h1 : (1 : K) - v ≠ 0 := by
    intro h
    have := norm_sqrt_lt_one t v hv
    rw [← sub_eq_zero.1 h, norm_one] at this
    exact lt_irrefl _ this
  have h1' : (v : K) - 1 ≠ 0 := fun h => h1 (by rw [← neg_sub, h, neg_zero])
  simp only [TateParameter.Xterm_apply, zpow_zero, one_mul, zpow_neg_one, ← hv]
  have h2 : (1 : K) - ((v : K) ^ 2)⁻¹ * v = ((v : K) - 1) / v := by field_simp
  rw [h2]
  field_simp
  ring

/-- `X(√q) = 2√q/(1 − √q)² + O(q)`. -/
theorem norm_X_sqrt_sub_le :
    ‖t.X v - 2 * ((v : K) / (1 - v) ^ 2)‖ ≤ ‖(t.q : K)‖ := by
  rw [← Xterm_sqrt t v hv, ← sub_sub]
  exact t.norm_X_sub_annulus_le (norm_q_lt_norm_sqrt t v hv) (norm_sqrt_lt_one t v hv)

/-- `‖X(√q)‖ ≤ ‖√q‖`. -/
theorem norm_X_sqrt_le : ‖t.X v‖ ≤ ‖(v : K)‖ := by
  have hlead : ‖2 * ((v : K) / (1 - v) ^ 2)‖ ≤ ‖(v : K)‖ := by
    rw [norm_mul, norm_div, norm_pow, norm_one_sub_eq_one (norm_sqrt_lt_one t v hv), one_pow,
      div_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K 2)
  have h := norm_X_sqrt_sub_le t v hv
  calc ‖t.X v‖ = ‖(t.X v - 2 * ((v : K) / (1 - v) ^ 2)) + 2 * ((v : K) / (1 - v) ^ 2)‖ := by
        rw [sub_add_cancel]
    _ ≤ max ‖t.X v - 2 * ((v : K) / (1 - v) ^ 2)‖ ‖2 * ((v : K) / (1 - v) ^ 2)‖ :=
        IsUltrametricDist.norm_add_le_max _ _
    _ ≤ ‖(v : K)‖ := max_le (h.trans (norm_q_lt_norm_sqrt t v hv).le) hlead

end Sqrt

variable (h2 : ‖(2 : K)‖ = 1) (τ : K) (hτ : τ ^ 2 = -1)
include h2 hτ

/-- **The point `−1`**: `X(−1) − X(√q)` is a square. -/
theorem exists_sq_X_neg_one_sub (v : Kˣ) (hv : (v : K) ^ 2 = t.q) :
    ∃ r : K, r ^ 2 = t.X (-1) - t.X v := by
  have h4 : ‖(4 : K)‖ = 1 := by rw [norm_four_eq, h2, one_pow]
  have h4ne : (4 : K) ≠ 0 := by
    intro h; rw [h, norm_zero] at h4; exact zero_ne_one h4
  have hnode := t.norm_X_sub_node_le (u := -1) (by simp)
  have hnode' : ((-1 : Kˣ) : K) / (1 - ((-1 : Kˣ) : K)) ^ 2 = -(1 / 4) := by
    have h2ne : (2 : K) ≠ 0 := by intro h; rw [h, norm_zero] at h2; exact zero_ne_one h2
    simp only [Units.val_neg, Units.val_one, sub_neg_eq_add]
    ring
  rw [hnode'] at hnode
  have hX := norm_X_sqrt_le t v hv
  have hvq := norm_q_lt_norm_sqrt t v hv
  have hv1 := norm_sqrt_lt_one t v hv
  -- `a := −4 (X(−1) − X(√q))` is a principal unit
  have hdiff : ‖(t.X (-1) - t.X v) + 1 / 4‖ < 1 := by
    have : (t.X (-1) - t.X v) + 1 / 4 = (t.X (-1) - -(1 / 4)) + (-(t.X v)) := by ring
    rw [this]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt hnode (hvq.trans hv1)
    · rw [norm_neg]; exact lt_of_le_of_lt hX hv1
  obtain ⟨y, hy⟩ := exists_sq_eq_of_norm_sub_one_lt h2
    (a := -4 * (t.X (-1) - t.X v)) (by
      have : -4 * (t.X (-1) - t.X v) - 1 = -4 * ((t.X (-1) - t.X v) + 1 / 4) := by
        field_simp; ring
      rw [this, norm_mul, norm_neg, h4, one_mul]
      exact hdiff)
  refine ⟨τ * y / 2, ?_⟩
  have h2ne : (2 : K) ≠ 0 := by intro h; rw [h, norm_zero] at h2; exact zero_ne_one h2
  rw [div_pow, mul_pow, hτ, hy]
  field_simp
  ring

omit hτ in
/-- `X(−1) ≠ X(√q)`: the first chart function does not vanish at the point `−1`. -/
theorem X_neg_one_sub_ne_zero (v : Kˣ) (hv : (v : K) ^ 2 = t.q) : t.X (-1) - t.X v ≠ 0 := by
  have h4 : ‖(4 : K)‖ = 1 := by rw [norm_four_eq, h2, one_pow]
  have hnode := t.norm_X_sub_node_le (u := -1) (by simp)
  have hnode' : ((-1 : Kˣ) : K) / (1 - ((-1 : Kˣ) : K)) ^ 2 = -(1 / 4) := by
    simp only [Units.val_neg, Units.val_one, sub_neg_eq_add]
    ring
  rw [hnode'] at hnode
  have hX := norm_X_sqrt_le t v hv
  have hvq := norm_q_lt_norm_sqrt t v hv
  have hv1 := norm_sqrt_lt_one t v hv
  intro h0
  have hdiff : ‖(t.X (-1) - t.X v) + 1 / 4‖ < 1 := by
    have : (t.X (-1) - t.X v) + 1 / 4 = (t.X (-1) - -(1 / 4)) + (-(t.X v)) := by ring
    rw [this]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt hnode (hvq.trans hv1)
    · rw [norm_neg]; exact lt_of_le_of_lt hX hv1
  rw [h0, zero_add, norm_div, norm_one, h4, div_one] at hdiff
  exact lt_irrefl _ hdiff

/-- **The middle annulus**: for `‖√q‖ < ‖u‖ < 1` and `u = −s²`, `X(u) − X(√q)` is a square. -/
theorem exists_sq_X_annulus_sub (v : Kˣ) (hv : (v : K) ^ 2 = t.q) (u : Kˣ)
    (hlo : ‖(v : K)‖ < ‖(u : K)‖) (hhi : ‖(u : K)‖ < 1) (s : K) (hs : (u : K) = -s ^ 2) :
    ∃ r : K, r ^ 2 = t.X u - t.X v := by
  have hu0 : (u : K) ≠ 0 := u.ne_zero
  have hun : 0 < ‖(u : K)‖ := norm_pos_iff.2 hu0
  have hvq := norm_q_lt_norm_sqrt t v hv
  have hqu : ‖(t.q : K)‖ < ‖(u : K)‖ := hvq.trans hlo
  -- the four error terms
  have e1 : ‖t.X u - t.Xterm u 0 - t.Xterm u (-1)‖ < ‖(u : K)‖ :=
    lt_of_le_of_lt (t.norm_X_sub_annulus_le hqu hhi) hqu
  have e2 : ‖t.Xterm u 0 - u‖ < ‖(u : K)‖ := by
    have h1u : (1 : K) - u ≠ 0 := by
      intro h
      rw [← sub_eq_zero.1 h, norm_one] at hhi
      exact lt_irrefl _ hhi
    have : t.Xterm u 0 - u = u * (u * (2 - u)) / (1 - u) ^ 2 := by
      rw [t.Xterm_zero_apply]; field_simp; ring
    rw [this, norm_div, norm_pow, norm_one_sub_eq_one hhi, one_pow, div_one, norm_mul,
      norm_mul]
    have h2u : ‖(2 : K) - u‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (by rw [norm_neg]; exact hhi.le))
      exact IsUltrametricDist.norm_natCast_le_one K 2
    calc ‖(u : K)‖ * (‖(u : K)‖ * ‖(2 : K) - u‖) ≤ ‖(u : K)‖ * (‖(u : K)‖ * 1) := by
          gcongr
      _ = ‖(u : K)‖ * ‖(u : K)‖ := by rw [mul_one]
      _ < ‖(u : K)‖ := mul_lt_of_lt_one_right hun hhi
  have e3 : ‖t.Xterm u (-1)‖ < ‖(u : K)‖ := by
    rw [t.norm_Xterm_neg_one hqu, div_lt_iff₀ hun, ← hv, norm_pow, sq]
    exact mul_lt_mul'' hlo hlo (norm_nonneg _) (norm_nonneg _)
  have e4 : ‖t.X v‖ < ‖(u : K)‖ := lt_of_le_of_lt (norm_X_sqrt_le t v hv) hlo
  have hdiff : ‖(t.X u - t.X v) - u‖ < ‖(u : K)‖ := by
    have : (t.X u - t.X v) - u = ((t.X u - t.Xterm u 0 - t.Xterm u (-1)) + (t.Xterm u 0 - u)) +
        (t.Xterm u (-1) + -(t.X v)) := by ring
    rw [this]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt e1 e2)
    · refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt e3 ?_)
      rwa [norm_neg]
  obtain ⟨y, hy⟩ := exists_sq_eq_of_norm_sub_one_lt h2 (a := (t.X u - t.X v) / u) (by
    have : (t.X u - t.X v) / u - 1 = ((t.X u - t.X v) - u) / u := by field_simp
    rw [this, norm_div, div_lt_one hun]
    exact hdiff)
  refine ⟨τ * s * y, ?_⟩
  rw [mul_pow, mul_pow, hτ, hy]
  field_simp
  rw [hs]
  ring

/-- **The EtTh evaluation points**: for `z^{2ℓ} = q` and `2j < ℓ`, the difference
`X(−z^{2j}) − X(z^ℓ)` is a square. -/
theorem exists_sq_X_evaluation_sub (z : Kˣ) (ℓ j : ℕ) (hz : ((z : K)) ^ (2 * ℓ) = t.q)
    (hj : 2 * j < ℓ) :
    ∃ r : K, r ^ 2 = t.X (-(z ^ (2 * j))) - t.X (z ^ ℓ) := by
  have hv : ((z ^ ℓ : Kˣ) : K) ^ 2 = t.q := by
    rw [Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, hz]
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · simpa using exists_sq_X_neg_one_sub t h2 τ hτ (z ^ ℓ) hv
  · have hz1 : ‖(z : K)‖ < 1 := by
      have h1 := norm_sqrt_lt_one t (z ^ ℓ) hv
      rw [Units.val_pow_eq_pow_val, norm_pow] at h1
      have hℓ : ℓ ≠ 0 := by omega
      by_contra hc
      exact absurd h1 (not_lt.2 (one_le_pow₀ (not_lt.1 hc)))
    have hz0 : 0 < ‖(z : K)‖ := norm_pos_iff.2 z.ne_zero
    refine exists_sq_X_annulus_sub t h2 τ hτ (z ^ ℓ) hv (-(z ^ (2 * j))) ?_ ?_ ((z : K) ^ j) ?_
    · simp only [Units.val_neg, Units.val_pow_eq_pow_val, norm_neg, norm_pow]
      exact pow_lt_pow_right_of_lt_one₀ hz0 hz1 hj
    · simp only [Units.val_neg, Units.val_pow_eq_pow_val, norm_neg, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hz1 (by omega)
    · simp only [Units.val_neg, Units.val_pow_eq_pow_val]
      ring

end Iut.SourceFaithful.GateAPointSquare

#print axioms Iut.SourceFaithful.GateAPointSquare.exists_sq_X_evaluation_sub
