module

public import RequestProject.Jorgenson.JoLu.ScalarCmpFrame

/-!
# R3e on `C⊥`, part 3: the bound `‖G‖ ≤ K` from coercivity on `C⊥`

The constant modes are exactly where the scalar DtN map `R(λ)` degenerates as `λ → 0` (and
where the fibre and capped DtN maps differ at order `1/L`). On the complement `C⊥` a lower
bound `c ‖φ‖² ≤ ⟪R φ, φ⟫` (a **Poincaré / gap inequality on `C⊥`**) suffices for a uniform bound
of `G = perpInv e R = (Q R Q)⁻¹ ⊕ 0`:

* `bordered_lower_bound`: `min c 1 / 2 · ‖u‖² ≤ ⟪(Q T Q + P) u, u⟫`;
* `norm_inverse_le_of_lower_bound`: `‖S⁻¹‖ ≤ 1/m` for a unit `S` with `m ‖u‖² ≤ ⟪S u, u⟫`;
* `norm_proj_le`: `‖proj e‖ ≤ 1`;
* **`norm_perpInv_le_of_perp_coercive`**: `‖perpInv e T‖ ≤ 2 / min c 1 + 1`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace
open ArithCoh.Jorgenson.JoLu.ScalarSchurOp

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarCmp

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  {ι : Type*} [Fintype ι] {e : ι → B}

/-- The `K` of a `C⊥`-coercivity constant `c`. -/
def perpK (c : ℝ) : ℝ := 2 / min c 1 + 1

theorem norm_proj_le (he : Orthonormal ℝ e) : ‖proj e‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  have h := inner_proj_self_eq he u
  have h2 : ‖proj e u‖ ^ 2 ≤ ‖proj e u‖ * ‖u‖ := by
    rw [← h]; exact real_inner_le_norm _ _
  rw [one_mul]
  rcases (norm_nonneg (proj e u)).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg _
  · nlinarith

/-- **The bordered operator is bounded below** when `T` is coercive on `C⊥ = ker (proj e)`. -/
theorem bordered_lower_bound (he : Orthonormal ℝ e) {T : B →L[ℝ] B} {c : ℝ} (hc : 0 < c)
    (h : ∀ φ, proj e φ = 0 → c * ‖φ‖ ^ 2 ≤ inner ℝ (T φ) φ) (u : B) :
    min c 1 / 2 * ‖u‖ ^ 2 ≤ inner ℝ (bordered e T u) u := by
  set w := u - proj e u with hw
  have hPw : proj e w = 0 := by
    rw [hw, map_sub, ← ContinuousLinearMap.mul_apply, proj_mul_proj he, sub_self]
  have hQ : ∀ x, ((1 - proj e) x) = x - proj e x := fun x => by
    simp [ContinuousLinearMap.sub_apply]
  have hsa : ∀ x, inner ℝ ((1 - proj e) x) u = inner ℝ x w := fun x => by
    rw [hQ, inner_sub_left, inner_proj_comm, hw, inner_sub_right]
  have e1 : inner ℝ (bordered e T u) u = inner ℝ (T w) w + ‖proj e u‖ ^ 2 := by
    simp only [bordered, ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply]
    rw [inner_add_left, hsa, inner_proj_self_eq he, hQ]
  have hu : ‖u‖ ≤ ‖proj e u‖ + ‖w‖ := by
    have : u = proj e u + w := by rw [hw]; abel
    calc ‖u‖ = ‖proj e u + w‖ := by rw [← this]
      _ ≤ _ := norm_add_le _ _
  have hTw := h w hPw
  have hm1 : min c 1 ≤ c := min_le_left _ _
  have hm2 : min c 1 ≤ 1 := min_le_right _ _
  have hm0 : 0 < min c 1 := lt_min hc one_pos
  set a := ‖proj e u‖
  set b := ‖w‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have h2 : ‖u‖ ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    have := pow_le_pow_left₀ (norm_nonneg u) hu 2
    nlinarith [sq_nonneg (a - b)]
  rw [e1]
  have h3 : min c 1 * (a ^ 2 + b ^ 2) ≤ c * b ^ 2 + a ^ 2 := by
    nlinarith [sq_nonneg a, sq_nonneg b]
  have h4 : min c 1 / 2 * ‖u‖ ^ 2 ≤ min c 1 * (a ^ 2 + b ^ 2) := by
    have := mul_le_mul_of_nonneg_left h2 (le_of_lt (half_pos hm0))
    linarith
  linarith

/-- `‖S⁻¹‖ ≤ 1/m` for a unit `S` bounded below by `m > 0`. -/
theorem norm_inverse_le_of_lower_bound {S : B →L[ℝ] B} (hS : IsUnit S) {m : ℝ} (hm : 0 < m)
    (h : ∀ u, m * ‖u‖ ^ 2 ≤ inner ℝ (S u) u) : ‖Ring.inverse S‖ ≤ 1 / m := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  set N := Ring.inverse S
  have hSN : S * N = 1 := Ring.mul_inverse_cancel _ hS
  have hv : S (N v) = v := by
    have := congrArg (fun T : B →L[ℝ] B => T v) hSN
    simpa using this
  have h1 := h (N v)
  rw [hv] at h1
  have h2 : inner ℝ v (N v) ≤ ‖v‖ * ‖N v‖ := real_inner_le_norm _ _
  have hx := norm_nonneg (N v)
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hm]
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · nlinarith

/-- **`‖perpInv e T‖ ≤ 2 / min c 1 + 1`** when `T` is coercive on `C⊥`. -/
theorem norm_perpInv_le_of_perp_coercive (he : Orthonormal ℝ e) {T : B →L[ℝ] B} {c : ℝ}
    (hc : 0 < c) (h : ∀ φ, proj e φ = 0 → c * ‖φ‖ ^ 2 ≤ inner ℝ (T φ) φ) :
    ‖perpInv e T‖ ≤ perpK c := by
  have hm0 : 0 < min c 1 / 2 := half_pos (lt_min hc one_pos)
  have hlb := bordered_lower_bound he hc h
  have hU : IsUnit (bordered e T) := isUnit_of_lower_bound hm0 hlb
  have hN := norm_inverse_le_of_lower_bound hU hm0 hlb
  have hP := norm_proj_le he
  unfold perpInv perpK
  calc ‖Ring.inverse (bordered e T) - proj e‖ ≤ ‖Ring.inverse (bordered e T)‖ + ‖proj e‖ :=
        norm_sub_le _ _
    _ ≤ 1 / (min c 1 / 2) + 1 := add_le_add hN hP
    _ = 2 / min c 1 + 1 := by field_simp

theorem perpK_nonneg {c : ℝ} (hc : 0 < c) : 0 ≤ perpK c := by
  unfold perpK; have := lt_min hc one_pos; positivity

end ArithCoh.Jorgenson.JoLu.ScalarCmp
