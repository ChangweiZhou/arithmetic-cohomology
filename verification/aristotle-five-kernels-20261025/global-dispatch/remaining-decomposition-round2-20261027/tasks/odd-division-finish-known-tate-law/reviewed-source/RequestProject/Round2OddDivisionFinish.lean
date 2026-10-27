module

public import Mathlib
public import RequestProject.Round2Division

/-!
# Gate A residual round 2, Part 4 (finish): the odd Tate division multiplication theorem

Kernel namespace `GateAKernels.Round2.OddDivisionFinish`.  `K` is a complete nontrivially normed
ultrametric field, `q ≠ 0`, `‖q‖ < 1`.  Pinned objects (reused, not redefined): `θ_q`
(`GateAKernels.Task1.theta`), `H_q(u) = u θ_q(-u²)` (`thetaOdd`), `C_q` (`euler`), the literal
`X_q`, `Y_q` (`Round2.Division.Xq/Yq`).  `ψ_n` is Mathlib's literal standard division polynomial
`WeierstrassCurve.ψ` (`ψ₁ = 1`, `ψ₂ = 2Y + a₁X + a₃`, normalized EDS recurrences) of the standard
Tate model `tateCurve q : y² + xy = x³ + a₄(q) x + a₆(q)`.

The only external inputs are the local Tate-library facts collected in `TateInputs q`
(parametrization `P` into Mathlib's point group, group law, affine coordinate description
`P(t) = (X_q(t), Y_q(t))` for `t ∉ q^ℤ`, and the already-bound difference lemma).  None of them is a
division or multiplication identity.

Main results:
* `tate_psi3` (Step 1): `ψ₃(P_t) = ψ₂(P_t)² (X_q(t) - X_q(t²))` from `P(t²) = 2P(t)` and the
  standard Weierstrass doubling formulas; `Wn_three_eq`: `W₃ = ψ₃` via the proved `W3_formula`.
* `Wn_four_eq_mul`, `tate_psi4`, `Wn_four_eq` (Step 2): `W₄(u) = W₂(u²) W₂(u)⁴`,
  `ψ₂(2P)ψ₂(P)⁴ = ψ₄(P)`, hence `W₂ = -ψ₂`, `W₄ = -ψ₄` (sign kept).
* `Wn_odd`, `Wn_even`, `Wn_eq_normEDS` (Step 3): the normalized recurrences for `W` from the
  three-term `H` relation, and uniqueness from `W₁, W₂, W₃, W₄` on the generic domain;
  `mult_generic_odd` / `mult_generic_even`.
* `generic_compl_countable`, `generic_dense`, `odd_multiplication` (Step 4 and FINAL): extension of
  the multiplied identity to every `u` with `u² ∉ q^ℤ` and every odd `n`, by countability of the bad
  set, density of the complement of a countable set, and continuity.
* `odd_multiplication_norm_one`, `odd_psi_eq_zero_of_torsion`, `odd_multiplication_two_torsion`
  (`u² = -1`, where `ψ₂(P_u) = 0`), `chart_value_odd_multiplication(_tau)` (original consumer).
-/

@[expose] public section

namespace GateAKernels.Round2.OddDivisionFinish

open Filter Topology Polynomial GateAKernels.Task1 GateAKernels.ThetaTriple
  GateAKernels.DivisionThetaMultiplication GateAKernels.Round2.Division

/-! ### General Weierstrass doubling algebra (any field, any `a₁ … a₆`) -/

section Doubling

variable {F : Type*} [Field F] (W : WeierstrassCurve F)

/-- `ψ₃ = ψ₂² (x(P) - x(2P))` with the standard tangent slope, cleared of denominators. -/
theorem doubling_psi3 {x y ℓ : F} (h : W.toAffine.Equation x y)
    (hℓ : ℓ * (2 * y + W.a₁ * x + W.a₃) = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) :
    (2 * y + W.a₁ * x + W.a₃) ^ 2 * (x - W.toAffine.addX x x ℓ) = W.Ψ₃.eval x := by
  rw [WeierstrassCurve.Affine.equation_iff] at h
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Ψ₃, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  simp
  grind

/-- `ψ₂(P)³ ψ₂(2P) = preΨ₄(x(P))`, i.e. `ψ₄(P) = ψ₂(2P) ψ₂(P)⁴`, cleared of denominators. -/
theorem doubling_psi4 {x y ℓ : F} (h : W.toAffine.Equation x y)
    (hℓ : ℓ * (2 * y + W.a₁ * x + W.a₃) = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) :
    (2 * y + W.a₁ * x + W.a₃) ^ 3 *
        (2 * W.toAffine.addY x x y ℓ + W.a₁ * W.toAffine.addX x x ℓ + W.a₃) =
      W.preΨ₄.eval x := by
  rw [WeierstrassCurve.Affine.equation_iff] at h
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addY,
    WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY, WeierstrassCurve.preΨ₄,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  simp
  grind

/-- If `Q = P + P` for affine points `P = (x, y)`, `Q = (x', y')` of the group of a Weierstrass
curve, then `ψ₂(P) ≠ 0` and `Q` has the standard doubling coordinates. -/
theorem double_coords [DecidableEq F] {x y x' y' : F} (h : W.toAffine.Nonsingular x y)
    (h' : W.toAffine.Nonsingular x' y')
    (hd : (WeierstrassCurve.Affine.Point.some h' : W.toAffine.Point) = .some h + .some h) :
    2 * y + W.a₁ * x + W.a₃ ≠ 0 ∧ ∃ ℓ : F,
      ℓ * (2 * y + W.a₁ * x + W.a₃) = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y ∧
      x' = W.toAffine.addX x x ℓ ∧ y' = W.toAffine.addY x x y ℓ := by
  by_cases hy : y = W.toAffine.negY x y
  · rw [WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy] at hd
    cases hd
  · rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy] at hd
    simp only [WeierstrassCurve.Affine.Point.some.injEq] at hd
    have hneg : y - W.toAffine.negY x y = 2 * y + W.a₁ * x + W.a₃ := by
      simp only [WeierstrassCurve.Affine.negY]; ring
    have hne : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
      rw [← hneg]; exact sub_ne_zero.mpr hy
    refine ⟨hne, W.toAffine.slope x x y y, ?_, hd.1, hd.2⟩
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy, hneg, div_mul_cancel₀ _ hne]

end Doubling

/-! ### The standard Tate model and the local Tate-library inputs -/

section Tate

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- `s_k(q) = ∑_{n ≥ 1} n^k qⁿ / (1 - qⁿ)`. -/
noncomputable def sPow (k : ℕ) (q : K) : K :=
  ∑' n : ℕ, ((n + 1 : ℕ) : K) ^ k * q ^ (n + 1) / (1 - q ^ (n + 1))

/-- `a₄(q) = -5 s₃(q)`. -/
noncomputable def a4q (q : K) : K := -5 * sPow 3 q

/-- `a₆(q) = -(5 s₃(q) + 7 s₅(q)) / 12`. -/
noncomputable def a6q (q : K) : K := -(5 * sPow 3 q + 7 * sPow 5 q) / 12

/-- The standard Tate model `y² + xy = x³ + a₄(q) x + a₆(q)` (`a₁ = 1`, `a₂ = a₃ = 0`). -/
noncomputable def tateCurve (q : K) : WeierstrassCurve K where
  a₁ := 1
  a₂ := 0
  a₃ := 0
  a₄ := a4q q
  a₆ := a6q q

open Classical in
/-- The facts supplied by the local pinned Tate library, exposed for local binding (none of them is
a division/multiplication identity):
* `P` : the Tate parametrization `K → E_q(K)` into Mathlib's group of points of `tateCurve q`;
* `P_mul` : the group law `P(st) = P(s) + P(t)`;
* `P_coord` : for `t ∉ q^ℤ` the point `P(t)` is the affine point `(X_q(t), Y_q(t))` (this includes
  the Weierstrass equation and nonsingularity for the literal series);
* `difference` : the supplied difference lemma, already bound to the local Tate coordinates. -/
structure TateInputs (q : K) where
  P : K → (tateCurve q).toAffine.Point
  P_mul : ∀ s t : K, s ≠ 0 → t ≠ 0 → P (s * t) = P s + P t
  P_coord : ∀ t : K, t ≠ 0 → (∀ m : ℤ, q ^ m * t ≠ 1) →
    ∃ h : (tateCurve q).toAffine.Nonsingular (Xq q t) (Yq q t), P t = .some h
  difference : DifferenceLemma q

variable {q : K}

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem tateCurve_eqn (T : TateInputs q) {t : K} (ht0 : t ≠ 0) (ht : ∀ m : ℤ, q ^ m * t ≠ 1) :
    (tateCurve q).toAffine.Equation (Xq q t) (Yq q t) :=
  (T.P_coord t ht0 ht).1.1

omit [IsUltrametricDist K] [CompleteSpace K] in
/-- Doubling on the Tate curve: from `P(t²) = 2 P(t)`, for `t, t² ∉ q^ℤ`. -/
theorem tate_double (T : TateInputs q) {t : K} (ht0 : t ≠ 0) (ht : ∀ m : ℤ, q ^ m * t ≠ 1)
    (ht2 : ∀ m : ℤ, q ^ m * t ^ 2 ≠ 1) :
    2 * Yq q t + Xq q t ≠ 0 ∧ ∃ ℓ : K,
      ℓ * (2 * Yq q t + (tateCurve q).a₁ * Xq q t + (tateCurve q).a₃) =
        3 * Xq q t ^ 2 + 2 * (tateCurve q).a₂ * Xq q t + (tateCurve q).a₄ -
          (tateCurve q).a₁ * Yq q t ∧
      Xq q (t ^ 2) = (tateCurve q).toAffine.addX (Xq q t) (Xq q t) ℓ ∧
      Yq q (t ^ 2) = (tateCurve q).toAffine.addY (Xq q t) (Xq q t) (Yq q t) ℓ := by
  classical
  obtain ⟨h, hP⟩ := T.P_coord t ht0 ht
  obtain ⟨h', hP'⟩ := T.P_coord (t ^ 2) (pow_ne_zero 2 ht0) ht2
  have hd := T.P_mul t t ht0 ht0
  rw [show t * t = t ^ 2 by ring, hP', hP] at hd
  obtain ⟨hne, ℓ, hℓ, hx, hy⟩ := double_coords (tateCurve q) h h' (by convert hd)
  refine ⟨?_, ℓ, hℓ, hx, hy⟩
  simpa [tateCurve] using hne

omit [IsUltrametricDist K] [CompleteSpace K] in
/-- **Step 1 (ψ₃ from doubling).**  `ψ₃(P_t) = ψ₂(P_t)² (X_q(t) - X_q(t²))`, `t, t² ∉ q^ℤ`. -/
theorem tate_psi3 (T : TateInputs q) {t : K} (ht0 : t ≠ 0) (ht : ∀ m : ℤ, q ^ m * t ≠ 1)
    (ht2 : ∀ m : ℤ, q ^ m * t ^ 2 ≠ 1) :
    (tateCurve q).Ψ₃.eval (Xq q t) = (2 * Yq q t + Xq q t) ^ 2 * (Xq q t - Xq q (t ^ 2)) := by
  obtain ⟨-, ℓ, hℓ, hx, -⟩ := tate_double T ht0 ht ht2
  have h := doubling_psi3 (tateCurve q) (tateCurve_eqn T ht0 ht) hℓ
  rw [hx, ← h]
  simp [tateCurve]

omit [IsUltrametricDist K] [CompleteSpace K] in
/-- **Step 2 (ψ₄ from doubling).**  `ψ₂(P_{t²}) ψ₂(P_t)⁴ = preΨ₄(X_q(t)) ψ₂(P_t) = ψ₄(P_t)`. -/
theorem tate_psi4 (T : TateInputs q) {t : K} (ht0 : t ≠ 0) (ht : ∀ m : ℤ, q ^ m * t ≠ 1)
    (ht2 : ∀ m : ℤ, q ^ m * t ^ 2 ≠ 1) :
    (2 * Yq q (t ^ 2) + Xq q (t ^ 2)) * (2 * Yq q t + Xq q t) ^ 4 =
      (tateCurve q).preΨ₄.eval (Xq q t) * (2 * Yq q t + Xq q t) := by
  obtain ⟨-, ℓ, hℓ, hx, hy⟩ := tate_double T ht0 ht ht2
  have h := doubling_psi4 (tateCurve q) (tateCurve_eqn T ht0 ht) hℓ
  rw [hx, hy, ← h]
  simp only [tateCurve]
  ring

/-! ### The generic domain and the normalized sequence `W_n` -/

variable (q) in
/-- The generic domain: `u ≠ 0` and `u^(2k) ∉ q^ℤ` for every `k ≥ 1` (non-torsion `P(u²)`). -/
def generic : Set K := {u | u ≠ 0 ∧ ∀ k : ℕ, ∀ m : ℤ, q ^ m * u ^ (2 * (k + 1)) ≠ 1}

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem generic_pow {u : K} (hu : u ∈ generic q) {k : ℕ} (hk : 1 ≤ k) :
    ∀ m : ℤ, q ^ m * (u ^ k) ^ 2 ≠ 1 := by
  intro m
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [← pow_mul, mul_comm (j + 1) 2]
  exact hu.2 j m

theorem generic_H_ne_zero (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {u : K} (hu : u ∈ generic q) {k : ℕ}
    (hk : 1 ≤ k) : thetaOdd q (u ^ k) ≠ 0 :=
  thetaOdd_ne_zero q (u ^ k) hq0 hq (pow_ne_zero _ hu.1) (generic_pow hu hk)

/-- The elliptic-net relation on powers, from the proved three-term `H` relation:
`H_{i+j} H_{i-j} H_1² = H_{i+1} H_{i-1} H_j² - H_{j+1} H_{j-1} H_i²`, `1 ≤ j < i`. -/
theorem ellnet_pow (T : TateInputs q) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {u : K}
    (hu : u ∈ generic q) {i j : ℕ} (hj : 1 ≤ j) (hji : j < i) :
    thetaOdd q (u ^ (i + j)) * thetaOdd q (u ^ (i - j)) * thetaOdd q u ^ 2 =
      thetaOdd q (u ^ (i + 1)) * thetaOdd q (u ^ (i - 1)) * thetaOdd q (u ^ j) ^ 2 -
        thetaOdd q (u ^ (j + 1)) * thetaOdd q (u ^ (j - 1)) * thetaOdd q (u ^ i) ^ 2 := by
  have hu0 := hu.1
  have h := three_term_H q (u ^ i) (u ^ j) u hq T.difference (pow_ne_zero _ hu0)
    (pow_ne_zero _ hu0) hu0 (generic_pow hu (by omega)) (generic_pow hu hj)
    (by simpa using generic_pow hu le_rfl)
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have e1 : u ^ (i' + 1) * u ^ (j' + 1) = u ^ (i' + 1 + (j' + 1)) := (pow_add _ _ _).symm
  have e2 : u ^ (i' + 1) / u ^ (j' + 1) = u ^ (i' + 1 - (j' + 1)) :=
    by rw [pow_sub₀ _ hu0 hji.le, div_eq_mul_inv]
  have e3 : u ^ (j' + 1) * u = u ^ (j' + 1 + 1) := (pow_succ _ _).symm
  have e4 : u ^ (j' + 1) / u = u ^ (j' + 1 - 1) := by
    rw [Nat.add_sub_cancel, pow_succ, mul_div_cancel_right₀ _ hu0]
  have e5 : u * u ^ (i' + 1) = u ^ (i' + 1 + 1) := by ring
  have e6 : u / u ^ (i' + 1) = (u ^ (i' + 1 - 1))⁻¹ := by
    rw [Nat.add_sub_cancel, pow_succ]; field_simp
  rw [e1, e2, e3, e4, e5, e6, thetaOdd_inv q _ hq0 hq (pow_ne_zero _ hu0)] at h
  linear_combination h

variable (q) in
/-- `W_n(u) = C_q^(3(n²-1)) H_q(uⁿ) / H_q(u)^(n²)`, written as `(C_q³/H_q(u))^(n²) H_q(uⁿ) / C_q³`. -/
noncomputable def Wn (u : K) (n : ℕ) : K :=
  (euler q ^ 3 / thetaOdd q u) ^ (n ^ 2) * thetaOdd q (u ^ n) / euler q ^ 3

theorem Wn_mul (hq : ‖q‖ < 1) {u : K} (hH : thetaOdd q u ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    Wn q u n * thetaOdd q u ^ (n ^ 2) = euler q ^ (3 * (n ^ 2 - 1)) * thetaOdd q (u ^ n) := by
  have hC : euler q ≠ 0 := euler_ne_zero q hq
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have : 3 * ((k + 1) ^ 2 - 1) = 3 * (k ^ 2 + 2 * k) := by
    congr 1; rw [show (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 by ring]; omega
  rw [this]
  unfold Wn
  rw [div_pow]
  field_simp
  ring

theorem Wn_one (hq : ‖q‖ < 1) {u : K} (hH : thetaOdd q u ≠ 0) : Wn q u 1 = 1 := by
  have hC : euler q ≠ 0 := euler_ne_zero q hq
  unfold Wn; simp only [one_pow, pow_one, pow_one]; field_simp

theorem Wn_zero (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (u : K) : Wn q u 0 = 0 := by
  unfold Wn
  simp [thetaOdd, GateAKernels.ThetaDuplication.theta_neg_one q hq0 hq]

/-- Odd recurrence for `W` from the elliptic-net relation. -/
theorem Wn_odd (T : TateInputs q) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {u : K} (hu : u ∈ generic q)
    (m : ℕ) : Wn q u (2 * (m + 2) + 1) =
      Wn q u (m + 4) * Wn q u (m + 2) ^ 3 - Wn q u (m + 1) * Wn q u (m + 3) ^ 3 := by
  have hrec := ellnet_pow T hq0 hq hu (i := m + 3) (j := m + 2) (by omega) (by omega)
  rw [show m + 3 + (m + 2) = 2 * (m + 2) + 1 by ring, show m + 3 - (m + 2) = 1 by omega,
    show m + 3 + 1 = m + 4 by ring, show m + 3 - 1 = m + 2 by omega,
    show m + 2 + 1 = m + 3 by ring, show m + 2 - 1 = m + 1 by omega, pow_one] at hrec
  have h1 := Wn_one hq (generic_H_ne_zero hq0 hq hu (k := 1) le_rfl)
  rw [pow_one] at h1
  have key : Wn q u (2 * (m + 2) + 1) * Wn q u 1 ^ 3 =
      Wn q u (m + 4) * Wn q u (m + 2) ^ 3 - Wn q u (m + 1) * Wn q u (m + 3) ^ 3 := by
    unfold Wn
    simp only [one_pow, pow_one]
    generalize euler q ^ 3 / thetaOdd q u = γ
    generalize euler q ^ 3 = κ
    calc γ ^ ((2 * (m + 2) + 1) ^ 2) * thetaOdd q (u ^ (2 * (m + 2) + 1)) / κ *
          (γ * thetaOdd q u / κ) ^ 3
        = γ ^ ((2 * (m + 2) + 1) ^ 2 + 3) *
            (thetaOdd q (u ^ (2 * (m + 2) + 1)) * thetaOdd q u * thetaOdd q u ^ 2) / κ ^ 4 := by
          ring
      _ = γ ^ ((2 * (m + 2) + 1) ^ 2 + 3) *
            (thetaOdd q (u ^ (m + 4)) * thetaOdd q (u ^ (m + 2)) * thetaOdd q (u ^ (m + 2)) ^ 2 -
              thetaOdd q (u ^ (m + 3)) * thetaOdd q (u ^ (m + 1)) *
                thetaOdd q (u ^ (m + 3)) ^ 2) / κ ^ 4 := by rw [hrec]
      _ = _ := by ring
  rwa [h1, one_pow, mul_one] at key

/-- Even recurrence for `W` (multiplied by `W_2`) from the elliptic-net relation. -/
theorem Wn_even (T : TateInputs q) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {u : K} (hu : u ∈ generic q)
    (m : ℕ) : Wn q u (2 * (m + 3)) * Wn q u 2 =
      Wn q u (m + 2) ^ 2 * Wn q u (m + 3) * Wn q u (m + 5) -
        Wn q u (m + 1) * Wn q u (m + 3) * Wn q u (m + 4) ^ 2 := by
  have hrec := ellnet_pow T hq0 hq hu (i := m + 4) (j := m + 2) (by omega) (by omega)
  rw [show m + 4 + (m + 2) = 2 * (m + 3) by ring, show m + 4 - (m + 2) = 2 by omega,
    show m + 4 + 1 = m + 5 by ring, show m + 4 - 1 = m + 3 by omega,
    show m + 2 + 1 = m + 3 by ring, show m + 2 - 1 = m + 1 by omega] at hrec
  have h1 := Wn_one hq (generic_H_ne_zero hq0 hq hu (k := 1) le_rfl)
  rw [pow_one] at h1
  have key : Wn q u (2 * (m + 3)) * Wn q u 2 * Wn q u 1 ^ 2 =
      Wn q u (m + 2) ^ 2 * Wn q u (m + 3) * Wn q u (m + 5) -
        Wn q u (m + 1) * Wn q u (m + 3) * Wn q u (m + 4) ^ 2 := by
    unfold Wn
    simp only [one_pow, pow_one]
    generalize euler q ^ 3 / thetaOdd q u = γ
    generalize euler q ^ 3 = κ
    calc γ ^ ((2 * (m + 3)) ^ 2) * thetaOdd q (u ^ (2 * (m + 3))) / κ *
          (γ ^ (2 ^ 2) * thetaOdd q (u ^ 2) / κ) * (γ * thetaOdd q u / κ) ^ 2
        = γ ^ ((2 * (m + 3)) ^ 2 + 6) *
            (thetaOdd q (u ^ (2 * (m + 3))) * thetaOdd q (u ^ 2) * thetaOdd q u ^ 2) / κ ^ 4 := by
          ring
      _ = γ ^ ((2 * (m + 3)) ^ 2 + 6) *
            (thetaOdd q (u ^ (m + 5)) * thetaOdd q (u ^ (m + 3)) * thetaOdd q (u ^ (m + 2)) ^ 2 -
              thetaOdd q (u ^ (m + 3)) * thetaOdd q (u ^ (m + 1)) *
                thetaOdd q (u ^ (m + 4)) ^ 2) / κ ^ 4 := by rw [hrec]
      _ = _ := by ring
  rwa [h1, one_pow, mul_one] at key

theorem Wn_two_ne_zero (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {u : K} (hu : u ∈ generic q) :
    Wn q u 2 ≠ 0 := by
  have hC : euler q ≠ 0 := euler_ne_zero q hq
  have h1 := generic_H_ne_zero hq0 hq hu (k := 1) le_rfl
  have h2 := generic_H_ne_zero hq0 hq hu (k := 2) (by norm_num)
  rw [pow_one] at h1
  unfold Wn
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (div_ne_zero (pow_ne_zero _ hC) h1)) h2)
    (pow_ne_zero _ hC)

/-- **Step 3 (uniqueness from the initial terms `1, 2, 3, 4`).**  On the generic domain the
normalized sequence `W` is the normalized elliptic divisibility sequence with `W₁ = 1` and initial
terms `W₂, W₃, W₄`. -/
theorem Wn_eq_normEDS (T : TateInputs q) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {u : K}
    (hu : u ∈ generic q) (n : ℕ) :
    Wn q u n = normEDS (Wn q u 2) (Wn q u 3) (Wn q u 4 / Wn q u 2) n := by
  have h2 := Wn_two_ne_zero hq0 hq hu
  set b := Wn q u 2
  set c := Wn q u 3
  set d := Wn q u 4 / Wn q u 2
  induction n using normEDSRec with
  | zero => simp [Wn_zero hq0 hq]
  | one =>
    rw [Nat.cast_one, normEDS_one]
    have := Wn_one hq (generic_H_ne_zero hq0 hq hu (k := 1) le_rfl)
    simpa using this
  | two => rw [Nat.cast_ofNat, normEDS_two]
  | three => rw [Nat.cast_ofNat, normEDS_three]
  | four => rw [Nat.cast_ofNat, normEDS_four, div_mul_cancel₀ _ h2]
  | even m ih1 ih2 ih3 ih4 ih5 =>
    have hE := normEDS_even b c d ((m + 3 : ℕ) : ℤ)
    rw [show 2 * ((m + 3 : ℕ) : ℤ) = ((2 * (m + 3) : ℕ) : ℤ) by push_cast; ring,
      show ((m + 3 : ℕ) : ℤ) - 1 = ((m + 2 : ℕ) : ℤ) by push_cast; ring,
      show ((m + 3 : ℕ) : ℤ) + 2 = ((m + 5 : ℕ) : ℤ) by push_cast; ring,
      show ((m + 3 : ℕ) : ℤ) - 2 = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
      show ((m + 3 : ℕ) : ℤ) + 1 = ((m + 4 : ℕ) : ℤ) by push_cast; ring] at hE
    apply mul_right_cancel₀ h2
    rw [hE, Wn_even T hq0 hq hu m, ih1, ih2, ih3, ih4, ih5]
  | odd m ih1 ih2 ih3 ih4 =>
    have hO := normEDS_odd b c d ((m + 2 : ℕ) : ℤ)
    rw [show 2 * ((m + 2 : ℕ) : ℤ) + 1 = ((2 * (m + 2) + 1 : ℕ) : ℤ) by push_cast; ring,
      show ((m + 2 : ℕ) : ℤ) + 2 = ((m + 4 : ℕ) : ℤ) by push_cast; ring,
      show ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
      show ((m + 2 : ℕ) : ℤ) + 1 = ((m + 3 : ℕ) : ℤ) by push_cast; ring] at hO
    rw [hO, Wn_odd T hq0 hq hu m, ih1, ih2, ih3, ih4]

/-! ### Identification of the initial terms with the standard algebraic `ψ₂, ψ₃, ψ₄` -/

theorem Wn_eq_div (hq : ‖q‖ < 1) {u : K} (hH : thetaOdd q u ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    Wn q u n = euler q ^ (3 * (n ^ 2 - 1)) * thetaOdd q (u ^ n) / thetaOdd q u ^ (n ^ 2) :=
  eq_div_of_mul_eq (pow_ne_zero _ hH) (Wn_mul hq hH hn)

/-- `W₂ = -ψ₂(P_u)` (from the proved multiplied `ψ₂` identity; no `ψ₂ ≠ 0`). -/
theorem Wn_two_eq (T : TateInputs q) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {u : K} (hu0 : u ≠ 0)
    (hu : ∀ m : ℤ, q ^ m * u ^ 2 ≠ 1) : Wn q u 2 = -(2 * Yq q (u ^ 2) + Xq q (u ^ 2)) := by
  have hH := thetaOdd_ne_zero q u hq0 hq hu0 hu
  have h := psi2_H_identity q u hq0 hq T.difference hu0 hu
  rw [Wn_eq_div hq hH (by norm_num), show 3 * (2 ^ 2 - 1) = 9 by norm_num, h]
  field_simp
  ring

/-- `W₃ = ψ₃(P_u)`: the proved `W3_formula` combined with Step 1. -/
theorem Wn_three_eq (T : TateInputs q) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {u : K} (hu0 : u ≠ 0)
    (hu2 : ∀ m : ℤ, q ^ m * u ^ 2 ≠ 1) (hu4 : ∀ m : ℤ, q ^ m * (u ^ 2) ^ 2 ≠ 1) :
    Wn q u 3 = (tateCurve q).Ψ₃.eval (Xq q (u ^ 2)) := by
  have hH := thetaOdd_ne_zero q u hq0 hq hu0 hu2
  have h := W3_formula q u hq0 hq T.difference hu0 hu2 hu4
  have h3 := tate_psi3 T (pow_ne_zero 2 hu0) hu2 hu4
  rw [show (u ^ 2) ^ 2 = u ^ 4 by ring] at h3
  rw [Wn_eq_div hq hH (by norm_num), show 3 * (3 ^ 2 - 1) = 24 by norm_num, h, h3]
  field_simp
  ring

/-- Step 2, algebraic part: `W₄(u) = W₂(u²) W₂(u)⁴`. -/
theorem Wn_four_eq_mul (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {u : K} (hu : u ∈ generic q) :
    Wn q u 4 = Wn q (u ^ 2) 2 * Wn q u 2 ^ 4 := by
  have h1 := generic_H_ne_zero hq0 hq hu (k := 1) le_rfl
  have h2 := generic_H_ne_zero hq0 hq hu (k := 2) (by norm_num)
  rw [pow_one] at h1
  rw [Wn_eq_div hq h1 (by norm_num), Wn_eq_div hq h2 (by norm_num),
    Wn_eq_div hq h1 (by norm_num), ← pow_mul]
  norm_num
  field_simp

/-- `W₄ = -ψ₄(P_u) = -preΨ₄(x) ψ₂(P_u)` (Step 2: from `W₄ = W₂(u²) W₂(u)⁴`, the proved
`ψ₂` identity at `u` and `u²`, and the standard doubling identity `tate_psi4`). -/
theorem Wn_four_eq (T : TateInputs q) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {u : K}
    (hu : u ∈ generic q) :
    Wn q u 4 = -((2 * Yq q (u ^ 2) + Xq q (u ^ 2)) *
      (tateCurve q).preΨ₄.eval (Xq q (u ^ 2))) := by
  have hu0 := hu.1
  have hu2 : ∀ m : ℤ, q ^ m * u ^ 2 ≠ 1 := by simpa using generic_pow hu (k := 1) le_rfl
  have hu4 := generic_pow hu (k := 2) (by norm_num)
  have hH := thetaOdd_ne_zero q u hq0 hq hu0 hu2
  have ha := psi2_H_identity q (u ^ 2) hq0 hq T.difference (pow_ne_zero 2 hu0) hu4
  have hb := psi2_H_identity q u hq0 hq T.difference hu0 hu2
  have hc := tate_psi4 T (pow_ne_zero 2 hu0) hu2 hu4
  rw [← pow_mul] at ha hc
  rw [Wn_eq_div hq hH (by norm_num), show 3 * (4 ^ 2 - 1) = 45 by norm_num]
  rw [div_eq_iff (pow_ne_zero _ hH)]
  set a := euler q ^ 9 * thetaOdd q (u ^ 2)
  set b := -(2 * Yq q (u ^ 2) + Xq q (u ^ 2)) * thetaOdd q u ^ 4
  linear_combination euler q ^ 36 * ha -
    (2 * Yq q (u ^ (2 * 2)) + Xq q (u ^ (2 * 2))) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) * hb -
    thetaOdd q u ^ 16 * hc

theorem Wn_four_div (T : TateInputs q) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {u : K}
    (hu : u ∈ generic q) :
    Wn q u 4 / Wn q u 2 = (tateCurve q).preΨ₄.eval (Xq q (u ^ 2)) := by
  have hu2 : ∀ m : ℤ, q ^ m * u ^ 2 ≠ 1 := by simpa using generic_pow hu (k := 1) le_rfl
  have h2 := Wn_two_ne_zero hq0 hq hu
  rw [Wn_two_eq T hq0 hq hu.1 hu2] at h2 ⊢
  rw [Wn_four_eq T hq0 hq hu, neg_div_neg_eq, mul_div_cancel_left₀ _ (neg_ne_zero.mp h2)]

omit [IsUltrametricDist K] [CompleteSpace K] in
/-- The literal standard `ψₙ` of the Tate model, evaluated at a point, is the normalized EDS with
initial data `ψ₂(x, y) = 2y + x`, `Ψ₃(x)`, `preΨ₄(x)`. -/
theorem tate_psi_eval (x y : K) (n : ℤ) :
    ((tateCurve q).ψ n).evalEval x y =
      normEDS (2 * y + x) ((tateCurve q).Ψ₃.eval x) ((tateCurve q).preΨ₄.eval x) n := by
  have h := map_normEDS (tateCurve q).ψ₂ (C (tateCurve q).Ψ₃) (C (tateCurve q).preΨ₄)
    (evalEvalRingHom x y) n
  simp only [coe_evalEvalRingHom, evalEval_C] at h
  rw [WeierstrassCurve.ψ, h, WeierstrassCurve.ψ₂, WeierstrassCurve.Affine.evalEval_polynomialY]
  simp [tateCurve]

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem normEDS_neg_odd (b c d : K) {n : ℤ} (hn : Odd n) :
    normEDS (-b) c d n = normEDS b c d n := by
  simp only [normEDS, show (-b) ^ 4 = b ^ 4 by ring, if_neg (Int.not_even_iff_odd.mpr hn)]

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem normEDS_neg_even (b c d : K) {n : ℤ} (hn : Even n) :
    normEDS (-b) c d n = -normEDS b c d n := by
  simp only [normEDS, show (-b) ^ 4 = b ^ 4 by ring, if_pos hn]
  ring

/-- On the generic domain, `W_n = normEDS(-ψ₂, ψ₃, preΨ₄)(n)` for every `n`. -/
theorem Wn_eq_normEDS_psi (T : TateInputs q) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {u : K}
    (hu : u ∈ generic q) (n : ℕ) :
    Wn q u n = normEDS (-(2 * Yq q (u ^ 2) + Xq q (u ^ 2)))
      ((tateCurve q).Ψ₃.eval (Xq q (u ^ 2))) ((tateCurve q).preΨ₄.eval (Xq q (u ^ 2))) n := by
  have hu2 : ∀ m : ℤ, q ^ m * u ^ 2 ≠ 1 := by simpa using generic_pow hu (k := 1) le_rfl
  have hu4 := generic_pow hu (k := 2) (by norm_num)
  rw [Wn_eq_normEDS T hq0 hq hu n, Wn_four_div T hq0 hq hu, Wn_two_eq T hq0 hq hu.1 hu2,
    Wn_three_eq T hq0 hq hu.1 hu2 hu4]

/-- **Generic odd multiplication** (`u` in the generic domain). -/
theorem mult_generic_odd (T : TateInputs q) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {u : K}
    (hu : u ∈ generic q) {n : ℕ} (hn : Odd n) :
    euler q ^ (3 * (n ^ 2 - 1)) * thetaOdd q (u ^ n) =
      ((tateCurve q).ψ n).evalEval (Xq q (u ^ 2)) (Yq q (u ^ 2)) * thetaOdd q u ^ (n ^ 2) := by
  have hH := generic_H_ne_zero hq0 hq hu (k := 1) le_rfl
  rw [pow_one] at hH
  rw [← Wn_mul hq hH hn.pos, Wn_eq_normEDS_psi T hq0 hq hu n, tate_psi_eval,
    normEDS_neg_odd _ _ _ (by exact_mod_cast hn.natCast)]

/-- **Generic even multiplication, sign kept**: `C_q^(3(n²-1)) H_q(uⁿ) = -ψ_n(P_u) H_q(u)^(n²)`
for even `n ≥ 2` (`W_2 = -ψ_2`, `W_4 = -ψ_4`, i.e. `W_n = ψ_n(-P_u)`). -/
theorem mult_generic_even (T : TateInputs q) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {u : K}
    (hu : u ∈ generic q) {n : ℕ} (hn : Even n) (hn1 : 1 ≤ n) :
    euler q ^ (3 * (n ^ 2 - 1)) * thetaOdd q (u ^ n) =
      -((tateCurve q).ψ n).evalEval (Xq q (u ^ 2)) (Yq q (u ^ 2)) * thetaOdd q u ^ (n ^ 2) := by
  have hH := generic_H_ne_zero hq0 hq hu (k := 1) le_rfl
  rw [pow_one] at hH
  rw [← Wn_mul hq hH hn1, Wn_eq_normEDS_psi T hq0 hq hu n, tate_psi_eval,
    normEDS_neg_even _ _ _ (by exact_mod_cast hn.natCast)]

/-! ### Step 4: density / continuity extension of the multiplied identity -/

omit [IsUltrametricDist K] [CompleteSpace K] in
variable (q) in
/-- The non-generic set is countable: it lies in `{0} ∪ ⋃_{k,m} {v | q^m v^(2(k+1)) = 1}`, and each
equation `v^(2(k+1)) = q^(-m)` has finitely many roots. -/
theorem generic_compl_countable : (generic q)ᶜ.Countable := by
  classical
  have hsub : (generic q)ᶜ ⊆ {0} ∪ ⋃ k : ℕ, ⋃ m : ℤ,
      ((Polynomial.nthRoots (2 * (k + 1)) (q ^ m)⁻¹).toFinset : Set K) := by
    intro v hv
    simp only [generic, Set.mem_compl_iff, Set.mem_setOf_eq, not_and_or, not_not,
      not_forall] at hv
    rcases hv with hv | ⟨k, m, hkm⟩
    · exact Or.inl hv
    · refine Or.inr (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨m, ?_⟩⟩)
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots (by omega)]
      exact eq_inv_of_mul_eq_one_right hkm
  refine Set.Countable.mono hsub (Set.Countable.union (Set.countable_singleton 0) ?_)
  exact Set.countable_iUnion fun k => Set.countable_iUnion fun m => (Finset.finite_toSet _).countable

omit [IsUltrametricDist K] in
variable (q) in
theorem generic_dense : Dense (generic q) := by
  simpa using (generic_compl_countable q).dense_compl K

theorem continuousAt_thetaOdd (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {w : K} (hw : w ≠ 0) :
    ContinuousAt (thetaOdd q) w := by
  unfold thetaOdd
  have h1 : ContinuousAt (theta q) (-w ^ 2) :=
    continuousAt_theta q (-w ^ 2) hq0 hq (neg_ne_zero.mpr (pow_ne_zero 2 hw))
  have h2 : ContinuousAt (fun v : K => -v ^ 2) w := by fun_prop
  exact continuousAt_id.mul (h1.comp (f := fun v : K => -v ^ 2) h2)

/-- **FINAL THEOREM (odd division multiplication on the Tate curve).**  For every odd `n ≥ 1` and
every `u` with `u² ∉ q^ℤ`:
`C_q^(3(n²-1)) H_q(uⁿ) = ψ_n(X_q(u²), Y_q(u²)) H_q(u)^(n²)`,
with `ψ_n` Mathlib's literal standard division polynomial of the Tate model
`y² + xy = x³ + a₄(q) x + a₆(q)`.  No genericity, non-torsion or `ψ₂ ≠ 0` hypothesis. -/
theorem odd_multiplication (T : TateInputs q) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {u : K}
    (hu : ∀ m : ℤ, q ^ m * u ^ 2 ≠ 1) {n : ℕ} (hn : Odd n) :
    euler q ^ (3 * (n ^ 2 - 1)) * thetaOdd q (u ^ n) =
      ((tateCurve q).ψ n).evalEval (Xq q (u ^ 2)) (Yq q (u ^ 2)) * thetaOdd q u ^ (n ^ 2) := by
  have hn0 : n ≠ 0 := hn.pos.ne'
  have hnZ : Odd (n : ℤ) := by exact_mod_cast hn.natCast
  by_cases hu0 : u = 0
  · subst hu0
    simp [thetaOdd, hn0]
  -- reduce `ψ_n` to the univariate `preΨ_n(x)` on the curve
  rw [psi_odd_eval_on_curve (tateCurve q) (tateCurve_eqn T (pow_ne_zero 2 hu0) hu) hnZ]
  set f : K → K := fun v => euler q ^ (3 * (n ^ 2 - 1)) * thetaOdd q (v ^ n) -
    ((tateCurve q).preΨ n).eval (Xq q (v ^ 2)) * thetaOdd q v ^ (n ^ 2) with hf
  suffices hfu : f u = 0 by rw [hf] at hfu; exact sub_eq_zero.mp hfu
  have hzero : ∀ v ∈ generic q, f v = 0 := by
    intro v hv
    have hv2 : ∀ m : ℤ, q ^ m * v ^ 2 ≠ 1 := by simpa using generic_pow hv (k := 1) le_rfl
    have h := mult_generic_odd T hq0 hq hv hn
    rw [psi_odd_eval_on_curve (tateCurve q) (tateCurve_eqn T (pow_ne_zero 2 hv.1) hv2) hnZ] at h
    simp only [hf, h, sub_self]
  have hcont : ContinuousAt f u := by
    have hX : ContinuousAt (fun v : K => Xq q (v ^ 2)) u :=
      (hasDerivAt_Xq q (u ^ 2) hq0 hq (pow_ne_zero 2 hu0) hu).continuousAt.comp
        (f := fun v : K => v ^ 2) (by fun_prop)
    have hP : ContinuousAt (fun v : K => ((tateCurve q).preΨ n).eval (Xq q (v ^ 2))) u :=
      ((tateCurve q).preΨ n).continuous.continuousAt.comp (f := fun v : K => Xq q (v ^ 2)) hX
    have hHn : ContinuousAt (fun v : K => thetaOdd q (v ^ n)) u :=
      (continuousAt_thetaOdd hq0 hq (pow_ne_zero n hu0)).comp (f := fun v : K => v ^ n)
        (by fun_prop)
    have hH : ContinuousAt (thetaOdd q) u := continuousAt_thetaOdd hq0 hq hu0
    exact (continuousAt_const.mul hHn).sub (hP.mul (hH.pow _))
  by_contra hne
  obtain ⟨v, hvG, hv⟩ := (generic_dense q).inter_nhds_nonempty (hcont.eventually_ne hne)
  exact hv (hzero v hvG)

/-! ### Special cases contained in the final theorem -/

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem zpow_mul_eq_one_of_norm_one (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {w : K} (hw : ‖w‖ = 1)
    {m : ℤ} (h : q ^ m * w = 1) : m = 0 := by
  have hn : ‖q‖ ^ m = ‖q‖ ^ (0 : ℤ) := by
    have h' := congrArg norm h
    rwa [norm_mul, hw, mul_one, norm_one, norm_zpow, ← zpow_zero ‖q‖] at h'
  exact zpow_right_injective₀ (norm_pos_iff.mpr hq0) hq.ne hn

/-- Norm-one case: `‖u‖ = 1`, `u² ≠ 1`. -/
theorem odd_multiplication_norm_one (T : TateInputs q) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {u : K}
    (hu1 : ‖u‖ = 1) (hu2 : u ^ 2 ≠ 1) {n : ℕ} (hn : Odd n) :
    euler q ^ (3 * (n ^ 2 - 1)) * thetaOdd q (u ^ n) =
      ((tateCurve q).ψ n).evalEval (Xq q (u ^ 2)) (Yq q (u ^ 2)) * thetaOdd q u ^ (n ^ 2) := by
  refine odd_multiplication T hq0 hq (fun m hm => ?_) hn
  have hw : ‖u ^ 2‖ = 1 := by rw [norm_pow, hu1, one_pow]
  have := zpow_mul_eq_one_of_norm_one hq0 hq hw hm
  subst this
  rw [zpow_zero, one_mul] at hm
  exact hu2 hm

/-- `n`-torsion case: if `u² ∉ q^ℤ` but `u^(2n) ∈ q^ℤ` (i.e. `n P_u = 0`), the final theorem forces
`ψ_n(P_u) = 0`. -/
theorem odd_psi_eq_zero_of_torsion (T : TateInputs q) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {u : K}
    (hu0 : u ≠ 0) (hu : ∀ m : ℤ, q ^ m * u ^ 2 ≠ 1) {n : ℕ} (hn : Odd n)
    (htor : ∃ m : ℤ, q ^ m * u ^ (2 * n) = 1) :
    ((tateCurve q).ψ n).evalEval (Xq q (u ^ 2)) (Yq q (u ^ 2)) = 0 := by
  have h := odd_multiplication T hq0 hq hu hn
  have hH := thetaOdd_ne_zero q u hq0 hq hu0 hu
  have hHn : thetaOdd q (u ^ n) = 0 := by
    obtain ⟨m, hm⟩ := htor
    unfold thetaOdd
    refine mul_eq_zero_of_right _ ?_
    refine (GateAKernels.ThetaDuplication.theta_eq_zero_iff q _ hq0 hq
      (neg_ne_zero.mpr (pow_ne_zero 2 (pow_ne_zero n hu0)))).mpr ⟨-m, ?_⟩
    rw [neg_inj, zpow_neg, ← pow_mul, mul_comm n 2]
    exact eq_inv_of_mul_eq_one_right hm
  rw [hHn, mul_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_right (pow_ne_zero _ hH)

/-- The original nonzero 2-torsion common-zero point `u² = -1`: there `ψ₂(P_u) = 2Y + X = 0`
(so no `ψ₂ ≠ 0` hypothesis could have been used), and the odd multiplication theorem holds. -/
theorem odd_multiplication_two_torsion [CharZero K] (T : TateInputs q) (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) {u : K} (hu : u ^ 2 = -1) :
    2 * Yq q (u ^ 2) + Xq q (u ^ 2) = 0 ∧
      ∀ n : ℕ, Odd n → euler q ^ (3 * (n ^ 2 - 1)) * thetaOdd q (u ^ n) =
        ((tateCurve q).ψ n).evalEval (Xq q (u ^ 2)) (Yq q (u ^ 2)) * thetaOdd q u ^ (n ^ 2) := by
  have hu0 : u ≠ 0 := by rintro rfl; norm_num at hu
  have hgen : ∀ m : ℤ, q ^ m * u ^ 2 ≠ 1 := by
    intro m hm
    have hw : ‖u ^ 2‖ = 1 := by rw [hu, norm_neg, norm_one]
    have := zpow_mul_eq_one_of_norm_one hq0 hq hw hm
    subst this
    rw [zpow_zero, one_mul, hu] at hm
    have : (2 : K) = 0 := by linear_combination -hm
    exact two_ne_zero this
  refine ⟨?_, fun n hn => odd_multiplication T hq0 hq hgen hn⟩
  have h := psi2_H_identity q u hq0 hq T.difference hu0 hgen
  have hH := thetaOdd_ne_zero q u hq0 hq hu0 hgen
  have hz : thetaOdd q (u ^ 2) = 0 := by
    rw [hu, thetaOdd, GateAKernels.Task1.theta, show -(-1 : K) ^ 2 = -1 by norm_num]
    have := GateAKernels.ThetaDuplication.theta_neg_one q hq0 hq
    rw [GateAKernels.Task1.theta] at this
    rw [this, mul_zero]
  rw [hz, mul_zero, neg_mul, zero_eq_neg] at h
  exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hH)

/-! ### The original chart consumer (no `r = z`, no `P(x_j) = P_j`, residual factors kept) -/

/-- **Original consumer.**  `r^(2ℓ) = z^(2ℓ) = q`, `τ² = -1`, `ℓ` odd, `v_j = τ^ℓ z^j`,
`x_j = v_j / r^j`, `P_j = P(v_j²) = (X_q(v_j²), Y_q(v_j²))`.  The multiplication identity at `v_j`
is now PROVED (not a hypothesis), and the chart value keeps every factor:
`C_q^(3(ℓ²-1)) H_q(x_j^ℓ) = (-1)^j p^(-j²) (v_j^ℓ)^(2j) ψ_ℓ(P_j) H_q(v_j)^(ℓ²)
                         = p^(j²) ψ_ℓ(P_j) H_q(v_j)^(ℓ²)`, `p = r^ℓ`. -/
theorem chart_value_odd_multiplication [CharZero K] (T : TateInputs q) (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) (r z τ : K) (ℓ j : ℕ) (hℓ : Odd ℓ) (hτ : τ ^ 2 = -1)
    (hr : r ^ (2 * ℓ) = q) (hz : z ^ (2 * ℓ) = q) :
    euler q ^ (3 * (ℓ ^ 2 - 1)) * thetaOdd q ((τ ^ ℓ * z ^ j) ^ ℓ) =
        ((tateCurve q).ψ ℓ).evalEval (Xq q ((τ ^ ℓ * z ^ j) ^ 2)) (Yq q ((τ ^ ℓ * z ^ j) ^ 2)) *
          thetaOdd q (τ ^ ℓ * z ^ j) ^ (ℓ ^ 2) ∧
      euler q ^ (3 * (ℓ ^ 2 - 1)) * thetaOdd q ((τ ^ ℓ * z ^ j / r ^ j) ^ ℓ) =
        (-1) ^ j * ((r ^ ℓ) ^ (j ^ 2))⁻¹ * ((τ ^ ℓ * z ^ j) ^ ℓ) ^ (2 * j) *
          (((tateCurve q).ψ ℓ).evalEval (Xq q ((τ ^ ℓ * z ^ j) ^ 2))
            (Yq q ((τ ^ ℓ * z ^ j) ^ 2)) * thetaOdd q (τ ^ ℓ * z ^ j) ^ (ℓ ^ 2)) ∧
      euler q ^ (3 * (ℓ ^ 2 - 1)) * thetaOdd q ((τ ^ ℓ * z ^ j / r ^ j) ^ ℓ) =
        (r ^ ℓ) ^ (j ^ 2) *
          (((tateCurve q).ψ ℓ).evalEval (Xq q ((τ ^ ℓ * z ^ j) ^ 2))
            (Yq q ((τ ^ ℓ * z ^ j) ^ 2)) * thetaOdd q (τ ^ ℓ * z ^ j) ^ (ℓ ^ 2)) := by
  have hℓ0 : 2 * ℓ ≠ 0 := by have := hℓ.pos; omega
  have hr0 : r ≠ 0 := by rintro rfl; rw [zero_pow hℓ0] at hr; exact hq0 hr.symm
  have hz0 : z ≠ 0 := by rintro rfl; rw [zero_pow hℓ0] at hz; exact hq0 hz.symm
  have hz1 : ‖z‖ < 1 := by
    have : ‖z‖ ^ (2 * ℓ) < 1 := by rw [← norm_pow, hz]; exact hq
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg z) hℓ0).mp this
  have hgen : ∀ m : ℤ, q ^ m * (τ ^ ℓ * z ^ j) ^ 2 ≠ 1 := by
    intro m hm
    apply chart_point_affine q z τ ℓ j hℓ two_ne_zero hz0 hz1 hτ hz (-m)
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_right hm
  have hMult := odd_multiplication T hq0 hq hgen hℓ
  exact ⟨hMult, chart_value_of_multiplication q r z τ _ ℓ j hℓ hr0 hz0 hτ hr hz hMult⟩

/-- **Tau-frame corrected original consumer**, with the separately derived frame correction
`(-1)^j R = q^j z^(-ℓ j²)` kept as its explicit input `hcorr` (it is not a multiplication premise):
the residual `q^j` and the half-period sign `ε^j`, `ε = r^ℓ/z^ℓ`, are kept. -/
theorem chart_value_odd_multiplication_tau [CharZero K] (T : TateInputs q) (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) (r z τ R : K) (ℓ j : ℕ) (hℓ : Odd ℓ) (hτ : τ ^ 2 = -1)
    (hr : r ^ (2 * ℓ) = q) (hz : z ^ (2 * ℓ) = q)
    (hcorr : (-1) ^ j * R = q ^ j * ((z ^ ℓ) ^ (j ^ 2))⁻¹) :
    (-1) ^ j * R * (euler q ^ (3 * (ℓ ^ 2 - 1)) * thetaOdd q ((τ ^ ℓ * z ^ j / r ^ j) ^ ℓ)) =
        q ^ j * (r ^ ℓ / z ^ ℓ) ^ (j ^ 2) *
          ((tateCurve q).ψ ℓ).evalEval (Xq q ((τ ^ ℓ * z ^ j) ^ 2))
            (Yq q ((τ ^ ℓ * z ^ j) ^ 2)) * thetaOdd q (τ ^ ℓ * z ^ j) ^ (ℓ ^ 2) ∧
      (r ^ ℓ / z ^ ℓ) ^ (j ^ 2) = (r ^ ℓ / z ^ ℓ) ^ j := by
  have hℓ0 : 2 * ℓ ≠ 0 := by have := hℓ.pos; omega
  have hr0 : r ≠ 0 := by rintro rfl; rw [zero_pow hℓ0] at hr; exact hq0 hr.symm
  have hz0 : z ≠ 0 := by rintro rfl; rw [zero_pow hℓ0] at hz; exact hq0 hz.symm
  have hMult := (chart_value_odd_multiplication T hq0 hq r z τ ℓ j hℓ hτ hr hz).1
  exact chart_value_tau_corrected q r z τ _ R ℓ j hℓ hr0 hz0 hτ hr hz hMult hcorr

end Tate

end GateAKernels.Round2.OddDivisionFinish
