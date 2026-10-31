module

public import RequestProject.Faltings.Elliptic.PortJacobiQBinomial
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.SpecificLimits.Normed

/-! **Port log (E lane, M20a).** Ported from `origin/jorgenson/branch` commit
`8d3760cf7fdd46379347272ee126de1cbab99e35`, file `RequestProject/Jorgenson/ForwardJacobiTripleProduct.lean`.
Changes: namespace `ArithCoh.Jorgenson.ForwardJacobi` ↦ `ArithCoh.Faltings.Elliptic.JacobiPort`,
import paths renamed accordingly.
Proofs are otherwise byte-identical. -/

/-!
# The Jacobi triple product

For Im τ > 0 and every z ∈ ℂ, with q = e^{πiτ} and w = e^{2πiz},

  θ(z,τ) = ∑_{n∈ℤ} q^{n²} w^n
         = ∏_{m≥1} (1 - q^{2m}) · ∏_{m≥0} (1 + q^{2m+1} w)(1 + q^{2m+1} w⁻¹),

where θ is Mathlib's `jacobiTheta₂ z τ`. The proof is the classical one:

* Rothe's q-binomial identity with x = q², t = q^{1-2N} w gives the finite form
    ∏_{m<N} (1 + q^{2m+1} w)(1 + q^{2m+1} w⁻¹) = ∑_{k ≤ 2N} [2N,k]_{q²} q^{(k-N)²} w^{k-N};
* [2N, N+n]_{q²} → 1/(q²;q²)_∞ for each fixed n, by the closed form;
* Tannery's theorem with the uniform bound [a+b,a]_{|q|²} ≤ exp(2y/(1-y)²).
-/

@[expose] public noncomputable section

open Complex Finset Filter Topology Real

namespace ArithCoh.Faltings.Elliptic.JacobiPort

/-- x = e^{2πiτ}. -/
def jtpX (τ : ℂ) : ℂ := cexp (2 * π * I * τ)

/-- The m-th triple-product factor (1 + q^{2m+1}w)(1 + q^{2m+1}w⁻¹). -/
def jtpFactor (z τ : ℂ) (m : ℕ) : ℂ :=
  (1 + cexp (π * I * τ * (2 * m + 1) + 2 * π * I * z)) *
    (1 + cexp (π * I * τ * (2 * m + 1) - 2 * π * I * z))

/-- The Euler product (x;x)_∞ = ∏ (1 - x^{n+1}). -/
def jtpEuler (τ : ℂ) : ℂ := ∏' n : ℕ, (1 - jtpX τ ^ (n + 1))

theorem norm_jtpX (τ : ℂ) : ‖jtpX τ‖ = Real.exp (-2 * π * τ.im) := by
  unfold jtpX
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem norm_jtpX_lt_one {τ : ℂ} (hτ : 0 < τ.im) : ‖jtpX τ‖ < 1 := by
  rw [norm_jtpX, Real.exp_lt_one_iff]
  have := Real.pi_pos
  nlinarith

theorem sum_range_odd (N : ℕ) : ∑ m ∈ range N, (2 * (m : ℂ) + 1) = (N : ℂ) ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih]; push_cast; ring

/-! ### The finite triple product -/

theorem jtp_finite (z τ : ℂ) (N : ℕ) :
    ∏ m ∈ range N, jtpFactor z τ m =
      ∑ k ∈ range (2 * N + 1),
        qBinom (jtpX τ) (2 * N) k * jacobiTheta₂_term ((k : ℤ) - N) z τ := by
  set x := jtpX τ with hx
  set t : ℂ := cexp (π * I * τ * (1 - 2 * N) + 2 * π * I * z) with ht
  have hR := qBinom_rothe x (2 * N) t
  -- the product side
  have hxi : ∀ i : ℕ, 1 + x ^ i * t =
      1 + cexp (π * I * τ * (2 * i + 1 - 2 * N) + 2 * π * I * z) := by
    intro i
    rw [hx, ht, jtpX, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 2
    ring
  have hsplit : ∏ i ∈ range (2 * N), (1 + x ^ i * t) =
      (∏ i ∈ range N, (1 + x ^ i * t)) * ∏ m ∈ range N, (1 + x ^ (N + m) * t) := by
    rw [two_mul, prod_range_add]
  have hupper : ∏ m ∈ range N, (1 + x ^ (N + m) * t) =
      ∏ m ∈ range N, (1 + cexp (π * I * τ * (2 * m + 1) + 2 * π * I * z)) := by
    refine prod_congr rfl (fun m _ => ?_)
    rw [hxi]
    congr 3
    push_cast
    ring
  have hlower : ∏ i ∈ range N, (1 + x ^ i * t) =
      cexp (-(π * I * τ * N ^ 2) + 2 * π * I * z * N) *
        ∏ m ∈ range N, (1 + cexp (π * I * τ * (2 * m + 1) - 2 * π * I * z)) := by
    rw [← prod_range_reflect]
    have hfac : ∀ m ∈ range N, 1 + x ^ (N - 1 - m) * t =
        cexp (-(π * I * τ * (2 * m + 1)) + 2 * π * I * z) *
          (1 + cexp (π * I * τ * (2 * m + 1) - 2 * π * I * z)) := by
      intro m hm
      rw [mem_range] at hm
      have hcast : ((N - 1 - m : ℕ) : ℂ) = (N : ℂ) - 1 - m := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast; ring
      rw [hxi, hcast]
      have hX : π * I * τ * (2 * ((N : ℂ) - 1 - m) + 1 - 2 * N) + 2 * π * I * z =
          -(π * I * τ * (2 * m + 1)) + 2 * π * I * z := by ring
      have h0 : -(π * I * τ * (2 * m + 1)) + 2 * π * I * z +
          (π * I * τ * (2 * m + 1) - 2 * π * I * z) = 0 := by ring
      rw [hX, mul_add (cexp _) 1, mul_one, ← Complex.exp_add, h0, Complex.exp_zero]
      ring
    rw [prod_congr rfl hfac, prod_mul_distrib, ← Complex.exp_sum]
    congr 2
    rw [sum_add_distrib, sum_const, card_range, sum_neg_distrib, ← mul_sum, sum_range_odd,
      nsmul_eq_mul]
    ring
  rw [hsplit, hlower, hupper] at hR
  -- the sum side
  set E : ℂ := cexp (-(π * I * τ * N ^ 2) + 2 * π * I * z * N) with hE
  have hEne : E ≠ 0 := Complex.exp_ne_zero _
  have hterm : ∀ k ∈ range (2 * N + 1), qBinom x (2 * N) k * x ^ k.choose 2 * t ^ k =
      E * (qBinom x (2 * N) k * jacobiTheta₂_term ((k : ℤ) - N) z τ) := by
    intro k _
    have hA : x ^ k.choose 2 * t ^ k = E * jacobiTheta₂_term ((k : ℤ) - N) z τ := by
      rw [hx, ht, jtpX, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, hE,
        jacobiTheta₂_term, ← Complex.exp_add]
      congr 1
      rw [Nat.cast_choose_two]
      push_cast
      ring
    calc qBinom x (2 * N) k * x ^ k.choose 2 * t ^ k
        = qBinom x (2 * N) k * (x ^ k.choose 2 * t ^ k) := by ring
      _ = E * (qBinom x (2 * N) k * jacobiTheta₂_term ((k : ℤ) - N) z τ) := by
        rw [hA]; ring
  rw [sum_congr rfl hterm, ← mul_sum] at hR
  have hprod : ∏ m ∈ range N, jtpFactor z τ m =
      (∏ m ∈ range N, (1 + cexp (π * I * τ * (2 * m + 1) + 2 * π * I * z))) *
        ∏ m ∈ range N, (1 + cexp (π * I * τ * (2 * m + 1) - 2 * π * I * z)) := by
    rw [← prod_mul_distrib]; rfl
  rw [hprod]
  apply mul_left_cancel₀ hEne
  rw [← hR]
  ring

/-! ### Convergence of the Euler product and of the Gaussian binomials -/

theorem summable_jtpX_pow {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (fun n : ℕ => ‖-(jtpX τ ^ (n + 1))‖) := by
  have hg := summable_geometric_of_lt_one (norm_nonneg _) (norm_jtpX_lt_one hτ)
  refine (hg.mul_left ‖jtpX τ‖).congr (fun n => ?_)
  rw [norm_neg, norm_pow, pow_succ]
  ring

theorem multipliable_euler {τ : ℂ} (hτ : 0 < τ.im) :
    Multipliable (fun n : ℕ => 1 - jtpX τ ^ (n + 1)) := by
  have h := Complex.multipliable_one_add_of_summable
    (Summable.of_norm (summable_jtpX_pow hτ))
  refine h.congr (fun n => ?_)
  ring

theorem qPoch_tendsto_euler {τ : ℂ} (hτ : 0 < τ.im) :
    Tendsto (fun n => qPoch (jtpX τ) n) atTop (𝓝 (jtpEuler τ)) :=
  (multipliable_euler hτ).tendsto_prod_tprod_nat

theorem jtpEuler_eq_eta_tprod (τ : ℂ) :
    jtpEuler τ = ∏' n : ℕ, (1 - ModularForm.eta_q n τ) := by
  unfold jtpEuler jtpX
  congr 1
  funext n
  rw [ModularForm.eta_q_eq_pow]

theorem jtpEuler_ne_zero {τ : ℂ} (hτ : 0 < τ.im) : jtpEuler τ ≠ 0 := by
  rw [jtpEuler_eq_eta_tprod]
  exact ModularForm.eta_tprod_ne_zero hτ

theorem qPoch_ne_zero {τ : ℂ} (hτ : 0 < τ.im) (n : ℕ) : qPoch (jtpX τ) n ≠ 0 := by
  unfold qPoch
  rw [prod_ne_zero_iff]
  intro i _
  rw [sub_ne_zero]
  intro h
  have h1 : ‖jtpX τ ^ (i + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (norm_jtpX_lt_one hτ) (by omega)
  rw [← h, norm_one] at h1
  exact lt_irrefl _ h1

/-- [2N, N+n] → 1/(x;x)_∞ for every fixed integer n. -/
theorem qBinom_center_tendsto {τ : ℂ} (hτ : 0 < τ.im) (n : ℤ) :
    Tendsto (fun N : ℕ => qBinom (jtpX τ) (2 * N) ((N : ℤ) + n).toNat) atTop
      (𝓝 (jtpEuler τ)⁻¹) := by
  have hA : Tendsto (fun N : ℕ => ((N : ℤ) + n).toNat) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b + n.natAbs, fun N hN => ?_⟩
    omega
  have hB : Tendsto (fun N : ℕ => ((N : ℤ) - n).toNat) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b + n.natAbs, fun N hN => ?_⟩
    omega
  have h2 : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
    tendsto_id.const_mul_atTop' (by norm_num)
  have hPa := (qPoch_tendsto_euler hτ).comp hA
  have hPb := (qPoch_tendsto_euler hτ).comp hB
  have hP2 := (qPoch_tendsto_euler hτ).comp h2
  have hP := jtpEuler_ne_zero hτ
  have hlim := hP2.div (hPa.mul hPb) (mul_ne_zero hP hP)
  have heq : jtpEuler τ / (jtpEuler τ * jtpEuler τ) = (jtpEuler τ)⁻¹ := by
    field_simp
  rw [heq] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop n.natAbs] with N hN
  have hsum : ((N : ℤ) + n).toNat + ((N : ℤ) - n).toNat = 2 * N := by omega
  have hc := qBinom_closed' (jtpX τ) ((N : ℤ) + n).toNat ((N : ℤ) - n).toNat
  rw [hsum] at hc
  simp only [Pi.div_apply, Function.comp_apply]
  rw [← hc]
  have ha := qPoch_ne_zero hτ ((N : ℤ) + n).toNat
  have hb := qPoch_ne_zero hτ ((N : ℤ) - n).toNat
  field_simp

/-- Uniform bound ‖[2N, N+n]‖ ≤ exp(2y/(1-y)²), y = ‖x‖, in the window |n| ≤ N. -/
theorem norm_qBinom_center_le {τ : ℂ} (hτ : 0 < τ.im) (N : ℕ) (n : ℤ)
    (hn : n.natAbs ≤ N) :
    ‖qBinom (jtpX τ) (2 * N) ((N : ℤ) + n).toNat‖ ≤
      Real.exp (2 * (‖jtpX τ‖ / (1 - ‖jtpX τ‖) ^ 2)) := by
  have hsum : 2 * N = ((N : ℤ) + n).toNat + ((N : ℤ) - n).toNat := by omega
  rw [hsum]
  exact (norm_qBinom_le _ _ _).trans
    (qBinom_le_bound (norm_nonneg _) (norm_jtpX_lt_one hτ) _ _)

/-! ### Passing to the limit -/

/-- The finite sum, written over ℤ with a window. -/
def jtpWindow (z τ : ℂ) (N : ℕ) (n : ℤ) : ℂ :=
  if n.natAbs ≤ N then
    qBinom (jtpX τ) (2 * N) ((N : ℤ) + n).toNat * jacobiTheta₂_term n z τ
  else 0

theorem jtpWindow_tsum (z τ : ℂ) (N : ℕ) :
    ∑' n : ℤ, jtpWindow z τ N n =
      ∑ k ∈ range (2 * N + 1),
        qBinom (jtpX τ) (2 * N) k * jacobiTheta₂_term ((k : ℤ) - N) z τ := by
  rw [tsum_eq_sum (s := Finset.Icc (-(N : ℤ)) N)]
  · symm
    refine Finset.sum_nbij' (fun k : ℕ => (k : ℤ) - N) (fun n : ℤ => (n + N).toNat)
      ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [mem_coe, mem_range, coe_range, Set.mem_Iio, mem_Icc, coe_Icc,
        Set.mem_Icc] at hk ⊢
      omega
    · intro n hn
      simp only [mem_coe, mem_range, coe_range, Set.mem_Iio, mem_Icc, coe_Icc,
        Set.mem_Icc] at hn ⊢
      omega
    · intro k hk
      simp only [mem_coe, mem_range, coe_range, Set.mem_Iio] at hk
      dsimp only
      omega
    · intro n hn
      simp only [mem_coe, mem_Icc, coe_Icc, Set.mem_Icc] at hn
      dsimp only
      omega
    · intro k hk
      simp only [mem_range] at hk
      unfold jtpWindow
      dsimp only
      rw [if_pos (by omega)]
      congr 2
      omega
  · intro n hn
    simp only [Finset.mem_Icc, not_and_or, not_le] at hn
    unfold jtpWindow
    rw [if_neg (by omega)]

/-- MAIN: the Jacobi triple product. -/
theorem jacobi_triple_product (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta₂ z τ = jtpEuler τ * ∏' m : ℕ, jtpFactor z τ m := by
  -- multipliability of the factors
  have hmult : Multipliable (jtpFactor z τ) := by
    set y : ℝ := Real.exp (-π * τ.im)
    have hy0 : 0 ≤ y := (Real.exp_pos _).le
    have hy1 : y < 1 := by
      rw [Real.exp_lt_one_iff]; have := Real.pi_pos; nlinarith
    have hgeom := summable_geometric_of_lt_one (sq_nonneg y)
      (by nlinarith : y ^ 2 < 1)
    set C : ℝ := y * (Real.exp (-2 * π * z.im) + Real.exp (2 * π * z.im)) +
      y ^ 2 with hC
    have hbound : ∀ m : ℕ, ‖jtpFactor z τ m - 1‖ ≤ C * (y ^ 2) ^ m := by
      intro m
      have hy2 : Real.exp (2 * (-π * τ.im)) = y ^ 2 := by
        rw [sq, ← Real.exp_add]; ring_nf
      have e1 : ‖cexp (π * I * τ * (2 * m + 1) + 2 * π * I * z)‖ =
          y * Real.exp (-2 * π * z.im) * (y ^ 2) ^ m := by
        have hre : (π * I * τ * (2 * m + 1) + 2 * π * I * z).re =
            -π * τ.im + -2 * π * z.im + (m : ℝ) * (2 * (-π * τ.im)) := by
          simp [Complex.mul_re, Complex.mul_im] <;> ring
        rw [Complex.norm_exp, hre, Real.exp_add, Real.exp_add, Real.exp_nat_mul, hy2]
      have e2 : ‖cexp (π * I * τ * (2 * m + 1) - 2 * π * I * z)‖ =
          y * Real.exp (2 * π * z.im) * (y ^ 2) ^ m := by
        have hre : (π * I * τ * (2 * m + 1) - 2 * π * I * z).re =
            -π * τ.im + 2 * π * z.im + (m : ℝ) * (2 * (-π * τ.im)) := by
          simp [Complex.mul_re, Complex.mul_im] <;> ring
        rw [Complex.norm_exp, hre, Real.exp_add, Real.exp_add, Real.exp_nat_mul, hy2]
      have hsplit : jtpFactor z τ m - 1 =
          cexp (π * I * τ * (2 * m + 1) + 2 * π * I * z) +
            cexp (π * I * τ * (2 * m + 1) - 2 * π * I * z) +
            cexp (π * I * τ * (2 * m + 1) + 2 * π * I * z) *
              cexp (π * I * τ * (2 * m + 1) - 2 * π * I * z) := by
        unfold jtpFactor; ring
      have hym : (y ^ 2) ^ m ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith)
      have hprod : ‖cexp (π * I * τ * (2 * m + 1) + 2 * π * I * z) *
          cexp (π * I * τ * (2 * m + 1) - 2 * π * I * z)‖ ≤ y ^ 2 * (y ^ 2) ^ m := by
        rw [← Complex.exp_add, Complex.norm_exp]
        have : (π * I * τ * (2 * m + 1) + 2 * π * I * z +
            (π * I * τ * (2 * m + 1) - 2 * π * I * z)).re =
            -2 * π * τ.im * (2 * m + 1) := by
          simp [Complex.mul_re, Complex.mul_im]; ring
        rw [this]
        have hle : -2 * π * τ.im * (2 * m + 1) ≤ 2 * (-π * τ.im) + (m : ℝ) *
            (2 * (-π * τ.im)) := by
          have hb := mul_pos Real.pi_pos hτ
          nlinarith [mul_nonneg hb.le (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
        calc Real.exp (-2 * π * τ.im * (2 * m + 1))
            ≤ Real.exp (2 * (-π * τ.im) + (m : ℝ) * (2 * (-π * τ.im))) :=
              Real.exp_le_exp.mpr hle
          _ = y ^ 2 * (y ^ 2) ^ m := by
              rw [Real.exp_add, Real.exp_nat_mul, ← pow_mul]
              simp only [y, ← Real.exp_nat_mul]
              push_cast; ring_nf
      rw [hsplit]
      calc _ ≤ _ := norm_add₃_le
        _ ≤ y * Real.exp (-2 * π * z.im) * (y ^ 2) ^ m +
              y * Real.exp (2 * π * z.im) * (y ^ 2) ^ m + y ^ 2 * (y ^ 2) ^ m := by
            rw [e1, e2]; gcongr
        _ = C * (y ^ 2) ^ m := by rw [hC]; ring
    have hs : Summable (fun m => jtpFactor z τ m - 1) :=
      Summable.of_norm_bounded (hgeom.mul_left C) hbound
    have h := Complex.multipliable_one_add_of_summable hs
    refine h.congr (fun m => ?_)
    ring
  -- the two limits
  have hL : Tendsto (fun N => ∏ m ∈ range N, jtpFactor z τ m) atTop
      (𝓝 (∏' m, jtpFactor z τ m)) := hmult.tendsto_prod_tprod_nat
  have hθ : Summable (fun n : ℤ => ‖jacobiTheta₂_term n z τ‖) :=
    summable_norm_iff.mpr ((summable_jacobiTheta₂_term_iff z τ).mpr hτ)
  have hR : Tendsto (fun N => ∑' n : ℤ, jtpWindow z τ N n) atTop
      (𝓝 (∑' n : ℤ, (jtpEuler τ)⁻¹ * jacobiTheta₂_term n z τ)) := by
    refine tendsto_tsum_of_dominated_convergence
      (hθ.mul_left (Real.exp (2 * (‖jtpX τ‖ / (1 - ‖jtpX τ‖) ^ 2)))) ?_ ?_
    · intro n
      have := (qBinom_center_tendsto hτ n).mul_const (jacobiTheta₂_term n z τ)
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop n.natAbs] with N hN
      unfold jtpWindow
      rw [if_pos hN]
    · refine Eventually.of_forall (fun N n => ?_)
      unfold jtpWindow
      split_ifs with h
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (norm_qBinom_center_le hτ N n h) (norm_nonneg _)
      · rw [norm_zero]; positivity
  have hEq : (fun N => ∏ m ∈ range N, jtpFactor z τ m) =
      (fun N => ∑' n : ℤ, jtpWindow z τ N n) := by
    funext N; rw [jtpWindow_tsum, jtp_finite]
  rw [hEq] at hL
  have hlim := tendsto_nhds_unique hL hR
  rw [tsum_mul_left] at hlim
  rw [hlim, jacobiTheta₂, ← mul_assoc, mul_inv_cancel₀ (jtpEuler_ne_zero hτ), one_mul]

end ArithCoh.Faltings.Elliptic.JacobiPort
