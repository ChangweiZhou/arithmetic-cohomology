import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Constant ledger: Wentworth's bosonization constants and Deligne's `a(g)`

Algebraic relations among the constants in Wentworth, *Precise constants in bosonization
formulas on Riemann surfaces I* (CMP 282, 2008), and the Addendum on Fay's constants:

* Theorem 1.3 / Addendum (3): `c_g = (1−g)c₀ + g c₁`, `c₁ = −8 log 2π`,
  `c₀ = −24 ζ'(−1) + 1 − 6 log 2π − 2 log 2`.
* Remark 1.5: `a_g = (1−g) a₀`, `a₀ = c₀ − c₁`.
* Addendum Proposition 3.3: `a(g) + c_g + K(g)·log 2π = 0` for all `g ≥ 1`, with
  `K(g)` printed as `4π(g+1)`.
* Addendum (10), (15): `ε_{g,d} = (2π)^{g−1−d}`, `δ_g = (2π)^{g+1} e^{c_g/6}`.

Nothing here is a new analytic input. The file records which combinations of the
published relations are mutually consistent.
-/

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Archimedean.ConstantLedger

open Real

/-- `log(2π)`, the constant of the bosonization formulas. -/
def Lg : ℝ := Real.log (2 * Real.pi)

lemma Lg_pos : 0 < Lg := Real.log_pos (by linarith [Real.pi_gt_three])

/-- Wentworth, Theorem 1.3 (restated as Addendum (3)). `z` stands for `ζ'(−1)`. -/
structure WentworthThm13 where
  z : ℝ
  c0 : ℝ
  c1 : ℝ
  c0_eq : c0 = -24 * z + 1 - 6 * Lg - 2 * Real.log 2
  c1_eq : c1 = -8 * Lg

/-- `c_g = (1−g) c₀ + g c₁` (Theorem 1.3). -/
def cg (T : WentworthThm13) (g : ℝ) : ℝ := (1 - g) * T.c0 + g * T.c1

/-- Printed Proposition 3.3: `a(g) + c_g + 4π(g+1) log 2π = 0`. -/
def PrintedProp33 (T : WentworthThm13) (a : ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 1 ≤ g → a g + cg T g + 4 * Real.pi * ((g : ℝ) + 1) * Lg = 0

/-- Remark 1.5: `a_g = (1−g) a₀`. -/
def Remark15 (a : ℕ → ℝ) (a0 : ℝ) : Prop :=
  ∀ g : ℕ, a g = (1 - (g : ℝ)) * a0

/-- The printed Proposition 3.3 is inconsistent with Theorem 1.3 and Remark 1.5:
at `g = 1` it forces `c₁ = −8π log 2π`, while Theorem 1.3 gives `c₁ = −8 log 2π`. -/
theorem printed_prop33_inconsistent (T : WentworthThm13) (a : ℕ → ℝ) (a0 : ℝ)
    (hR : Remark15 a a0) (hP : PrintedProp33 T a) : False := by
  have h1 := hP 1 le_rfl
  have h2 := hR 1
  simp only [Nat.cast_one, sub_self, zero_mul] at h2
  simp only [cg, Nat.cast_one, sub_self, zero_mul, one_mul, zero_add, h2, zero_add] at h1
  rw [T.c1_eq] at h1
  have hpi : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hprod : 0 < Lg * (Real.pi - 1) := mul_pos Lg_pos (by linarith)
  nlinarith [hprod]

/-- With `4(g+1)` in place of `4π(g+1)`, Proposition 3.3 is consistent with `c₁ = −8 log 2π`.
Its `g = 2` instance (with Remark 1.5) forces `a₀ = −c₀ − 4 log 2π`. -/
def CorrectedProp33 (T : WentworthThm13) (a : ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 1 ≤ g → a g + cg T g + 4 * ((g : ℝ) + 1) * Lg = 0

theorem corrected_prop33_a0 (T : WentworthThm13) (a : ℕ → ℝ) (a0 : ℝ)
    (hR : Remark15 a a0) (hP : CorrectedProp33 T a) :
    a0 = -T.c0 - 4 * Lg := by
  have h := hP 2 (by norm_num)
  have h2 := hR 2
  simp only [cg] at h
  rw [h2] at h
  push_cast at h
  rw [T.c1_eq] at h
  linarith

/-- The corrected relation is consistent with Theorem 1.3: `a₀ = 24 ζ'(−1) − 1 + 2 log 2 + 2 log 2π`,
the value mirrored in `DeligneConstant_Lemma1` as `wentworthDeligneA0`. -/
theorem corrected_a0_value (T : WentworthThm13) (a : ℕ → ℝ) (a0 : ℝ)
    (hR : Remark15 a a0) (hP : CorrectedProp33 T a) :
    a0 = 24 * T.z - 1 + 2 * Real.log 2 + 2 * Lg := by
  rw [corrected_prop33_a0 T a a0 hR hP, T.c0_eq]
  ring

/-- Remark 1.5 also gives `a₀ = c₀ − c₁`. Combined with the corrected relation, this forces
`ζ'(−1) = (1 − 2 log 2)/24`. That value is about −0.0161, while `ζ'(−1) ≈ −0.16542`, so the
two statements cannot both hold. -/
theorem remark15_forces_zeta_value (T : WentworthThm13) (a : ℕ → ℝ) (a0 : ℝ)
    (hR : Remark15 a a0) (hP : CorrectedProp33 T a) (hRem : a0 = T.c0 - T.c1) :
    T.z = (1 - 2 * Real.log 2) / 24 := by
  have h := corrected_a0_value T a a0 hR hP
  rw [hRem, T.c0_eq, T.c1_eq] at h
  linarith

/-- Addendum (10): `ε_{g,d} = (2π)^{g−1−d}`. -/
def eps (g d : ℤ) : ℝ := (2 * Real.pi) ^ (g - 1 - d)

/-- Addendum (15): `δ_g = (2π)² e^{c_g/6} / ε_{g,2g−2} = (2π)^{g+1} e^{c_g/6}`. -/
theorem delta_formula (g : ℤ) (c : ℝ) :
    (2 * Real.pi) ^ (2 : ℤ) * Real.exp (c / 6) / eps g (2 * g - 2) =
      (2 * Real.pi) ^ (g + 1) * Real.exp (c / 6) := by
  have hpos : (2 * Real.pi) ≠ 0 := by positivity
  have he : eps g (2 * g - 2) = (2 * Real.pi) ^ (-(g - 1)) := by
    unfold eps; congr 1; ring
  have key : (2 * Real.pi) ^ (2 : ℤ) / (2 * Real.pi) ^ (-(g - 1)) = (2 * Real.pi) ^ (g + 1) := by
    rw [div_eq_mul_inv, ← zpow_neg, ← zpow_add₀ hpos]; congr 1; ring
  rw [he, mul_div_right_comm, key]


/-- Addendum (10) and (15) together: `ε_{g,2g−2} · δ_g = (2π)² e^{c_g/6}`. -/
theorem eps_mul_delta (g : ℤ) (c : ℝ) :
    eps g (2 * g - 2) * ((2 * Real.pi) ^ (g + 1) * Real.exp (c / 6)) =
      (2 * Real.pi) ^ (2 : ℤ) * Real.exp (c / 6) := by
  have hpos : (2 * Real.pi) ≠ 0 := by positivity
  unfold eps
  have key : (2 * Real.pi) ^ (g - 1 - (2 * g - 2)) * (2 * Real.pi) ^ (g + 1) =
      (2 * Real.pi) ^ (2 : ℤ) := by
    rw [← zpow_add₀ hpos]; congr 1; ring
  calc (2 * Real.pi) ^ (g - 1 - (2 * g - 2)) * ((2 * Real.pi) ^ (g + 1) * Real.exp (c / 6))
      = ((2 * Real.pi) ^ (g - 1 - (2 * g - 2)) * (2 * Real.pi) ^ (g + 1)) * Real.exp (c / 6) := by ring
    _ = (2 * Real.pi) ^ (2 : ℤ) * Real.exp (c / 6) := by rw [key]

/-- Addendum (5)–(8) with (6)–(7): `4π² c₀(M)² λ(M) = ε δ_g³`, where `κ = ε δ_g³` is (7) at
`n = 2` and `κ = 4π² c₀² λ` is (6). -/
theorem c0_sq_from_6_7 (c0 lam kap eps' δ : ℝ) (h6 : kap = 4 * Real.pi ^ 2 * c0 ^ 2 * lam)
    (h7 : kap = eps' * δ ^ 3) : 4 * Real.pi ^ 2 * c0 ^ 2 * lam = eps' * δ ^ 3 := by
  rw [← h6, h7]

/-- The printed equation (9), `c₀(M) = (2π)⁻¹ (ε δ_g³)^{1/2} λ(M)^{1/2}`, contradicts (6)–(7) unless
`λ(M) = 1`. Equations (5) and (8) give `λ^{−1/2}`, so the printed exponent is probably a sign typo. -/
theorem printed9_forces_lambda_one (c0 lam eps' δ : ℝ) (hl : 0 < lam) (he : 0 < eps') (hd : 0 < δ)
    (h67 : 4 * Real.pi ^ 2 * c0 ^ 2 * lam = eps' * δ ^ 3)
    (h9 : c0 = (1 / (2 * Real.pi)) * Real.sqrt (eps' * δ ^ 3) * Real.sqrt lam) : lam = 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : c0 ^ 2 = (1 / (2 * Real.pi)) ^ 2 * (eps' * δ ^ 3) * lam := by
    rw [h9, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hl.le]
  have hpi2 : 4 * Real.pi ^ 2 ≠ 0 := by positivity
  have hpos : 0 < eps' * δ ^ 3 := by positivity
  have hsq2 : lam ^ 2 = 1 := by
    have h := h67
    rw [hsq] at h
    have h' : 4 * Real.pi ^ 2 * ((1 / (2 * Real.pi)) ^ 2 * (eps' * δ ^ 3) * lam) * lam
        = eps' * δ ^ 3 := h
    field_simp at h'
    have h'' : (eps' * δ ^ 3) * (lam ^ 2 - 1) = 0 := by nlinarith [h']
    rcases mul_eq_zero.mp h'' with h0 | h0
    · exact absurd h0 hpos.ne'
    · linarith
  nlinarith [hsq2, hl]

/-- Consistency of the corrected relation: with `λ^{−1/2}`, (9) agrees with (6)–(7) for every `λ`. -/
theorem corrected9_consistent (c0 lam eps' δ : ℝ) (hl : 0 < lam) (hd : 0 < δ) (he : 0 < eps')
    (h9 : c0 = (1 / (2 * Real.pi)) * Real.sqrt (eps' * δ ^ 3) * (1 / Real.sqrt lam)) :
    4 * Real.pi ^ 2 * c0 ^ 2 * lam = eps' * δ ^ 3 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hl.le
  have hsl : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hl
  rw [h9]
  field_simp
  rw [Real.sq_sqrt (by positivity), hs]
  ring


/-- `exp(k · log 2π) = (2π)^k` for integers `k`. -/
lemma exp_int_mul_Lg (k : ℤ) : Real.exp ((k : ℝ) * Lg) = (2 * Real.pi) ^ k := by
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [← Real.exp_log (zpow_pos hpos k), Real.log_zpow, Lg]

/-- Addendum (5), (6), (8), (15) fix the Mumford constant for the tensor square,
`κ_{g,2} = 4π² c₀(M)² λ(M)`, as a function of genus and `c_g`:
`κ_{g,2} = (2π)^{2g+4} e^{c_g/2}`. This agrees with equation (7) at `n = 2`. -/
theorem kappa2_from_relations (g : ℕ) (cgv c0M c1M lam δg kap : ℝ) (hl : 0 < lam)
    (h5 : c0M = δg * c1M)
    (h8 : c1M = Real.exp (cgv / 12) * (1 / Real.sqrt lam))
    (h6 : kap = 4 * Real.pi ^ 2 * c0M ^ 2 * lam)
    (h15 : δg = (2 * Real.pi) ^ ((g : ℤ) + 1) * Real.exp (cgv / 6)) :
    kap = (2 * Real.pi) ^ (2 * (g : ℤ) + 4) * Real.exp (cgv / 2) := by
  have hs : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hl.le
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hE2 : Real.exp (cgv / 12) ^ 2 = Real.exp (cgv / 6) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hc0sq : c0M ^ 2 = δg ^ 2 * Real.exp (cgv / 6) / lam := by
    rw [h5, h8, mul_pow, mul_pow, hE2, div_pow, one_pow, hs]
    ring
  have hkap : kap = (2 * Real.pi) ^ 2 * (δg * δg) * Real.exp (cgv / 6) := by
    rw [h6, hc0sq, mul_pow]
    field_simp
    ring
  have h4 : (2 * Real.pi) ^ 2 = (2 * Real.pi) ^ (2 : ℤ) := by rw [zpow_two, sq]
  have hA : (2 * Real.pi) ^ ((g : ℤ) + 1) * (2 * Real.pi) ^ ((g : ℤ) + 1)
      = (2 * Real.pi) ^ ((g : ℤ) + 1 + ((g : ℤ) + 1)) := (zpow_add₀ hpos.ne' _ _).symm
  have zA : (2 * Real.pi) ^ (2 : ℤ) * ((2 * Real.pi) ^ ((g : ℤ) + 1) * (2 * Real.pi) ^ ((g : ℤ) + 1))
      = (2 * Real.pi) ^ (2 * (g : ℤ) + 4) := by
    rw [hA, ← zpow_add₀ hpos.ne']; congr 1; ring
  have eE : Real.exp (cgv / 6) * Real.exp (cgv / 6) * Real.exp (cgv / 6) = Real.exp (cgv / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [hkap, h15, h4]
  calc _ = ((2 * Real.pi) ^ (2 : ℤ) * ((2 * Real.pi) ^ ((g : ℤ) + 1) * (2 * Real.pi) ^ ((g : ℤ) + 1)))
          * (Real.exp (cgv / 6) * Real.exp (cgv / 6) * Real.exp (cgv / 6)) := by ring
    _ = _ := by rw [zA, eE]

/-- Closed form with `c₁ = −8 log 2π` and `c_g = (1−g)c₀ + g c₁`:
`κ_{g,2} = (2π)^{4−2g} e^{(1−g)c₀/2}`, depending only on the genus and `c₀`. -/
theorem kappa2_closed_form (g : ℕ) (T : WentworthThm13) (cgv c0M c1M lam δg kap : ℝ) (hl : 0 < lam)
    (hcg : cgv = (1 - (g : ℝ)) * T.c0 + (g : ℝ) * T.c1)
    (h5 : c0M = δg * c1M)
    (h8 : c1M = Real.exp (cgv / 12) * (1 / Real.sqrt lam))
    (h6 : kap = 4 * Real.pi ^ 2 * c0M ^ 2 * lam)
    (h15 : δg = (2 * Real.pi) ^ ((g : ℤ) + 1) * Real.exp (cgv / 6)) :
    kap = (2 * Real.pi) ^ (4 - 2 * (g : ℤ)) * Real.exp ((1 - (g : ℝ)) * T.c0 / 2) := by
  rw [kappa2_from_relations g cgv c0M c1M lam δg kap hl h5 h8 h6 h15]
  have hsplit : cgv / 2 = (1 - (g : ℝ)) * T.c0 / 2 + ((-4 * (g : ℤ) : ℤ) : ℝ) * Lg := by
    rw [hcg, T.c1_eq, Lg]; push_cast; ring
  rw [hsplit, Real.exp_add, exp_int_mul_Lg]
  have hpos : (2 * Real.pi) ≠ 0 := by positivity
  rw [mul_left_comm, ← zpow_add₀ hpos, mul_comm]
  congr 2
  ring

end ArithCoh.Archimedean.ConstantLedger
