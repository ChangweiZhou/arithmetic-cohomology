module

public import RequestProject.Lattice.Transference
public import RequestProject.Lattice.PackingAsymp

/-!
# Point evaluation and strict positive-height vanishing via Soulé (S.02, S.04)

* **S.02**: the point-evaluation upper bound
  `ν_r ≤ (r+1) h(P) + log(2 b_K R_r C_X √(r+1))`, from the sup/`L²` comparison, the degree
  formula for the value `s(P)`, coarse transference (V.06, proved in `Transference.lean`) and the
  codifferent transfer.
* **S.04**: under the Soulé inequality (F.06) and a uniform positive height margin, the middle
  theta invariant `h¹_θ(B ⊗ Lⁿ) = h⁰_θ(H⁰(B ⊗ Lⁿ)^#)` decays double-exponentially, via V.03.
-/

@[expose] public section

noncomputable section

open Module Submodule Real Filter Topology

namespace ArithCoh

/-! ## S.02 -/

section PointUpper

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- **S.02 (point evaluation and transference).** Let `Λ = N_r` (Euclidean realization of rank
`R_r = finrank ℝ V ≥ 1`), `P` an algebraic point defined over `F` with `[F : ℚ] = #ι`, and
`s ∈ N_r` one of the vectors realizing the last minimum with `s(P) ≠ 0`, so
`‖s‖₂ ≤ λ_{R_r}(N_r)`. Assume
* `‖s‖_sup ≤ C √(r+1) ‖s‖₂` (local mean value comparison);
* the degree formula `[F:ℚ](r+1) h(P) = log #(P^*ω^{r+1}/𝓞_F s(P)) - ∑_τ log ‖s(P)_τ‖` with a
  nonnegative finite term and `0 < ‖s(P)_τ‖ ≤ ‖s‖_sup`;
* the codifferent transfer `λ_{1,max}(M_r) ≤ b_K λ₁(N_r^#)`, with `ν_r = log λ_{1,max}(M_r)`.
Then `ν_r ≤ (r+1) h(P) + log (2 b_K R_r C √(r+1))`. -/
theorem point_upper (hr : 0 < finrank ℝ V) {ι : Type*} [Fintype ι] [Nonempty ι]
    {r h C bK sSup s2 logIdx ν : ℝ} (vals : ι → ℝ) (hr0 : 0 ≤ r) (hC : 0 < C) (hbK : 0 < bK)
    (hs2 : s2 ≤ successiveMinimum Λ (finrank ℝ V))
    (hsup : sSup ≤ C * √(r + 1) * s2)
    (hdeg : (Fintype.card ι : ℝ) * (r + 1) * h = logIdx - ∑ τ, Real.log (vals τ))
    (hidx : 0 ≤ logIdx) (hvals : ∀ τ, 0 < vals τ ∧ vals τ ≤ sSup)
    (htransfer : Real.exp ν ≤ bK * firstMinimum (dualLattice Λ)) :
    ν ≤ (r + 1) * h + Real.log (2 * bK * finrank ℝ V * C * √(r + 1)) := by
  set R : ℝ := (finrank ℝ V : ℝ)
  have hR : 0 < R := Nat.cast_pos.2 hr
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  obtain ⟨τ₀⟩ := (inferInstance : Nonempty ι)
  have hsup0 : 0 < sSup := lt_of_lt_of_le (hvals τ₀).1 (hvals τ₀).2
  -- `‖s‖_sup ≥ e^{-(r+1)h}`
  have hsum : ∑ τ, Real.log (vals τ) ≤ Fintype.card ι * Real.log sSup := by
    calc ∑ τ, Real.log (vals τ) ≤ ∑ _τ : ι, Real.log sSup :=
          Finset.sum_le_sum fun τ _ => Real.log_le_log (hvals τ).1 (hvals τ).2
      _ = _ := by simp
  have hlogsup : -((r + 1) * h) ≤ Real.log sSup := by
    have : (Fintype.card ι : ℝ) * (-((r + 1) * h)) ≤ Fintype.card ι * Real.log sSup := by
      nlinarith
    exact le_of_mul_le_mul_left this hcard
  have hsupexp : Real.exp (-((r + 1) * h)) ≤ sSup := by
    rw [← Real.exp_log hsup0]; exact Real.exp_le_exp.2 hlogsup
  -- lower bound for `λ_R`
  have hsq : 0 < √(r + 1) := Real.sqrt_pos.2 (by linarith)
  have hK : 0 < C * √(r + 1) := mul_pos hC hsq
  have hlamR : Real.exp (-((r + 1) * h)) / (C * √(r + 1)) ≤ successiveMinimum Λ (finrank ℝ V) := by
    rw [div_le_iff₀ hK]
    calc Real.exp (-((r + 1) * h)) ≤ sSup := hsupexp
      _ ≤ C * √(r + 1) * s2 := hsup
      _ ≤ C * √(r + 1) * successiveMinimum Λ (finrank ℝ V) :=
          mul_le_mul_of_nonneg_left hs2 hK.le
      _ = _ := by ring
  have hlamRpos : 0 < successiveMinimum Λ (finrank ℝ V) :=
    lt_of_lt_of_le (div_pos (Real.exp_pos _) hK) hlamR
  -- transference
  have htr := transference Λ hr
  have hdual : firstMinimum (dualLattice Λ) ≤ 2 * R / successiveMinimum Λ (finrank ℝ V) := by
    rw [le_div_iff₀ hlamRpos]; linarith
  have hdual' : 2 * R / successiveMinimum Λ (finrank ℝ V) ≤
      2 * R * (C * √(r + 1)) * Real.exp ((r + 1) * h) := by
    rw [div_le_iff₀ hlamRpos]
    have := mul_le_mul_of_nonneg_left hlamR
      (show (0 : ℝ) ≤ 2 * R * (C * √(r + 1)) * Real.exp ((r + 1) * h) by positivity)
    calc 2 * R = 2 * R * (C * √(r + 1)) * Real.exp ((r + 1) * h) *
          (Real.exp (-((r + 1) * h)) / (C * √(r + 1))) := by
            rw [Real.exp_neg]; field_simp
      _ ≤ _ := this
  have hexp : Real.exp ν ≤ Real.exp ((r + 1) * h + Real.log (2 * bK * R * C * √(r + 1))) := by
    rw [Real.exp_add, Real.exp_log (by positivity)]
    calc Real.exp ν ≤ bK * firstMinimum (dualLattice Λ) := htransfer
      _ ≤ bK * (2 * R * (C * √(r + 1)) * Real.exp ((r + 1) * h)) :=
          mul_le_mul_of_nonneg_left (hdual.trans hdual') hbK.le
      _ = _ := by ring
  exact Real.exp_le_exp.1 hexp

end PointUpper

/-! ## S.04 -/

local notation "𝔼" n => EuclideanSpace ℝ (Fin n)

/-- The lower bound of S.04: from `a_n ≥ (n - b)δ - C`, `2 ≤ m_n`, `c₁ n ≤ m_n`,
`α_n/m_n² ≥ -K₀` and F.06, `ν_n ≥ nδ - K` with an explicit constant `K`. -/
lemma soule_lower_linear {δ b C c₁ K₀ : ℝ} (hδ : 0 < δ) (hc₁ : 0 < c₁) (n : ℕ)
    {a m α ν : ℝ} (ha : ((n : ℝ) - b) * δ - C ≤ a) (hm2 : 2 ≤ m) (hm : c₁ * n ≤ m)
    (hα : -K₀ ≤ α / m ^ 2) (hF06 : (1 - 2 / m) * a + α / m ^ 2 - 1 ≤ ν) :
    n * δ - (2 * |b| * δ + 2 * |C| + 2 * δ / c₁ + K₀ + 1) ≤ ν := by
  have hm0 : 0 < m := by linarith
  set t := 2 / m with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hm0]; exact hm2
  set X := ((n : ℝ) - b) * δ - C
  have hX : X ≤ n * δ + |b| * δ + |C| := by
    have h1 : -b * δ ≤ |b| * δ := mul_le_mul_of_nonneg_right (by linarith [neg_abs_le b]) hδ.le
    have h2 : -C ≤ |C| := by linarith [neg_abs_le C]
    simp only [X]; nlinarith
  have hX' : n * δ - |b| * δ - |C| ≤ X := by
    have h1 : b * δ ≤ |b| * δ := mul_le_mul_of_nonneg_right (le_abs_self b) hδ.le
    have h2 : C ≤ |C| := le_abs_self C
    simp only [X]; nlinarith
  have htn : t * (n * δ) ≤ 2 * δ / c₁ := by
    rw [ht, div_mul_eq_mul_div, div_le_div_iff₀ hm0 hc₁]
    nlinarith
  have htX : t * X ≤ 2 * δ / c₁ + |b| * δ + |C| := by
    have hbC : 0 ≤ |b| * δ + |C| := by positivity
    calc t * X ≤ t * (n * δ + |b| * δ + |C|) := mul_le_mul_of_nonneg_left hX ht0
      _ = t * (n * δ) + t * (|b| * δ + |C|) := by ring
      _ ≤ 2 * δ / c₁ + 1 * (|b| * δ + |C|) := add_le_add htn (mul_le_mul_of_nonneg_right ht1 hbC)
      _ = _ := by ring
  have h1ta : (1 - t) * X ≤ (1 - t) * a := mul_le_mul_of_nonneg_left ha (by linarith)
  linarith

/-- **S.04 (strict positive-height vanishing via Soulé), conditional form.** Let
`Λ_n = H⁰(B ⊗ Lⁿ)^#` (the Euclidean trace dual, of rank `R_n` growing polynomially), so that
`h⁰_θ(Λ_n) = h¹_θ(X, B ⊗ Lⁿ)` once `H¹(X, B ⊗ Lⁿ) = 0`. Assume, for `P_n = B Lⁿ ω^{-1}`:
* `a_n = inf_P h_{P̄_n}(P) ≥ (n - b)δ - C` (global generation of `P_b`, positive margin `δ > 0`);
* `m_n = deg P_n` satisfies `2 ≤ m_n` and `c₁ n ≤ m_n`, and `α_n/m_n² ≥ -K₀`;
* Soulé's inequality (F.06): `ν_n ≥ (1 - 2/m_n) a_n + α_n/m_n² - 1`, where
  `ν_n = log λ_{1,max}(H¹(P_n^{-1}))`;
* the transfer through C.04 and the codifferent: every nonzero `v ∈ Λ_n` has
  `‖v‖ ≥ e^{ν_n}/b_K`.
Then for every `κ < 2δ`, eventually `h¹_θ(X, B ⊗ Lⁿ) ≤ exp(-e^{κ n})`. -/
theorem soule_serre (R : ℕ → ℕ) (hR1 : ∀ n, 1 ≤ R n) (A : ℝ) (p : ℕ)
    (hRpoly : ∀ n, (R n : ℝ) ≤ A * ((n : ℝ) + 1) ^ p)
    (Λ : ∀ n, Submodule ℤ (𝔼 (R n))) [∀ n, DiscreteTopology (Λ n)] [∀ n, IsZLattice ℝ (Λ n)]
    {δ b C c₁ K₀ bK : ℝ} (hδ : 0 < δ) (hc₁ : 0 < c₁) (hbK : 0 < bK)
    (a m α ν : ℕ → ℝ)
    (ha : ∀ n : ℕ, ((n : ℝ) - b) * δ - C ≤ a n)
    (hm : ∀ n : ℕ, 2 ≤ m n ∧ c₁ * n ≤ m n)
    (hα : ∀ n : ℕ, -K₀ ≤ α n / m n ^ 2)
    (hF06 : ∀ n : ℕ, (1 - 2 / m n) * a n + α n / m n ^ 2 - 1 ≤ ν n)
    (hdual : ∀ n : ℕ, ∀ v ∈ Λ n, v ≠ 0 → Real.exp (ν n) / bK ≤ ‖v‖)
    {κ : ℝ} (hκ : κ < 2 * δ) :
    ∀ᶠ n : ℕ in atTop, h0 (Λ n) ≤ Real.exp (-Real.exp (κ * n)) := by
  set K := 2 * |b| * δ + 2 * |C| + 2 * δ / c₁ + K₀ + 1
  refine theta_vanishing_of_first_minimum R hR1 A p hRpoly Λ
    (c := Real.exp (-K) / bK) (by positivity) hδ ?_ hκ
  intro n v hv hv0
  have hν := soule_lower_linear hδ hc₁ n (ha n) (hm n).1 (hm n).2 (hα n) (hF06 n)
  refine le_trans ?_ (hdual n v hv hv0)
  rw [div_mul_eq_mul_div, ← Real.exp_add]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) hbK.le
  linarith

end ArithCoh
