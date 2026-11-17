import RequestProject.Zhang.Lemma51General
import RequestProject.Zhang.Theorem15Estimate

/-!
# Zhang (1992), Theorem 1.5: the assembly of §5

Zhang's Theorem 1.5 says that, for `L̄` satisfying its hypotheses, the
lattices `Γ_N = H⁰(X, L^{⊗ N})` (with the sup norms) have a basis of small
sections for `N ≫ 0`. The proof in §5 runs as follows. A small section `s`
of a power of `L` cuts out a divisor `D`; `Γ_N` is filtered by the order of
vanishing along `D`, the `k`-th graded piece embeds in `H⁰(D, L^{⊗ k}|_D)`
(times `s^{N-k}`), and

* Lemma 5.1 bounds `λ(Γ_N)` by `Σ_k rank_k ρ_k λ'_k`;
* `ρ_k ≤ σ(k, N) ρ_D(k)` where `σ(k, N) ≤ exp((k − N)c₁ + c₂)` is the decay
  coming from `‖s‖_sup < 1` and `ρ_D(k)` is the comparison constant of the
  norms on `H⁰(D, ·)` (Theorem 3.2: subexponential);
* `λ'_k ≤ h(k) λ_D(k)`: the image of the graded piece has index (exponent)
  `h(k)` in `H⁰(D, L^k|_D)` (Theorem 4.1: `h` subexponential), and
  `λ_D(k) ≤ C e^{−ck}` (Theorem 2.2 on the arithmetic curve `D`);
* the ranks are linear in `N` (Riemann–Roch on `X_ℚ`).

This module proves the assembly. Lemma 5.1 is the proved
`zhang_lemma_5_1`; the passage "index ⇒ `λ`" is proved
(`lam_le_of_smul_mem`); the analytic and arithmetic inputs (Theorems 2.2
on `D`, 3.2, 4.1, the decay of `‖s‖^{N−k}`, rank growth) enter as the
explicit hypotheses of `zhang_theorem_1_5`, in exactly the form used.
Conclusions: `λ(Γ_N) ≤ e^{−εN}` eventually (`zhang_theorem_1_5_lambda`),
hence by Lemma 1.6 (`μ ≤ rank · λ`, Lemma 1.7) a basis of `Γ_N` of
vectors of norm `< 1` (`zhang_theorem_1_5`).
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Module Submodule Filter Real

namespace ArithCoh.Zhang

section Index

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- `λ` decreases when passing to a larger lattice of the same real span. -/
theorem lam_anti_of_span_eq {Γ' Γ : Submodule ℤ V} (h : Γ' ≤ Γ)
    (hspan : span ℝ (Γ : Set V) = span ℝ (Γ' : Set V)) : lam Γ ≤ lam Γ' := by
  have hrank : finrank ℝ (span ℝ (Γ' : Set V)) = finrank ℝ (span ℝ (Γ : Set V)) := by
    rw [hspan]
  refine le_csInf (lamRadii_nonempty Γ') ?_
  rintro r ⟨hr0, l, hlΓ, hli, hlr⟩
  exact lam_le_of_mem ⟨hr0, fun i => l (Fin.cast hrank.symm i), fun i => h (hlΓ _),
    hli.comp _ (Fin.cast_injective _), fun i => hlr _⟩

/-- **Index bound.** If `m • Δ ⊆ G ⊆ Δ` (`m > 0`; e.g. `G` is the image of a
graded piece in `H⁰(D, ·)` and `m` kills the cokernel, which lies in a
torsion group of order `h` — Zhang's Theorem 4.1), then
`λ(G) ≤ m · λ(Δ)`. -/
theorem lam_le_of_smul_mem (G Δ : Submodule ℤ V) (hGΔ : G ≤ Δ) (m : ℕ) (hm : 0 < m)
    (hsmul : ∀ x ∈ Δ, m • x ∈ G) : lam G ≤ m * lam Δ := by
  set mΔ := Δ.map (((m : ℝ) • LinearMap.id : V →ₗ[ℝ] V).restrictScalars ℤ)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmΔ : mΔ ≤ G := by
    rintro _ ⟨x, hx, rfl⟩
    have := hsmul x hx
    simpa [Nat.cast_smul_eq_nsmul] using this
  have hmem : ∀ x ∈ Δ, (m : ℝ) • x ∈ mΔ := fun x hx => ⟨x, hx, by simp⟩
  have hspanΔ : span ℝ (mΔ : Set V) = span ℝ (Δ : Set V) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      have : (((m : ℝ) • LinearMap.id : V →ₗ[ℝ] V).restrictScalars ℤ) x = (m : ℝ) • x := by simp
      rw [this]
      exact (span ℝ (Δ : Set V)).smul_mem _ (Submodule.subset_span hx)
    · rw [Submodule.span_le]
      intro x hx
      have h1 : x = (m : ℝ)⁻¹ • ((m : ℝ) • x) := by simp [smul_smul, hmR.ne']
      rw [h1]
      exact (span ℝ (mΔ : Set V)).smul_mem _ (Submodule.subset_span (hmem x hx))
  have hspan : span ℝ (G : Set V) = span ℝ (mΔ : Set V) := by
    apply le_antisymm
    · rw [hspanΔ]; exact span_mono hGΔ
    · exact span_mono hmΔ
  calc lam G ≤ lam mΔ := lam_anti_of_span_eq hmΔ hspan
    _ ≤ m * lam Δ := lam_map_le Δ _ (fun x y hxy => by
          have : (m : ℝ) • x = (m : ℝ) • y := by simpa using hxy
          exact smul_right_injective V hmR.ne' this) hmR.le
        (fun x => by simp [norm_smul])

/-- **Small basis from small `λ`** (Lemma 1.6, via Lemma 1.7): if
`rank Γ · λ(Γ) < 1` for a full-rank lattice, then `Γ` has a basis of
vectors of norm `< 1`. -/
theorem exists_small_basis_of_lam (Γ : Submodule ℤ V) [Module.Free ℤ Γ] [Module.Finite ℤ Γ]
    (hrank : finrank ℤ Γ = finrank ℝ (span ℝ (Γ : Set V)))
    (hlam : (finrank ℤ Γ : ℝ) * lam Γ < 1) :
    ∃ e : Module.Basis (Fin (finrank ℤ Γ)) ℤ Γ, ∀ i, ‖(e i : V)‖ < 1 := by
  set n := finrank ℤ Γ
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  obtain ⟨ε, hε, hεlt⟩ : ∃ ε > 0, (n : ℝ) * (lam Γ + ε) < 1 := by
    refine ⟨(1 - n * lam Γ) / (n + 1), by
      have : 0 < 1 - (n : ℝ) * lam Γ := by linarith
      positivity, ?_⟩
    have h1 : (n : ℝ) * ((1 - n * lam Γ) / (n + 1)) < 1 - n * lam Γ := by
      rw [mul_div_assoc']
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    nlinarith
  obtain ⟨e, he⟩ := exists_basis_norm_le_lam Γ hrank hε
  exact ⟨e, fun i => lt_of_le_of_lt (he i) hεlt⟩

end Index

/-- **Lemma 1.6 with rank growth, `λ` form.** If `λ_N ≤ (aN + b) e^{−cN + C}`
then `λ_N ≤ e^{−(c/2) N}` for `N ≫ 0`. -/
theorem eventually_lam_le_exp (lam : ℕ → ℝ) (a b c C : ℝ) (hc : 0 < c)
    (h : ∀ᶠ N : ℕ in atTop, lam N ≤ (a * N + b) * exp (-c * N + C)) :
    ∀ᶠ N : ℕ in atTop, lam N ≤ exp (-(c / 2) * N) := by
  filter_upwards [h, eventually_mul_exp_lt_one (c / 2) (by positivity) a b (exp C) 1]
    with N hN hN'
  refine hN.trans ?_
  have hsplit : exp (-c * N + C) = exp C * exp (-(c / 2) * N) * exp (-(c / 2) * N) := by
    rw [← exp_add, ← exp_add]; ring_nf
  rw [hsplit]
  have hpos : 0 < exp (-(c / 2) * N) := exp_pos _
  have h1 : exp C * (a * N ^ 1 + b) * exp (-(c / 2) * N) < 1 := hN'
  simp only [pow_one] at h1
  calc (a * N + b) * (exp C * exp (-(c / 2) * N) * exp (-(c / 2) * N))
      = (exp C * (a * N + b) * exp (-(c / 2) * N)) * exp (-(c / 2) * N) := by ring
    _ ≤ 1 * exp (-(c / 2) * N) := by
        exact mul_le_mul_of_nonneg_right h1.le hpos.le
    _ = _ := one_mul _

/-- A nonnegative sequence is **subexponential**: `f k ≤ C_ε e^{εk}` for every
`ε > 0`. Theorem 3.2 (comparison constants of the norms on `H⁰(D, ·)`) and
Theorem 4.1 (the order `h_n` of the image in `H¹`) are consumed in this form. -/
def Subexponential (f : ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∃ C, ∀ k, 0 ≤ f k ∧ f k ≤ C * exp (ε * k)

section Assembly

variable {V : ℕ → Type*} [∀ N, NormedAddCommGroup (V N)] [∀ N, NormedSpace ℝ (V N)]
  [∀ N, FiniteDimensional ℝ (V N)]
  {E : ℕ → ℕ → Type*} [∀ N k, NormedAddCommGroup (E N k)] [∀ N k, NormedSpace ℝ (E N k)]
  [∀ N k, FiniteDimensional ℝ (E N k)]

/-- The rank of the `k`-th graded piece of the filtration `Γ` of `V`. -/
abbrev gradedRank {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (Γ : ℕ → Submodule ℤ W) (k : ℕ) : ℝ :=
  (finrank ℝ (span ℝ (((Γ (k + 1)).map
    ((span ℝ (Γ k : Set W)).mkQ.restrictScalars ℤ) : Submodule ℤ _) :
      Set (W ⧸ span ℝ (Γ k : Set W)))) : ℝ)

/-- **Zhang, Theorem 1.5, `λ` form (assembly of §5).**

Data, for every `N`: the normed space `V N` (`H⁰(X_ℚ, L^N) ⊗ ℝ`, sup norm),
a filtration `0 = Γ N 0 ≤ Γ N 1 ≤ ⋯ ≤ Γ N N` of the lattice `Γ N N`
(`H⁰(X, L^N)`), and for each graded piece an injective linear map
`φ N k` into `E N k` (`H⁰(D, L^k|_D) ⊗ ℝ` with its sup norm) with
comparison constant `ρ N k` (`‖y‖ ≤ ρ ‖φ y‖`) and a lattice `Δ N k`
(`H⁰(D, L^k|_D)`) such that `m N k • Δ ⊆ image ⊆ Δ`.

Inputs (each named after its source in Zhang's §5):
* `hρ` — `ρ N k ≤ σ k N · ρD k` with `σ k N ≤ e^{(k−N)c₁ + c₂}`
  (the factor `‖s‖^{N−k}` of the small section `s`) and `ρD` subexponential
  (**Theorem 3.2**);
* `hm` — `m N k ≤ h k` with `h` subexponential (**Theorem 4.1**);
* `hΔ` — `λ(Δ N k) ≤ lD k ≤ C e^{−ck}` (**Theorem 2.2** on `D`);
* `hrank` — `rank(gr_{N,k}) ≤ r k`, `Σ_{k<N} r k ≤ aN + b` (Riemann–Roch).

Conclusion: `λ(Γ_N) ≤ e^{−εN}` for some `ε > 0` and all `N ≫ 0`. -/
theorem zhang_theorem_1_5_lambda
    (Γ : ∀ N, ℕ → Submodule ℤ (V N)) (hmono : ∀ N, Monotone (Γ N)) (h0 : ∀ N, Γ N 0 = ⊥)
    (φ : ∀ N k, (V N ⧸ span ℝ (Γ N k : Set (V N))) →ₗ[ℝ] E N k)
    (hφ : ∀ N k, Function.Injective (φ N k))
    (ρ : ℕ → ℕ → ℝ) (hρ0 : ∀ N k, 0 ≤ ρ N k) (hnorm : ∀ N k y, ‖y‖ ≤ ρ N k * ‖φ N k y‖)
    (Δ : ∀ N k, Submodule ℤ (E N k)) (m : ℕ → ℕ → ℕ) (hm0 : ∀ N k, 0 < m N k)
    (hGΔ : ∀ N k, ((Γ N (k + 1)).map ((span ℝ (Γ N k : Set (V N))).mkQ.restrictScalars ℤ)).map
      ((φ N k).restrictScalars ℤ) ≤ Δ N k)
    (hsmul : ∀ N k, ∀ x ∈ Δ N k, m N k • x ∈
      ((Γ N (k + 1)).map ((span ℝ (Γ N k : Set (V N))).mkQ.restrictScalars ℤ)).map
        ((φ N k).restrictScalars ℤ))
    -- Theorem 3.2 and the decay of the small section
    (σ : ℕ → ℕ → ℝ) (ρD : ℕ → ℝ) (c₁ c₂ : ℝ) (hc₁ : 0 < c₁)
    (hσ : ∀ k N, k < N → 0 ≤ σ k N ∧ σ k N ≤ exp (((k : ℝ) - N) * c₁ + c₂))
    (hρ : ∀ N k, k < N → ρ N k ≤ σ k N * ρD k)
    (hρD : Subexponential ρD)
    -- Theorem 4.1
    (h : ℕ → ℝ) (hm : ∀ N k, k < N → (m N k : ℝ) ≤ h k)
    (hh : Subexponential h)
    -- Theorem 2.2 on `D`
    (lD : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (hΔ : ∀ N k, k < N → lam (Δ N k) ≤ lD k)
    (hlD : ∃ C, ∀ k, 0 ≤ lD k ∧ lD k ≤ C * exp (-c * k))
    -- rank growth
    (r : ℕ → ℝ) (a b : ℝ) (hr : ∀ k, 0 ≤ r k) (hrk : ∀ N k, k < N → gradedRank (Γ N) k ≤ r k)
    (hrank : ∀ N, ∑ k ∈ Finset.range N, r k ≤ a * N + b) :
    ∃ ε > 0, ∀ᶠ N : ℕ in atTop, lam (Γ N N) ≤ exp (-ε * N) := by
  -- the §5 estimate on the graded pieces
  obtain ⟨c₃, hc₃, c₄, hlq⟩ := combine_subexponential h ρD lD c hc hh hρD hlD
  set lq : ℕ → ℝ := fun k => ρD k * h k * lD k with hlqdef
  have hlq' : ∀ k, 0 ≤ lq k ∧ lq k ≤ exp (-c₃ * k + c₄) := by
    intro k
    obtain ⟨Ch, hCh⟩ := hh 1 one_pos
    obtain ⟨Cρ, hCρ⟩ := hρD 1 one_pos
    obtain ⟨Cl, hCl⟩ := hlD
    refine ⟨mul_nonneg (mul_nonneg (hCρ k).1 (hCh k).1) (hCl k).1, ?_⟩
    have := hlq k
    simpa [hlqdef, mul_comm, mul_assoc, mul_left_comm] using this
  -- Lemma 5.1, and the piecewise bound
  have h51 : ∀ N, lam (Γ N N) ≤ ∑ k ∈ Finset.range N, σ k N * lq k * r k := by
    intro N
    refine (zhang_lemma_5_1 (Γ N) (hmono N) (h0 N) N (φ N) (hφ N) (ρ N) (hρ0 N)
      (hnorm N)).trans (Finset.sum_le_sum fun k hk => ?_)
    have hkN : k < N := Finset.mem_range.mp hk
    obtain ⟨Ch, hCh⟩ := hh 1 one_pos
    obtain ⟨Cρ, hCρ⟩ := hρD 1 one_pos
    obtain ⟨Cl, hCl⟩ := hlD
    have hlamG := lam_le_of_smul_mem _ _ (hGΔ N k) (m N k) (hm0 N k) (hsmul N k)
    have hlam0 : 0 ≤ lam (Δ N k) := lam_nonneg _
    have hlamG0 : 0 ≤ lam (((Γ N (k + 1)).map
        ((span ℝ (Γ N k : Set (V N))).mkQ.restrictScalars ℤ)).map ((φ N k).restrictScalars ℤ)) :=
      lam_nonneg _
    have hσ0 := (hσ k N hkN).1
    have hρD0 := (hCρ k).1
    have hh0 := (hCh k).1
    have hlD0 := (hCl k).1
    have e1 : lam (((Γ N (k + 1)).map
        ((span ℝ (Γ N k : Set (V N))).mkQ.restrictScalars ℤ)).map ((φ N k).restrictScalars ℤ))
        ≤ h k * lD k :=
      hlamG.trans (mul_le_mul (hm N k hkN) (hΔ N k hkN) hlam0 hh0)
    have e2 : ρ N k ≤ σ k N * ρD k := hρ N k hkN
    have e3 : gradedRank (Γ N) k ≤ r k := hrk N k hkN
    have hg0 : 0 ≤ gradedRank (Γ N) k := Nat.cast_nonneg _
    calc gradedRank (Γ N) k * (ρ N k * lam (((Γ N (k + 1)).map
          ((span ℝ (Γ N k : Set (V N))).mkQ.restrictScalars ℤ)).map ((φ N k).restrictScalars ℤ)))
        ≤ r k * ((σ k N * ρD k) * (h k * lD k)) := by
          apply mul_le_mul e3 _ (mul_nonneg (hρ0 N k) hlamG0) (hr k)
          exact mul_le_mul e2 e1 hlamG0 (mul_nonneg hσ0 hρD0)
      _ = σ k N * lq k * r k := by simp only [hlqdef]; ring
  -- the end of §5
  have hc : 0 < min c₁ c₃ := lt_min hc₁ hc₃
  refine ⟨min c₁ c₃ / 2, by positivity, ?_⟩
  refine eventually_lam_le_exp (fun N => lam (Γ N N)) a b (min c₁ c₃) (c₂ + c₄) hc
    (Eventually.of_forall fun N => ?_)
  refine (filtration_sum_le (fun N => lam (Γ N N)) σ lq r c₁ c₂ c₃ c₄ h51 hσ hlq' hr N).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hrank N) (exp_pos _).le

/-- **Zhang, Theorem 1.5 (small basis).** Under the hypotheses of
`zhang_theorem_1_5_lambda`, if moreover the lattices `Γ_N = Γ N N` are of
full rank with `rank Γ_N ≤ a' N + b'`, then for `N ≫ 0` the lattice `Γ_N`
(`H⁰(X, L^{⊗ N})`) has a `ℤ`-basis of sections of sup norm `< 1`. -/
theorem zhang_theorem_1_5
    (Γ : ∀ N, ℕ → Submodule ℤ (V N)) (hmono : ∀ N, Monotone (Γ N)) (h0 : ∀ N, Γ N 0 = ⊥)
    (φ : ∀ N k, (V N ⧸ span ℝ (Γ N k : Set (V N))) →ₗ[ℝ] E N k)
    (hφ : ∀ N k, Function.Injective (φ N k))
    (ρ : ℕ → ℕ → ℝ) (hρ0 : ∀ N k, 0 ≤ ρ N k) (hnorm : ∀ N k y, ‖y‖ ≤ ρ N k * ‖φ N k y‖)
    (Δ : ∀ N k, Submodule ℤ (E N k)) (m : ℕ → ℕ → ℕ) (hm0 : ∀ N k, 0 < m N k)
    (hGΔ : ∀ N k, ((Γ N (k + 1)).map ((span ℝ (Γ N k : Set (V N))).mkQ.restrictScalars ℤ)).map
      ((φ N k).restrictScalars ℤ) ≤ Δ N k)
    (hsmul : ∀ N k, ∀ x ∈ Δ N k, m N k • x ∈
      ((Γ N (k + 1)).map ((span ℝ (Γ N k : Set (V N))).mkQ.restrictScalars ℤ)).map
        ((φ N k).restrictScalars ℤ))
    (σ : ℕ → ℕ → ℝ) (ρD : ℕ → ℝ) (c₁ c₂ : ℝ) (hc₁ : 0 < c₁)
    (hσ : ∀ k N, k < N → 0 ≤ σ k N ∧ σ k N ≤ exp (((k : ℝ) - N) * c₁ + c₂))
    (hρ : ∀ N k, k < N → ρ N k ≤ σ k N * ρD k)
    (hρD : Subexponential ρD)
    (h : ℕ → ℝ) (hm : ∀ N k, k < N → (m N k : ℝ) ≤ h k)
    (hh : Subexponential h)
    (lD : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (hΔ : ∀ N k, k < N → lam (Δ N k) ≤ lD k)
    (hlD : ∃ C, ∀ k, 0 ≤ lD k ∧ lD k ≤ C * exp (-c * k))
    (r : ℕ → ℝ) (a b : ℝ) (hr : ∀ k, 0 ≤ r k) (hrk : ∀ N k, k < N → gradedRank (Γ N) k ≤ r k)
    (hrank : ∀ N, ∑ k ∈ Finset.range N, r k ≤ a * N + b)
    [∀ N, Module.Free ℤ (Γ N N)] [∀ N, Module.Finite ℤ (Γ N N)]
    (hfull : ∀ N, finrank ℤ (Γ N N) = finrank ℝ (span ℝ (Γ N N : Set (V N))))
    (a' b' : ℝ) (hrankN : ∀ N, (finrank ℤ (Γ N N) : ℝ) ≤ a' * N + b') :
    ∀ᶠ N : ℕ in atTop, ∃ e : Module.Basis (Fin (finrank ℤ (Γ N N))) ℤ (Γ N N),
      ∀ i, ‖(e i : V N)‖ < 1 := by
  obtain ⟨ε, hε, hlam⟩ := zhang_theorem_1_5_lambda Γ hmono h0 φ hφ ρ hρ0 hnorm Δ m hm0 hGΔ
    hsmul σ ρD c₁ c₂ hc₁ hσ hρ hρD h hm hh lD c hc hΔ hlD r a b hr hrk hrank
  filter_upwards [hlam, eventually_mul_exp_lt_one ε hε a' b' 1 1] with N hN hN'
  refine exists_small_basis_of_lam (Γ N N) (hfull N) ?_
  have hl0 : 0 ≤ lam (Γ N N) := lam_nonneg _
  have hr0 : (0 : ℝ) ≤ finrank ℤ (Γ N N) := Nat.cast_nonneg _
  calc (finrank ℤ (Γ N N) : ℝ) * lam (Γ N N) ≤ (a' * N + b') * exp (-ε * N) :=
        mul_le_mul (hrankN N) hN hl0 (hr0.trans (hrankN N))
    _ < 1 := by simpa using hN'

end Assembly

end ArithCoh.Zhang
