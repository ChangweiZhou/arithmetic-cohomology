import RequestProject.Faltings.Degenerating.Graph.Cor3

/-!
# Faltings (2021), Corollary 3 and its Remark: the stated special cases

Specializations of `cor3_general`: Corollary 3 (`min s_e ≥ 2`, norms `≤ 1`),
the scaled Remark (`min s_e ≥ 2c`, norms `≤ c`), and the limit Remark
(`‖y' - P_s y‖ = O(c⁻¹)`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Degenerating.Graph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

namespace GenusGraph

variable {Γ : GenusGraph V E} {s : E → ℝ}

/-- The defining equation of `y'` in Corollary 3. -/
def Cor3Eq (s : E → ℝ) (b : LinearMap.BilinForm ℝ (E → ℝ)) (lam : (E → ℝ) →ₗ[ℝ] ℝ)
    (y y' : E → ℝ) : Prop :=
  y' ∈ Γ.cycles ∧ ∀ x ∈ Γ.cycles, sInner s x y' + b x y' = sInner s x y + lam x

/-- **Corollary 3** (p.74): if `min s_e ≥ 2` and `b`, `λ` have norm `≤ 1` on `X`,
then `y'` exists, is unique, and `‖y'‖ ≤ 1 + 4|E|‖y‖`, independently of `s, b, λ`. -/
theorem cor3 (hs2 : ∀ e, 2 ≤ s e) (b : LinearMap.BilinForm ℝ (E → ℝ))
    (hb : ∀ x ∈ Γ.cycles, ∀ x' ∈ Γ.cycles, |b x x'| ≤ ‖x‖ * ‖x'‖)
    (lam : (E → ℝ) →ₗ[ℝ] ℝ) (hlam : ∀ x ∈ Γ.cycles, |lam x| ≤ ‖x‖) (y : E → ℝ) :
    (∃! y', Cor3Eq (Γ := Γ) s b lam y y') ∧
    ∀ y', Cor3Eq (Γ := Γ) s b lam y y' → ‖y'‖ ≤ 1 + 4 * Fintype.card E * ‖y‖ := by
  have hs : ∀ e, 0 < s e := fun e => by linarith [hs2 e]
  have h := cor3_general (Γ := Γ) hs zero_le_one one_lt_two hs2 b
    (fun x hx x' hx' => by simpa using hb x hx x' hx') lam
    (fun x hx => by simpa using hlam x hx) y
  refine ⟨h.1, fun y' ⟨hy', heq⟩ => ?_⟩
  have h1 := h.2 y' hy' heq
  have h2 := proj_norm_le (Γ := Γ) hs y
  have h3 : ‖y'‖ ≤ ‖y' - Γ.proj s y‖ + ‖Γ.proj s y‖ := by
    simpa using norm_add_le (y' - Γ.proj s y) (Γ.proj s y)
  norm_num at h1
  linarith

/-- **Remark** after Corollary 3, scaled form: if `b`, `λ` have norm `≤ c` and
`min s_e ≥ 2c`, the same conclusion holds: `‖y' - P_s y‖ ≤ 1 + 2|E|‖y‖`. -/
theorem cor3_remark_scaled {c : ℝ} (hc : 0 < c) (hs2 : ∀ e, 2 * c ≤ s e)
    (b : LinearMap.BilinForm ℝ (E → ℝ))
    (hb : ∀ x ∈ Γ.cycles, ∀ x' ∈ Γ.cycles, |b x x'| ≤ c * ‖x‖ * ‖x'‖)
    (lam : (E → ℝ) →ₗ[ℝ] ℝ) (hlam : ∀ x ∈ Γ.cycles, |lam x| ≤ c * ‖x‖) (y : E → ℝ) :
    (∃! y', Cor3Eq (Γ := Γ) s b lam y y') ∧
    ∀ y', Cor3Eq (Γ := Γ) s b lam y y' →
      ‖y' - Γ.proj s y‖ ≤ 1 + 2 * Fintype.card E * ‖y‖ := by
  have hs : ∀ e, 0 < s e := fun e => by linarith [hs2 e]
  have h := cor3_general (Γ := Γ) hs hc.le (by linarith) hs2 b hb lam hlam y
  refine ⟨h.1, fun y' ⟨hy', heq⟩ => ?_⟩
  have h1 := h.2 y' hy' heq
  have h2 := proj_norm_le (Γ := Γ) hs y
  have : 2 * c - c = c := by ring
  have h3 : c * (1 + ‖Γ.proj s y‖) / c = 1 + ‖Γ.proj s y‖ := by field_simp
  rw [this, h3] at h1
  linarith

/-- **Remark**, limit form: with `b`, `λ` of norm `≤ 1` and `min s_e ≥ 2c`
(`c ≥ 1`), `‖y' - P_s y‖ ≤ (1 + 2|E|‖y‖)/(2c - 1) = O(c⁻¹)`: `y'` converges to
the `s`-orthogonal projection of `y`. -/
theorem cor3_remark_limit {c : ℝ} (hc : 1 ≤ c) (hs2 : ∀ e, 2 * c ≤ s e)
    (b : LinearMap.BilinForm ℝ (E → ℝ))
    (hb : ∀ x ∈ Γ.cycles, ∀ x' ∈ Γ.cycles, |b x x'| ≤ ‖x‖ * ‖x'‖)
    (lam : (E → ℝ) →ₗ[ℝ] ℝ) (hlam : ∀ x ∈ Γ.cycles, |lam x| ≤ ‖x‖) (y : E → ℝ)
    (y' : E → ℝ) (hy' : Cor3Eq (Γ := Γ) s b lam y y') :
    ‖y' - Γ.proj s y‖ ≤ (1 + 2 * Fintype.card E * ‖y‖) / (2 * c - 1) := by
  have hs : ∀ e, 0 < s e := fun e => by linarith [hs2 e]
  have h := cor3_general (Γ := Γ) hs zero_le_one (by linarith) hs2 b
    (fun x hx x' hx' => by simpa using hb x hx x' hx') lam
    (fun x hx => by simpa using hlam x hx) y
  have h1 := h.2 y' hy'.1 hy'.2
  have h2 := proj_norm_le (Γ := Γ) hs y
  rw [one_mul] at h1
  exact h1.trans (div_le_div_of_nonneg_right (by linarith) (by linarith))

end GenusGraph

end ArithCoh.Faltings.Degenerating.Graph
