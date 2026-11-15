import RequestProject.Faltings.Degenerating.Graph.Theorem7
import RequestProject.Faltings.Degenerating.Graph.TwoVertex
import RequestProject.Faltings.TwoVertexGreen
import RequestProject.Faltings.OneLoopDelta

/-!
# Faltings (2021), the two worked examples of p.83

* Separating node (`twoV g₁ g₂`, `g = g₁ + g₂`): `w = 0`,
  `g_Γ(A₁,A₁) = -s g₂²/g²`, `g_Γ(A₂,A₂) = -s g₁²/g²`,
  `g_Γ(A₁,A₂) = +s g₁ g₂/g²` (the paper prints `-`), `c(Γ) = s g₁ g₂/g²`,
  `g_Γ(K,K) = -s (g₁-g₂)²/g²`, and `rhs7 = 4 s g₁ g₂/g`.
  The printed sign violates the normalization `Σ μ′ g_Γ(A₁,·) = 0` and would
  give `g_Γ(K,K) = -s(4g₁g₂ - g)²/g²` instead of the printed value.
* Non-separating node (`loopG g₀`, one vertex with a loop, `g = g₀ + 1`):
  `w = 1`, `g_Γ(v,v) = 0`, `c(Γ) = 0`, `g_Γ(K,K) = 0`, `rhs7 = (4g-1)s/(3g)`.

Both agree with the older repo models `twoVertexGreen`,
`twoVertexDeltaExpression` and `oneLoopDeltaLinear`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Degenerating.Graph

open ArithCoh.Faltings ArithCoh.Faltings.Degeneration
open ArithCoh.Parshin ArithCoh.Parshin.Envelope ArithCoh.Parshin.PrymCommonCover

namespace TwoV

variable {g₁ g₂ : ℕ} {s : Unit → ℝ}

/-- **Separating example** (p.83), all terms. -/
theorem separating (hs : ∀ e, 0 < s e) (hg : 0 < g₁ + g₂) :
    (twoV g₁ g₂).genusTotal = g₁ + g₂ ∧ (twoV g₁ g₂).weight s () = 0 ∧
    (twoV g₁ g₂).gG s 0 0 = -(s () * g₂ ^ 2 / (g₁ + g₂) ^ 2) ∧
    (twoV g₁ g₂).gG s 1 1 = -(s () * g₁ ^ 2 / (g₁ + g₂) ^ 2) ∧
    (twoV g₁ g₂).gG s 0 1 = s () * g₁ * g₂ / (g₁ + g₂) ^ 2 ∧
    (twoV g₁ g₂).gG s 1 0 = s () * g₁ * g₂ / (g₁ + g₂) ^ 2 ∧
    (twoV g₁ g₂).cGam s = s () * g₁ * g₂ / (g₁ + g₂) ^ 2 ∧
    (twoV g₁ g₂).gKK s = -(s () * ((g₁ : ℝ) - g₂) ^ 2 / (g₁ + g₂) ^ 2) ∧
    (twoV g₁ g₂).rhs7 s = 4 * s () * g₁ * g₂ / (g₁ + g₂) := by
  have hg' : (0 : ℝ) < g₁ + g₂ := by exact_mod_cast hg
  refine ⟨genusTotal, weight hs, ?_, ?_, ?_, ?_, cGam hs hg, gKK hs hg, ?_⟩
  · rw [gG hs hg]; rfl
  · rw [gG hs hg]; rfl
  · rw [gG hs hg]; rfl
  · rw [gG hs hg]; rfl
  · simp only [GenusGraph.rhs7, gKK hs hg, cGam hs hg, genusTotal, weight hs,
      Finset.univ_unique, Finset.sum_singleton]
    push_cast
    field_simp
    ring

/-- **Sign error 1** (p.83): with the printed off-diagonal `-s g₁ g₂/g²` the
row `g_Γ(A₁,·)` is not `μ′`-normalized (when `g₁, g₂ ≥ 1`). -/
theorem printed_sign_not_normalized (hs : ∀ e, 0 < s e) (h1 : 1 ≤ g₁) (h2 : 1 ≤ g₂) :
    (twoV g₁ g₂).muPrime s 0 * (-(s () * g₂ ^ 2 / (g₁ + g₂) ^ 2)) +
      (twoV g₁ g₂).muPrime s 1 * (-(s () * g₁ * g₂ / (g₁ + g₂) ^ 2)) ≠ 0 := by
  obtain ⟨m0, m1⟩ := muPrime (g₁ := g₁) (g₂ := g₂) hs
  have a : (1 : ℝ) ≤ g₁ := by exact_mod_cast h1
  have b : (1 : ℝ) ≤ g₂ := by exact_mod_cast h2
  have ht := hs ()
  rw [m0, m1]
  have : (g₁ : ℝ) / (g₁ + g₂) * -(s () * g₂ ^ 2 / (g₁ + g₂) ^ 2) +
      g₂ / (g₁ + g₂) * -(s () * g₁ * g₂ / (g₁ + g₂) ^ 2) =
      -(2 * s () * g₁ * g₂ ^ 2 / (g₁ + g₂) ^ 3) := by
    field_simp; ring
  rw [this, neg_ne_zero]
  positivity

/-- With the printed sign, the `K`-energy would be `-s(4g₁g₂ - g)²/g²`. -/
theorem printed_sign_KK (t : ℝ) :
    (2 * (g₁ : ℝ) - 1) ^ 2 * (-(t * g₂ ^ 2 / (g₁ + g₂) ^ 2)) +
      2 * (2 * g₁ - 1) * (2 * g₂ - 1) * (-(t * g₁ * g₂ / (g₁ + g₂) ^ 2)) +
      (2 * g₂ - 1) ^ 2 * (-(t * g₁ ^ 2 / (g₁ + g₂) ^ 2)) =
      -(t * (4 * g₁ * g₂ - (g₁ + g₂)) ^ 2 / (g₁ + g₂) ^ 2) := by
  ring

/-- For `g₁ = g₂ = 1`, `t = 1` the printed sign gives `-1`, not the printed `0`. -/
example : -((1:ℝ) * (4 * 1 * 1 - (1 + 1)) ^ 2 / (1 + 1) ^ 2) ≠
    -(1 * ((1:ℝ) - 1) ^ 2 / (1 + 1) ^ 2) := by norm_num

/-- Agreement with the older repo model `twoVertexGreen` (`false ↦ 0`, `true ↦ 1`). -/
theorem gG_eq_twoVertexGreen (hs : ∀ e, 0 < s e) (hg : 0 < g₁ + g₂) (i j : Fin 2) :
    (twoV g₁ g₂).gG s i j = twoVertexGreen (s ()) g₁ g₂ (i = 1) (j = 1) := by
  rw [gG hs hg]
  fin_cases i <;> fin_cases j <;> simp [G, twoVertexGreen] <;> ring

theorem rhs7_eq_twoVertexDeltaExpression (hs : ∀ e, 0 < s e) (hg : 0 < g₁ + g₂) :
    (twoV g₁ g₂).rhs7 s = twoVertexDeltaExpression (s ()) g₁ g₂ := by
  have hg' : ((g₁ : ℝ) + g₂) ≠ 0 := by
    have : (0 : ℝ) < g₁ + g₂ := by exact_mod_cast hg
    exact this.ne'
  rw [(separating hs hg).2.2.2.2.2.2.2.2, twoVertexDeltaExpression_eq _ _ _ hg']

end TwoV

/-- One vertex of genus `g₀` with one loop. -/
def loopG (g₀ : ℕ) : GenusGraph Unit Unit where
  src := fun _ => ()
  dst := fun _ => ()
  genus := fun _ => g₀
  conn := fun _ _ => .refl _

namespace LoopG

variable {g₀ : ℕ} {s : Unit → ℝ}

theorem genusTotal : (loopG g₀).genusTotal = g₀ + 1 := by
  have h := (loopG g₀).finrank_cycles_add_card
  rw [Fintype.card_unit] at h
  unfold GenusGraph.genusTotal
  simp only [Finset.univ_unique, Finset.sum_singleton]
  change g₀ + _ = g₀ + 1
  omega

/-- **Non-separating example** (p.83), all terms. -/
theorem nonseparating (hs : ∀ e, 0 < s e) :
    (loopG g₀).weight s () = 1 ∧ (loopG g₀).gG s () () = 0 ∧ (loopG g₀).cGam s = 0 ∧
    (loopG g₀).canon () = 2 * ((g₀ + 1 : ℕ) : ℝ) - 2 ∧ (loopG g₀).gKK s = 0 ∧
    (loopG g₀).rhs7 s = (4 * ((g₀ + 1 : ℕ) : ℝ) - 1) / (3 * ((g₀ + 1 : ℕ) : ℝ)) * s () := by
  have hgt : 0 < (loopG g₀).genusTotal := by rw [genusTotal]; omega
  have hw : (loopG g₀).weight s () = 1 := (loopG g₀).weight_loop hs rfl
  have hμ := (loopG g₀).muPrime_sum hs hgt
  have hG : (loopG g₀).gG s () = 0 := by
    refine (GenusGraph.green_unique hs hμ () 0 (fun v => ?_) (by simp)).symm
    simp only [Finset.univ_unique, Finset.sum_singleton] at hμ
    simp [laplacian, divergence, current, gradient, vertexCharge, hμ]
  have hG' : (loopG g₀).gG s () () = 0 := by rw [hG]; rfl
  have hval : (loopG g₀).val () = 2 := by simp [GenusGraph.val, loopG]
  have hK : (loopG g₀).canon () = 2 * ((g₀ + 1 : ℕ) : ℝ) - 2 := by
    simp only [GenusGraph.canon, hval]; simp [loopG]; ring
  have hc : (loopG g₀).cGam s = 0 := by simp [GenusGraph.cGam, hG']
  have hKK : (loopG g₀).gKK s = 0 := by simp [GenusGraph.gKK, hG']
  refine ⟨hw, hG', hc, hK, hKK, ?_⟩
  simp only [GenusGraph.rhs7, hKK, hc, hw, genusTotal, Finset.univ_unique, Finset.sum_singleton]
  have : ((g₀ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp; ring

theorem rhs7_eq_oneLoopDeltaLinear (hs : ∀ e, 0 < s e) :
    (loopG g₀).rhs7 s = oneLoopDeltaLinear ((g₀ + 1 : ℕ) : ℝ) (s ()) := by
  rw [(nonseparating hs).2.2.2.2.2, oneLoopDeltaLinear_eq _ _ (by positivity)]

end LoopG

end ArithCoh.Faltings.Degenerating.Graph
