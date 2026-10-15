module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Worked examples, part 1: graph identities (Faltings 2021, §6, p.83)

The paper's graph computations for the separating-node example (one edge
`e` joining vertices `A₁, A₂` of genera `g₁, g₂`, `w_e = 0`):
`g(A₁,A₁) = −s_e·g₂²/g²`, `g(A₂,A₂) = −s_e·g₁²/g²`, whence
`c(Γ) = s_e·g₁g₂/g²` and `g(K,K) = −s_e·(g₁−g₂)²/g²` for
`K = (2g₁−1, 2g₂−1)`.

Note on the off-diagonal: the PDF prints `g(A₁,A₂) = −s_e·g₁g₂/g²`, but
this is inconsistent with the paper's own `g(K,K) = −s_e·(g₁−g₂)²/g²`
(which requires the positive sign, as the algebra below verifies). We
formalize the mathematically consistent (positive) value; the paper's
asymptotic `δ ∼ +4·s_e·g₁g₂/g` then follows and matches the printed text.
All VERIFIED by `field_simp` + `ring`.
-/

@[expose] public noncomputable section

namespace ArithCoh.Faltings.Degenerating

/-- Example 1: `c(Γ)` from the paper's graph data (`= s_e·g₁·g₂/g²`). -/
public def ex1cGamma (g1 g2 : ℕ) (s : ℝ) : ℝ :=
  s * (g1 : ℝ) * (g2 : ℝ) / ((g1 : ℝ) + (g2 : ℝ))^2

/-- Example 1: `g_Γ(K,K)` from the paper's graph data. -/
public def ex1gKK (g1 g2 : ℕ) (s : ℝ) : ℝ :=
  -s * ((g1 : ℝ) - (g2 : ℝ))^2 / ((g1 : ℝ) + (g2 : ℝ))^2

/-- The paper's graph computations for the separating node, VERIFIED.
The off-diagonal input uses the (consistent) positive sign; see above. -/
public theorem ex1_graph_identities (g1 g2 : ℕ) (s : ℝ)
    (hG : (2 : ℝ) ≤ (g1 : ℝ) + (g2 : ℝ)) :
    -((g1 : ℝ) / ((g1 : ℝ) + (g2 : ℝ)) * (-s * ((g2 : ℝ)^2 / ((g1 : ℝ) + (g2 : ℝ))^2))
      + (g2 : ℝ) / ((g1 : ℝ) + (g2 : ℝ)) * (-s * ((g1 : ℝ)^2 / ((g1 : ℝ) + (g2 : ℝ))^2)))
        = ex1cGamma g1 g2 s
    ∧ (2 * (g1 : ℝ) - 1)^2 * (-s * ((g2 : ℝ)^2 / ((g1 : ℝ) + (g2 : ℝ))^2))
        + 2 * (2 * (g1 : ℝ) - 1) * (2 * (g2 : ℝ) - 1)
          * (s * ((g1 : ℝ) * (g2 : ℝ) / ((g1 : ℝ) + (g2 : ℝ))^2))
        + (2 * (g2 : ℝ) - 1)^2 * (-s * ((g1 : ℝ)^2 / ((g1 : ℝ) + (g2 : ℝ))^2))
        = ex1gKK g1 g2 s
    ∧ ex1gKK g1 g2 s + 4 * (((g1 : ℝ) + (g2 : ℝ)) - 1) * ex1cGamma g1 g2 s + s
        = 4 * s * (g1 : ℝ) * (g2 : ℝ) / ((g1 : ℝ) + (g2 : ℝ)) := by
  have hG' : ((g1 : ℝ) + (g2 : ℝ)) ≠ 0 := by linarith
  unfold ex1cGamma ex1gKK
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

end ArithCoh.Faltings.Degenerating
