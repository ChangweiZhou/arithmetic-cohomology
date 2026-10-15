module

public import RequestProject.Faltings.Degenerating.Examples_Graph

/-!
# Worked examples, part 2: asymptotics (Faltings 2021, §6, p.83)

Deductions from the verified graph identities:

* Example 1 (separating node): `δ(C_s) = 4·s_e·g₁g₂/g + O(1)`,
  matching the paper's stated asymptotic `4·s_e·g₁g₂/g` (p.83).
  (The PDF prints `g(A₁,A₂) = −s_e·g₁g₂/g²`, but the positive sign is
  required for the paper's own `g(K,K)`; see `Examples_Graph`.)
* Example 2 (irreducible nodal): `δ(C_s) = −6·log(s_e) + (4g−1)/(3g)·s_e
  + O(1)`, matching the paper's stated conclusion exactly.
-/

@[expose] public noncomputable section

namespace ArithCoh.Faltings.Degenerating

/-- Example 1 combined with Theorem 7's shape: `δ = +4·s·g₁g₂/g + O(1)`.
PROVED, matching the paper. -/
public theorem ex1_delta_asymptotic (g1 g2 : ℕ) (hG : (2 : ℝ) ≤ (g1 : ℝ) + (g2 : ℝ))
    (s : ℝ) (δval logDetYval C C0 : ℝ) (_hC0 : 0 ≤ C0)
    (hthm7 : |δval - (-6 * logDetYval + ex1gKK g1 g2 s
        + 4 * (((g1 : ℝ) + (g2 : ℝ)) - 1) * ex1cGamma g1 g2 s + s)| ≤ C)
    (hlog : |logDetYval| ≤ C0) :
    |δval - 4 * s * (g1 : ℝ) * (g2 : ℝ) / ((g1 : ℝ) + (g2 : ℝ))|
      ≤ C + 6 * C0 := by
  obtain ⟨_, _, h3⟩ := ex1_graph_identities g1 g2 s hG
  have heq : (-6 * logDetYval + ex1gKK g1 g2 s
      + 4 * (((g1 : ℝ) + (g2 : ℝ)) - 1) * ex1cGamma g1 g2 s + s)
      = -6 * logDetYval + 4 * s * (g1 : ℝ) * (g2 : ℝ) / ((g1 : ℝ) + (g2 : ℝ)) := by
    linarith [h3]
  rw [heq] at hthm7
  have htri := abs_sub_le δval
    (-6 * logDetYval + 4 * s * (g1 : ℝ) * (g2 : ℝ) / ((g1 : ℝ) + (g2 : ℝ)))
    (4 * s * (g1 : ℝ) * (g2 : ℝ) / ((g1 : ℝ) + (g2 : ℝ)))
  have h6 : |(-6 * logDetYval + 4 * s * (g1 : ℝ) * (g2 : ℝ) / ((g1 : ℝ) + (g2 : ℝ)))
      - 4 * s * (g1 : ℝ) * (g2 : ℝ) / ((g1 : ℝ) + (g2 : ℝ))|
      = 6 * |logDetYval| := by
    have hrw : (-6 * logDetYval + 4 * s * (g1 : ℝ) * (g2 : ℝ) / ((g1 : ℝ) + (g2 : ℝ)))
        - 4 * s * (g1 : ℝ) * (g2 : ℝ) / ((g1 : ℝ) + (g2 : ℝ))
        = (-6) * logDetYval := by ring
    rw [hrw, abs_mul, abs_of_neg (by norm_num : (-6 : ℝ) < 0)]
    ring
  have hnn := abs_nonneg logDetYval
  linarith [hthm7, htri, h6, hlog, hnn]

/-- Example 2: with `g(v,v) = 0`, `w_e = 1`, Theorem 7's RHS is
`−6·log|det Y| + (4g−1)/(3g)·s_e`. PROVED. -/
public theorem ex2_rhs (g : ℕ) (hg : 2 ≤ g) (s logDet : ℝ) :
    -6 * logDet + 0 + 4 * ((g : ℝ) - 1) * 0 + s
      + ((g : ℝ) - 1) / (3 * (g : ℝ)) * ((1 : ℝ)^2 * s)
      = -6 * logDet + (4 * (g : ℝ) - 1) / (3 * (g : ℝ)) * s := by
  have hg' : (g : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : g ≠ 0)
  field_simp
  ring

/-- Example 2 combined: `δ(C_s) = −6·log(s_e) + (4g−1)/(3g)·s_e + O(1)`.
PROVED. Matches the paper. -/
public theorem ex2_delta_asymptotic (g : ℕ) (_hg : 2 ≤ g) (s : ℝ)
    (δval logDetYval C C0 : ℝ) (_hC0 : 0 ≤ C0)
    (hthm7 : |δval - (-6 * logDetYval + (4 * (g : ℝ) - 1) / (3 * (g : ℝ)) * s)| ≤ C)
    (hlog : |logDetYval - Real.log s| ≤ C0) :
    |δval - (-6 * Real.log s + (4 * (g : ℝ) - 1) / (3 * (g : ℝ)) * s)|
      ≤ C + 6 * C0 := by
  have htri := abs_sub_le δval
    (-6 * logDetYval + (4 * (g : ℝ) - 1) / (3 * (g : ℝ)) * s)
    (-6 * Real.log s + (4 * (g : ℝ) - 1) / (3 * (g : ℝ)) * s)
  have h6 : |(-6 * logDetYval + (4 * (g : ℝ) - 1) / (3 * (g : ℝ)) * s)
      - (-6 * Real.log s + (4 * (g : ℝ) - 1) / (3 * (g : ℝ)) * s)|
      = 6 * |logDetYval - Real.log s| := by
    have hrw : (-6 * logDetYval + (4 * (g : ℝ) - 1) / (3 * (g : ℝ)) * s)
        - (-6 * Real.log s + (4 * (g : ℝ) - 1) / (3 * (g : ℝ)) * s)
        = (-6) * (logDetYval - Real.log s) := by ring
    rw [hrw, abs_mul, abs_of_neg (by norm_num : (-6 : ℝ) < 0)]
    ring
  have hnn := abs_nonneg (logDetYval - Real.log s)
  linarith [hthm7, htri, h6, hlog, hnn]

end ArithCoh.Faltings.Degenerating
