import FaltingsR08CorollaryReduced

/-!
# Rank growth of `H⁰(X_K, O(nD))` (the rank hypothesis of Theorem 1.5)

From the branch's Riemann–Roch on the generic fibre
(`frrR08_rank_eventually_of_facts`, rr/FaltingsR08CorollaryReduced.lean;
its input `FaltingsZetaGenericCurveFacts` is proved for LCI curves by
`frrZetaFacts_closed`, rr/FaltingsZetaHdualClosed.lean): for `deg D_K > 0`,
`h⁰(X_K, O(nD))` grows at most linearly in `n`.

**`zhang_rank_growth`**: `h⁰(X_K, O(nD)) ≤ a n + b` for all `n`. Since
`H⁰(X, O(nD))` is a torsion-free `𝓞_K`-module whose rank is `h⁰(X_K, O(nD))`,
its `ℤ`-rank is `[K:ℚ]` times this, which gives the hypotheses `hrankN` and
`hrank` of `zhang_theorem_1_5`. That last identification is not formalized here.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Zhang

open AlgebraicGeometry NumberField ArithCoh.Curves ArithCoh.Faltings ArithCoh.Faltings.Zeta
  ArithCoh.Faltings.R08

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

/-- **Linear rank growth**: `h⁰(X_K, O(nD)) ≤ a n + b` for every `n`. -/
theorem zhang_rank_growth (hF : FaltingsZetaGenericCurveFacts C hregular hdim) (D : RR.Divisor C)
    (hDdeg : 0 < faltingsZetaDegree C hregular hdim D.1) :
    ∃ a b : ℝ, ∀ n : ℕ,
      (ArithCoh.Faltings.RiemannRochConstruction.originalHRRank C (RR.divisorSheaf C hregular hdim (n • D)) 0 : ℝ) ≤
        a * n + b := by
  obtain ⟨n₀, hn₀⟩ := frrR08_rank_eventually_of_facts C hregular hdim hF D hDdeg
  refine ⟨frrR08RedDeg C hregular hdim D, ∑ n ∈ Finset.range n₀,
    (ArithCoh.Faltings.RiemannRochConstruction.originalHRRank C (RR.divisorSheaf C hregular hdim (n • D)) 0 : ℝ),
    fun n => ?_⟩
  have hb0 : 0 ≤ ∑ n ∈ Finset.range n₀,
      (ArithCoh.Faltings.RiemannRochConstruction.originalHRRank C (RR.divisorSheaf C hregular hdim (n • D)) 0 : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have ha0 : (0 : ℝ) ≤ frrR08RedDeg C hregular hdim D * n := by positivity
  by_cases hn : n₀ ≤ n
  · have := (hn₀ n hn).2
    have : (ArithCoh.Faltings.RiemannRochConstruction.originalHRRank C (RR.divisorSheaf C hregular hdim (n • D)) 0 : ℝ) ≤
        n * frrR08RedDeg C hregular hdim D := by exact_mod_cast this
    nlinarith
  · have hmem : n ∈ Finset.range n₀ := Finset.mem_range.mpr (not_le.mp hn)
    have := Finset.single_le_sum (fun i _ => (Nat.cast_nonneg
      (ArithCoh.Faltings.RiemannRochConstruction.originalHRRank C (RR.divisorSheaf C hregular hdim (i • D)) 0) : (0:ℝ) ≤ _)) hmem
    linarith

end ArithCoh.Zhang
