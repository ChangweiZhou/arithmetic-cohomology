module

public import RequestProject.Faltings.Calculus.DivisorZetaFiniteUnion
public import Mathlib.Tactic

@[expose] public section

/-!
# Faltings 1984 pp.423-424: ALL small residue degrees

Theorem 9(b) quantifies over integer residue degrees
  1 ≤ μ < sqrt(m).
The earlier finite-union argument required an arbitrary finite index set
and assumed every possible small residue degree belonged to it.
This file CONSTRUCTS the exact finite index set from the integer cover
degree m, PROVES both directions of membership, and proves the precise
partition of ANY finite original-divisor sum by relative residue degree.

The theorem9b endpoint here no longer assumes finite support of the
residue-degree range or an unexplained completeness of an index set:
that is derived from μ²<m. The source's geometric lift, projection and
Dirichlet-series majorization, and positive base pole remain explicit.
This is NOT Theorem 9(b) about original arithmetic divisors until those
inputs are produced and the module passes a pinned-Lean check.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

/-- Exactly the positive integer relative residue degrees in Faltings
Theorem 9(b). Finite without any artificial residue-degree cutoff. -/
def smallResidueDegrees (m : ℕ) : Finset ℕ :=
  (Finset.range (m + 1)).filter (fun μ => 1 ≤ μ ∧ μ * μ < m)

/-- In particular the range up to m+1 cannot accidentally discard any
admissible residue degree: μ ≤ μ² for μ≥1. -/
theorem mem_smallResidueDegrees_iff (m μ : ℕ) :
    μ ∈ smallResidueDegrees m ↔ 1 ≤ μ ∧ μ * μ < m := by
  classical
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    have hμ : μ ≤ μ * μ := by
      simpa only [mul_one] using Nat.mul_le_mul_left μ h.1
    have hRange : μ < m + 1 := by omega
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hRange, h⟩

/-- An element of the finite index set automatically satisfies the
EXACT real numerical pole-separation hypotheses, with no square-root
rounding convention. -/
theorem smallResidueDegrees_real_bounds
    (m μ : ℕ) (h : μ ∈ smallResidueDegrees m) :
    (1 : ℝ) ≤ (μ : ℝ) ∧
      (μ : ℝ) * (μ : ℝ) < (m : ℝ) := by
  obtain ⟨hlo, hsq⟩ := (mem_smallResidueDegrees_iff m μ).mp h
  constructor
  · exact_mod_cast hlo
  · exact_mod_cast hsq

/-- ORIGINAL finite divisor counting is an EXACT partition by relative
degree. This removes the need to assume a 'finite union' as a
set-theoretic claim. We use the pinned Mathlib fibrewise sum theorem,
not an ad hoc cardinality argument.

For later infinite sums, the required separate step is summable/monotone
passage from increasing finite divisor sets to the Dirichlet series. -/
theorem smallResidueDegrees_finite_weight_partition
    {A : Type*} [DecidableEq A]
    (B : Finset A) (relativeDegree : A → ℕ)
    (weight : A → ℝ) (m : ℕ) :
    (∑ μ ∈ smallResidueDegrees m,
        ∑ a ∈ B with relativeDegree a = μ, weight a) =
      ∑ a ∈ B with
        (1 ≤ relativeDegree a ∧
          relativeDegree a * relativeDegree a < m), weight a := by
  classical
  simpa only [mem_smallResidueDegrees_iff] using
    (Finset.sum_fiberwise_eq_sum_filter
      B (smallResidueDegrees m) relativeDegree weight)

/-- The existing p.424 fixed-residue-degree pole separation now applies
to every element of the *complete* index set. The only independent
geometric hypothesis here is Riemann--Hurwitz; the strictness of the
separation is DERIVED, even for an unramified cover. -/
theorem smallResidueDegrees_strict_pole_separation
    (m : ℕ) (μ : ℕ) (d g gp r : ℝ)
    (hm : 0 < m) (hd : 0 < d) (hg : 1 ≤ g)
    (hHurwitz : (m : ℝ) * (g - 1) ≤ gp - 1)
    (hr : 0 < r) (hμ : μ ∈ smallResidueDegrees m) :
    (μ : ℝ) * arithmeticDivisorCoverPole
      (m : ℝ) (μ : ℝ) d gp r <
        arithmeticDivisorBasePole d g r := by
  have hmreal : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  obtain ⟨hl, hs⟩ := smallResidueDegrees_real_bounds m μ hμ
  exact arithmeticDivisorCoverPole_separated
    (m : ℝ) (μ : ℝ) d g gp r hmreal hl hs hd hg
    hHurwitz hr

/-- Uniform density-zero endpoint over ALL admissible integer degrees.
The earlier finiteUnion theorem already proves the analytic estimate
once the correct μ-index set and the original divisor-series inputs
are supplied; we now discharge its formerly missing degree-completeness
input, rather than inventing another zeta inequality. -/
theorem theorem9b_all_small_residue_degrees_conditional
    (m : ℕ)
    (d g gp r ρ δ : ℝ)
    (Z E : ℝ → ℝ) (Zcover Epart : ℕ → ℝ → ℝ)
    (C : ℕ → ℝ)
    (hm : 0 < m) (hd : 0 < d) (hg : 1 ≤ g)
    (hHurwitz : (m : ℝ) * (g - 1) ≤ gp - 1)
    (hr : 0 < r) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hC : ∀ μ ∈ smallResidueDegrees m, 0 ≤ C μ)
    (hPole : ∀ s, arithmeticDivisorBasePole d g r < s →
      s < arithmeticDivisorBasePole d g r + δ →
      ρ ≤ (s - arithmeticDivisorBasePole d g r) * Z s)
    (hCoverBound : ∀ μ ∈ smallResidueDegrees m, ∀ t,
      arithmeticDivisorCoverPole (m : ℝ) (μ : ℝ) d gp r < t →
      arithmeticDivisorBasePole d g r / (μ : ℝ) ≤ t →
      Zcover μ t ≤ C μ)
    (hPartMajor : ∀ μ ∈ smallResidueDegrees m, ∀ s,
      arithmeticDivisorBasePole d g r < s →
      s < arithmeticDivisorBasePole d g r + δ →
      0 ≤ Epart μ s ∧ Epart μ s ≤ Zcover μ (s / (μ : ℝ)))
    (hUnion : ∀ s, arithmeticDivisorBasePole d g r < s →
      s < arithmeticDivisorBasePole d g r + δ →
      0 ≤ E s ∧
        E s ≤ (smallResidueDegrees m).sum (fun μ => Epart μ s)) :
    ∀ ε : ℝ, 0 < ε →
      ∃ η : ℝ, 0 < η ∧ ∀ s : ℝ,
        arithmeticDivisorBasePole d g r < s →
        s < arithmeticDivisorBasePole d g r + η →
        0 ≤ E s / Z s ∧ E s / Z s < ε := by
  have hmreal : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  exact theorem9b_finiteResidueDegrees_conditional
    (smallResidueDegrees m)
    (m : ℝ) d g gp r ρ δ
    Z E Zcover Epart C hmreal hd hg hHurwitz hr
    hρ hδ
    (fun μ hμ => smallResidueDegrees_real_bounds m μ hμ)
    hC hPole hCoverBound hPartMajor hUnion

end ArithCoh.Faltings.Calculus
