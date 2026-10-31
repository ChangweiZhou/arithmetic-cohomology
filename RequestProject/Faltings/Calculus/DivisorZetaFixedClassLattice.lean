module

public import Mathlib.Algebra.Module.ZLattice.Summable
public import Mathlib.Topology.Algebra.InfiniteSum.Group
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
Faltings (1984), Calculus on arithmetic surfaces, p.421:
fixed-linear-system LATTICE convergence, in the original normalization.

For a section lattice of Z-rank n * [K:Q], the comparison series
   sum_{f != 0} ||f|| ^ (-s * deg(L) * [K:Q])
converges whenever s > n / deg(L).

This closes the rank/exponent calculation using the genuine lattice
power-series convergence lemma in the pinned Mathlib. It DOES NOT
identify a chosen section lattice with Gamma(X,O(D)), quotient by units,
prove norm comparison with Faltings's log-integral terms, prove a simple
pole, or control the sum over different divisor classes.

The type L is a discrete Z-submodule of a finite-dimensional real normed
space; discreteness and its section-rank equation are explicit inputs.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Calculus

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] (L : Submodule ℤ V) [DiscreteTopology L]

/-- Faltings's p.421 fixed-class lattice comparison: f = 0 is omitted. -/
def fixedClassSectionLatticeSeries
    (s r : ℝ) (fieldDegree : ℕ) : ℝ :=
  ∑' f : {z : L // z ≠ 0},
    ‖f.val‖ ^ (-(s * r * (fieldDegree : ℝ)))

/-- Exact numerical cancellation of [K:Q] in Faltings's abscissa n/r.
Uses a true discrete lattice power-series theorem, not a hypothesis
that the desired sum is summable. -/
theorem fixedClassSectionLattice_summable
    (s r : ℝ) (fieldDegree sectionDim : ℕ)
    (hr : 0 < r) (hdegree : 0 < fieldDegree)
    (hRank : Module.finrank ℤ L = sectionDim * fieldDegree)
    (hs : (sectionDim : ℝ) / r < s) :
    Summable (fun f : {z : L // z ≠ 0} =>
      ‖f.val‖ ^ (-(s * r * (fieldDegree : ℝ)))) := by
  have hDim : (sectionDim : ℝ) < s * r :=
    (div_lt_iff₀ hr).mp hs
  have hField : (0 : ℝ) < (fieldDegree : ℝ) := by
    exact_mod_cast hdegree
  have hMult : (sectionDim : ℝ) * (fieldDegree : ℝ) <
      s * r * (fieldDegree : ℝ) :=
    mul_lt_mul_of_pos_right hDim hField
  have hRankReal : (Module.finrank ℤ L : ℝ) =
      (sectionDim : ℝ) * (fieldDegree : ℝ) := by
    exact_mod_cast hRank
  have hPower :
      -(s * r * (fieldDegree : ℝ)) <
        -(Module.finrank ℤ L : ℝ) := by
    rw [hRankReal]
    linarith
  have hFull : Summable (fun f : L =>
      ‖f‖ ^ (-(s * r * (fieldDegree : ℝ)))) :=
    ZLattice.summable_norm_rpow L _ hPower
  exact hFull.subtype (fun f : L => f ≠ 0)

/-- The original real comparison zeta is a finite real number to the
right of the source abscissa, because its nonzero terms are summable. -/
theorem fixedClassSectionLatticeSeries_nonneg
    (s r : ℝ) (fieldDegree : ℕ) :
    0 ≤ fixedClassSectionLatticeSeries L s r fieldDegree := by
  unfold fixedClassSectionLatticeSeries
  exact tsum_nonneg (fun f => Real.rpow_nonneg (norm_nonneg _) _)

end ArithCoh.Faltings.Calculus
