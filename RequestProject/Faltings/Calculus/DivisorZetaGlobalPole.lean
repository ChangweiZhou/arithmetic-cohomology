module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.Order

@[expose] public section

/-!
Faltings (1984), Calculus on arithmetic surfaces, pp.421-422:
the GLOBAL leading pole of the arithmetic divisor Dirichlet series.

Reverse direction: assuming that each fixed divisor class has a
right-hand simple-pole limit and that the renormalized class
contributions admit ONE summable uniform dominating family,
the global renormalized divisor zeta converges to the sum of residues.

The proof uses the pinned Mathlib Tannery (infinite-series dominated
convergence) theorem and derives positivity from one genuinely
positive fixed-class residue. It does not assume the global result.

To instantiate on the original arithmetic curve, prove:
  (1) the fixed-class simple-pole/residue estimate on p.421;
  (2) the uniform summable bound from the p.422 negative quadratic
      class-height inequality and Mordell-Weil/class-group lattice;
  (3) the fixed-class decomposition of actual positive divisors,
      including the -2-curve and finite-index choices on p.421.

This is about the effective arithmetic-divisor Dirichlet series,
not spectral/heat zeta. The analytic prerequisites are explicit.
-/

set_option autoImplicit false
noncomputable section

open Filter Topology
open scoped Topology

namespace ArithCoh.Faltings.Calculus

/-- Reverse conditional endpoint of Faltings 1984 Theorem 8:
the positive global residue is the sum of the local class residues.

The uniform envelope is required at the original right-hand filter,
not just for each class with a class-dependent neighbourhood.
The latter weaker condition would be insufficient for Tannery's
theorem and is an important unproved uniformity requirement in
Faltings's printed p.421 argument. -/
theorem divisorZeta_global_positive_residue_of_classwise
    {Class : Type*}
    (classSeries : Class → ℝ → ℝ)
    (residue envelope : Class → ℝ)
    (sigma : ℝ)
    (hEnvelope : Summable envelope)
    (hClassLimit : ∀ c : Class,
      Tendsto (fun s : ℝ => (s - sigma) * classSeries c s)
        (𝓝[>] sigma) (𝓝 (residue c)))
    (hUniform : ∀ᶠ s : ℝ in 𝓝[>] sigma,
      ∀ c : Class,
        ‖(s - sigma) * classSeries c s‖ ≤ envelope c)
    (hResidueNonneg : ∀ c, 0 ≤ residue c)
    (hResidueLe : ∀ c, residue c ≤ envelope c)
    (hOnePositive : ∃ c, 0 < residue c) :
    Tendsto (fun s : ℝ =>
      (s - sigma) * (∑' c : Class, classSeries c s))
      (𝓝[>] sigma) (𝓝 (∑' c : Class, residue c)) ∧
      0 < ∑' c : Class, residue c := by
  have hResidueSummable : Summable residue :=
    Summable.of_nonneg_of_le hResidueNonneg hResidueLe hEnvelope
  have hTannery :
      Tendsto (fun s : ℝ =>
        ∑' c : Class, (s - sigma) * classSeries c s)
        (𝓝[>] sigma) (𝓝 (∑' c : Class, residue c)) :=
    tendsto_tsum_of_dominated_convergence
      hEnvelope hClassLimit hUniform
  constructor
  · simpa only [tsum_mul_left] using hTannery
  · obtain ⟨c, hc⟩ := hOnePositive
    exact Summable.tsum_pos hResidueSummable hResidueNonneg c hc

end ArithCoh.Faltings.Calculus
