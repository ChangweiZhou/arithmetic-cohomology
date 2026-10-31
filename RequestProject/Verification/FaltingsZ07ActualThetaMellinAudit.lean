module

public import RequestProject.Faltings.Calculus.DivisorZetaActualLatticeMellin
public import RequestProject.Faltings.Calculus.DivisorZetaLatticeThetaTail
public import RequestProject.Faltings.Calculus.DivisorZetaThetaMellinEntireTail
public import RequestProject.Faltings.Calculus.DivisorZetaThetaTailContinuity
public import RequestProject.Faltings.Calculus.DivisorZetaActualEpsteinRegularTail

@[expose] public section

/-!
Faltings (1984) §8 p.421, new reverse producer focused kernel audit.
Every imported module has been COMMITTED, but THIS AUDIT HAS NOT BEEN
RUN against the pinned Lean toolchain and Mathlib.

Order for isolated verification, <=280s per job:
  DivisorZetaActualLatticeMellin
  DivisorZetaLatticeThetaTail
  DivisorZetaThetaMellinEntireTail
  DivisorZetaThetaTailContinuity
  DivisorZetaActualEpsteinRegularTail
  FaltingsZ07ActualThetaMellinAudit

The audit is NOT imported into the original Faltings umbrella.
No large imports, GitHub Actions, full build, or main merge.
It checks that:
  - Mellin/Dirichlet equality on an ACTUAL discrete lattice is
    derived using pinned `hasSum_mellin_pi_mul`, rather than hMellin;
  - positive shortest-vector separation yields exponential theta decay;
  - theta is continuous on t>0 by uniform Gaussian domination;
  - the large theta Mellin transform is holomorphic on all complex z;
  - the ACTUAL two-theta regularized part is continuous at N>0;
  - a positive Epstein pole then follows conditionally from ONE
    genuinely missing small-t theta/Mellin splitting identity,
    with no abstract hRegular/hTail/hFactor premise.

A theorem does not count as kernel-certified until all these
`#print axioms` commands execute successfully in Lean.
-/

#check hasSum_mellin_pi_mul
#check ZLattice.summable_norm_rpow
#check continuousOn_tsum
#check mellin_differentiableAt_of_isBigO_rpow_exp

#print axioms ArithCoh.Faltings.Calculus.nonzeroLatticeGaussianTheta_summable
#print axioms ArithCoh.Faltings.Calculus.nonzeroLatticeMellin_power_summable
#print axioms ArithCoh.Faltings.Calculus.nonzeroLatticeGaussianTheta_hasSum_Mellin
#print axioms ArithCoh.Faltings.Calculus.discrete_ZLattice_exists_positive_minimum_norm
#print axioms ArithCoh.Faltings.Calculus.discreteLattice_gaussian_tail_pointwise
#print axioms ArithCoh.Faltings.Calculus.nonzeroLatticeThetaReal_exponential_tail
#print axioms ArithCoh.Faltings.Calculus.nonzeroLatticeThetaLargeTail_isBigO_at_zero
#print axioms ArithCoh.Faltings.Calculus.nonzeroLatticeThetaLargeTail_isBigO_atTop
#print axioms ArithCoh.Faltings.Calculus.nonzeroLatticeThetaReal_continuousOn_Ici
#print axioms ArithCoh.Faltings.Calculus.nonzeroLatticeThetaReal_continuousOn_Ioi
#print axioms ArithCoh.Faltings.Calculus.nonzeroLatticeThetaLargeTail_locallyIntegrable
#print axioms ArithCoh.Faltings.Calculus.nonzeroLatticeThetaLargeTail_Mellin_entire_actual
#print axioms ArithCoh.Faltings.Calculus.actualEpsteinMellinRegularPart_continuousAt
#print axioms ArithCoh.Faltings.Calculus.actualEpsteinMellinRegularPart_tendsto
#print axioms ArithCoh.Faltings.Calculus.epstein_positive_pole_of_actual_Mellin_regular_part
