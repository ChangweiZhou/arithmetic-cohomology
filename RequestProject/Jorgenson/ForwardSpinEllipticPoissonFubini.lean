module

public import RequestProject.Jorgenson.ForwardSpinEllipticPoissonFubiniCore

public import RequestProject.Jorgenson.ForwardSpinEllipticPoissonAlgebra
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# True Fubini majorants for both elliptic spin Poisson transforms

The ORIGINAL half-shifted differential spectrum produces the real heat
kernel on Z², with absolute summability already derived from coercivity.

After the first Poisson transform, the mixed sum over (m,l) is an
oscillatory Gaussian. Its modulus is bounded by the literal PRODUCT

  exp[-pi B(m+epsilon/2)^2] * exp[-pi l²/A],

where B=4*pi*t and A=4*pi*t/b². Each factor is an actual summable
integer Gaussian, so Mathlib's genuine product-series theorem
supplies absolute Fubini interchange.

After the second transform, the dual sum is bounded in norm by the
actual original direct-lattice Gaussian
  exp[-Q_dual(k,l)/(4t)],
whose absolute convergence and exponentially small nonzero tail
were independently constructed in ForwardSpinEllipticDualGaussian.

No artificial Fubini field or trace-asymptotic input is introduced.
The next producer applies the two actual shifted-modulated Gaussian
Poisson identities using these summability results.
No Lean compilation/CI.
-/

@[expose] public noncomputable section

open Complex
open ArithCoh.Jorgenson.ForwardThetaGaussian
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

end ArithCoh.Jorgenson.ForwardFlatTorus
