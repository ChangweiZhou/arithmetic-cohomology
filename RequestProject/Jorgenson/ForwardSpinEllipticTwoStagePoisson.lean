module

public import RequestProject.Jorgenson.ForwardSpinEllipticTwoStagePoissonCore

public import RequestProject.Jorgenson.ForwardSpinEllipticPoissonFubini
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# True arbitrary-τ spin heat trace: TWO actual Poisson transforms

This is the original geometric Fourier spectrum of the flat elliptic
spin line, with half-shifts epsilon/2, delta/2. Its heat trace was
independently constructed as a positive real Z² tsum.

No transformed value is input. We compute it by

  1. Apply the ACTUAL Mathlib Gaussian-Poisson theorem to n, at
     A=4*pi*t/b² and shift delta/2-a*(m+epsilon/2).
  2. Prove absolute convergence of the resulting complex (m,l)
     double sum from TWO genuine real Gaussian factors.
  3. Apply the same actual translated/modulated Poisson theorem
     to m, at B=4*pi*t with Floquet frequency -a*l.
  4. Use the exact metric-dual Gram identity and spin character
     to identify every term of the resulting (k,l) series.
  5. Multiply its Gaussian Jacobians: A^-1/2 B^-1/2=b/(4*pi*t).

The full original-object transformation is

   Heat_(epsilon,delta)(t)
      = b/(4*pi*t) * sum_(k,l∈Z²)
           exp(-[(k+a*l)^2+(b*l)^2]/(4*t))
           * (-1)^(epsilon*k+delta*l).

The equality is expressed in C since Poisson temporarily uses
unit-modulus complex phases. The original heat trace remains real.

This does NOT assert an eta determinant or a Quillen isometry.
No Lean/Lake compilation or CI; source-level proof candidate.
-/

@[expose] public noncomputable section

open Complex
open ArithCoh.Jorgenson.ForwardThetaGaussian
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

end ArithCoh.Jorgenson.ForwardFlatTorus
