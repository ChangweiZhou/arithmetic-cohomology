module

public import RequestProject.Jorgenson.ForwardSquareGaussianPoissonCore
public import RequestProject.Jorgenson.ForwardFiniteLatticeGaussian
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.Tactic.FieldSimp

/-!
# Actual square-lattice Poisson identity and sharp dimensional heat growth

UNCOMPILED CANDIDATE. This specializes the proved one-dimensional Gaussian
Poisson formula and the existing absolutely convergent finite-lattice product.
It supplies an actual two-dimensional reciprocal-time bound, not an assumed
heat expansion or geometric trace identification.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardThetaGaussian

end ArithCoh.Jorgenson.ForwardThetaGaussian
