module

public import RequestProject.Jorgenson.ForwardSquareEpsteinSpectralSumCore
public import RequestProject.Jorgenson.ForwardSquareSpectralZetaDirichletCore
public import RequestProject.Jorgenson.ForwardSquareEpsteinZetaRowIdentification
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-!
# Original square Epstein zeta versus the CHECKED closed-torus spectrum

This module is the original-object normalization, not another
definition of the desired determinant value.

* The lattice series is the literal reciprocal-power sum over all
  integer pairs; its origin is zero and its absolute convergence for
  s>1 was independently derived from true Gamma/Gaussian rows.
* The positive Fourier eigenvalue index of the closed geometric
  complex-torus operator is reindexed bijectively with the punctured
  lattice, with its one harmonic zero mode removed.
* Each nonzero original eigenvalue is 4*pi² times the lattice norm.
* The checked square spectral Dirichlet identity and real-to-complex
  power conversion therefore give the literal spectral zeta on s>1.

The exact target (using the derived original row expression) is

  squareRegularizedZeta(s)
    = (4*pi²)^(-s) * squareKroneckerRowExpression(s)
    for REAL s>1.

No analytic continuation identity is installed as a hypothesis; the
left side is the already constructed actual square spectral zeta.
This remains an UNCOMPILED source candidate, per user instruction.
-/

@[expose] public noncomputable section

open Set
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardSquareEpstein

open ArithCoh.Jorgenson.ForwardFlatTorus
open ArithCoh.Jorgenson.ForwardHeatZeta
open ArithCoh.Jorgenson.ForwardThetaGaussian
open ArithCoh.Jorgenson.ForwardKronecker

/-- Complete original-operator/lattice equality for REAL s>1.
The previously CHECKED square spectral zeta is not redefined;
the actual positive Fourier spectrum is used through its
independent Dirichlet/Mellin identification. -/
theorem squareRegularizedZeta_eq_originalEpstein
    (s : ℝ) (hs : 1 < s) :
    squareRegularizedZeta (s : ℂ) =
      (4 * (Real.pi : ℂ) ^ 2) ^ (-(s : ℂ)) *
        (originalSquareEpsteinSeries s : ℂ) := by
  have hcomplex :=
    squareSpectrum_complexDirichlet_eq_real s hs
  have hreal :=
    squareSpectrum_inversePower_eq_originalEpstein s hs
  have hζ := squareRegularizedZeta_dirichlet
    (s := (s : ℂ)) (by simpa using hs)
  rw [hζ, hcomplex, hreal]
  have hp : (0 : ℝ) ≤ 4 * Real.pi ^ 2 := by positivity
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hp (-s)]
  push_cast <;> rfl

/-- MAIN SPECTRAL KRONECKER BRIDGE ON THE CONVERGENCE HALF-LINE.
It identifies the checked torus spectral zeta with the independent
zeta/Gamma/actual-row function whose finite part has been computed.
This has no supplied Epstein identity or prescribed constant. -/
theorem squareRegularizedZeta_eq_originalKroneckerRows
    (s : ℝ) (hs : 1 < s) :
    squareRegularizedZeta (s : ℂ) =
      (4 * (Real.pi : ℂ) ^ 2) ^ (-(s : ℂ)) *
        squareKroneckerRowExpression s := by
  rw [squareRegularizedZeta_eq_originalEpstein s hs,
    originalSquareEpsteinSeries_eq_rowExpression s hs]

end ArithCoh.Jorgenson.ForwardSquareEpstein
