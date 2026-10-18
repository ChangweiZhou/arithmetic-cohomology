module

public import RequestProject.Jorgenson.ForwardSquareEpsteinOriginalSpectrumIndex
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

/-- The actual original square Epstein series is the punctured
integral lattice tsum. This uses the independently proved total
summability, then removes its mathematically zero origin term. -/
theorem originalSquareEpsteinSeries_eq_punctured
    (s : ℝ) (hs : 1 < s) :
    originalSquareEpsteinSeries s =
      ∑' p : {p : ℤ × ℤ // p ≠ (0,0)},
        originalSquareEpsteinKernel s p.val := by
  let T : Set (ℤ × ℤ) := {p | p ≠ (0,0)}
  have hsum := originalSquareEpsteinKernel_summable s hs
  have hsplit := hsum.tsum_subtype_add_tsum_subtype_compl T
  have hzero :
      (∑' p : ↥(Tᶜ : Set (ℤ × ℤ)), originalSquareEpsteinKernel s p.val) = 0 := by
    refine (tsum_congr fun p => ?_).trans tsum_zero
    have hp : p.val = (0,0) := by
      have hnp : p.val ∉ T := p.property
      simpa only [T, Set.mem_setOf_eq, ne_eq, not_not] using hnp
    simpa only [hp] using
      originalSquareEpsteinKernel_at_origin s (lt_trans zero_lt_one hs)
  rw [hzero, add_zero] at hsplit
  simpa only [originalSquareEpsteinSeries, T] using hsplit.symm

/-- The ORIGINAL spectral positive-mode Dirichlet sum is the
actual full Epstein integral lattice, times its eigenvalue
normalization. No eta/Kronecker value is used. -/
theorem squareSpectrum_inversePower_eq_originalEpstein
    (s : ℝ) (hs : 1 < s) :
    (∑' k : PositiveIndex squareEigenvalue,
        1 / (squareEigenvalue k.val) ^ s) =
      (4 * Real.pi ^ 2) ^ (-s) * originalSquareEpsteinSeries s := by
  let C : ℝ := (4 * Real.pi ^ 2) ^ (-s)
  have hterm (k : PositiveIndex squareEigenvalue) :
      1 / (squareEigenvalue k.val) ^ s =
        C * originalSquareEpsteinKernel s
          (squareFrequencyPairEquiv k.val) :=
    squarePositiveIndex_inversePower_normalization s k
  have hreindex :
      (∑' k : PositiveIndex squareEigenvalue,
        originalSquareEpsteinKernel s
          (squareFrequencyPairEquiv k.val)) =
      (∑' p : {p : ℤ × ℤ // p ≠ (0,0)},
        originalSquareEpsteinKernel s p.val) :=
    squarePositiveIndexPairEquiv.tsum_eq
      (fun p : {p : ℤ × ℤ // p ≠ (0,0)} =>
        originalSquareEpsteinKernel s p.val)
  calc
    (∑' k : PositiveIndex squareEigenvalue,
      1 / (squareEigenvalue k.val) ^ s) =
        (∑' k : PositiveIndex squareEigenvalue,
          C * originalSquareEpsteinKernel s
            (squareFrequencyPairEquiv k.val)) :=
      tsum_congr hterm
    _ = C * (∑' k : PositiveIndex squareEigenvalue,
        originalSquareEpsteinKernel s
          (squareFrequencyPairEquiv k.val)) := by
      rw [tsum_mul_left]
    _ = C * (∑' p : {p : ℤ × ℤ // p ≠ (0,0)},
        originalSquareEpsteinKernel s p.val) := by rw [hreindex]
    _ = (4 * Real.pi ^ 2) ^ (-s) *
          originalSquareEpsteinSeries s := by
      rw [← originalSquareEpsteinSeries_eq_punctured s hs]

/-- Original **COMPLEX** square Fourier Dirichlet sum equals its
actual real positive inverse-power sum on s>1. This is solely
Mathlib real/complex power compatibility at positive eigenvalues. -/
theorem squareSpectrum_complexDirichlet_eq_real (s : ℝ) :
    (∑' k : PositiveIndex squareEigenvalue,
      (squareEigenvalue k.val : ℂ) ^ (-(s : ℂ))) =
    (((∑' k : PositiveIndex squareEigenvalue,
      1 / (squareEigenvalue k.val) ^ s : ℝ)) : ℂ) := by
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro k
  have hpos :
      0 ≤ squareEigenvalue k.val :=
    (flatTorusSpectralControl 0 1 one_ne_zero).eigenvalue_nonneg k.val
  rw [show (-(s : ℂ)) = ((-s : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow hpos (-s), Real.rpow_neg hpos, one_div]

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
    squareSpectrum_complexDirichlet_eq_real s
  have hreal :=
    squareSpectrum_inversePower_eq_originalEpstein s hs
  have hζ := squareRegularizedZeta_dirichlet
    (s := (s : ℂ)) (by simpa using hs)
  rw [hζ, hcomplex, hreal]
  have hp : (0 : ℝ) ≤ 4 * Real.pi ^ 2 := by positivity
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hp (-s)]
  push_cast
  rfl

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
