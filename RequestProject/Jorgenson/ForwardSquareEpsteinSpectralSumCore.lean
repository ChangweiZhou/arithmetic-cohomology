module

public import RequestProject.Jorgenson.ForwardSquareEpsteinOriginalSpectrumIndexCore
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Tactic.Positivity

/-!
The existing original positive Fourier Dirichlet sum is reindexed to the
literal original punctured lattice, preserving the exact 4*pi^2 factor.
These are identities of totalized sums. The original s>1 signatures are
retained; genuine absolute convergence is a separate original-kernel
producer and must be validated before identifying the spectral domain.
No spectral zeta, lattice kernel or positive index is redefined here.
-/

@[expose] public noncomputable section

open Set
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardSquareEpstein
open ArithCoh.Jorgenson.ForwardFlatTorus
open ArithCoh.Jorgenson.ForwardHeatZeta

/-- The actual original square Epstein series is the punctured
integral lattice tsum. Mathlib support restriction removes its literal
zero origin without presupposing absolute convergence. -/
theorem originalSquareEpsteinSeries_eq_punctured
    (s : ℝ) (hs : 1 < s) :
    originalSquareEpsteinSeries s =
      ∑' p : {p : ℤ × ℤ // p ≠ (0,0)},
        originalSquareEpsteinKernel s p.val := by
  unfold originalSquareEpsteinSeries
  symm
  apply tsum_subtype_eq_of_support_subset
  intro p hp
  change originalSquareEpsteinKernel s p ≠ 0 at hp
  change p ≠ (0, 0)
  intro heq
  subst p
  exact hp (by simp [originalSquareEpsteinKernel,
    Real.zero_rpow (ne_of_gt (lt_trans zero_lt_one hs))])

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
          originalSquareEpsteinSeries s :=
      congrArg (fun x : ℝ => C * x)
        (originalSquareEpsteinSeries_eq_punctured s hs).symm

/-- Original **COMPLEX** square Fourier Dirichlet sum equals its
actual real positive inverse-power sum on s>1. This is solely
Mathlib real/complex power compatibility at positive eigenvalues. -/
theorem squareSpectrum_complexDirichlet_eq_real (s : ℝ) (hs : 1 < s) :
    (∑' k : PositiveIndex squareEigenvalue,
      (squareEigenvalue k.val : ℂ) ^ (-(s : ℂ))) =
    ((∑' k : PositiveIndex squareEigenvalue,
      1 / (squareEigenvalue k.val) ^ s : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro k
  have hpos :
      0 ≤ squareEigenvalue k.val :=
    by
      rw [squareEigenvalue_eq_originalQuadratic]
      positivity
  rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow hpos (-s),
    Real.rpow_neg hpos, one_div]

end ArithCoh.Jorgenson.ForwardSquareEpstein
