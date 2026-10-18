module

public import RequestProject.Jorgenson.ForwardEllipticGeneralRowFinitePart
public import RequestProject.Jorgenson.ForwardSquareEpsteinLatticeEvenSplit
public import RequestProject.Jorgenson.ForwardEllipticOriginalSpectrumQuadratic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# TRUE general-period Epstein Z² lattice: simultaneous parity bisection

An arbitrary elliptic quadratic
  Q_tau(m,n) = (n-a*m)^2 + (b*m)^2
is NOT even separately in m or n when a != 0.

It satisfies exactly the SIMULTANEOUS symmetry
  Q_tau(-m,-n)=Q_tau(m,n).

This original-lattice module proves a generic Fubini splitting using
ONLY that symmetry; it never illicitly doubles the n>0 half of a
shifted m-row. The result is

  sum_(m,n in Z) f(m,n)
    = sum_(n in Z) f(0,n)
      + 2*sum_(m>=1) sum_(n in Z) f(m,n).

The full Z² kernel is independently defined from the actual original
flat-torus period quadratic, and each positive m-row is identified
term by term with the ORIGINAL integer-shifted real spectral row.

This is an explicit intermediate with a NONTRIVIAL remaining
summability hypothesis for the full original Z² kernel.
It is NOT the complete first Kronecker limit and does not
assume a zeta/eta constant. An independent unconditional full-lattice
summability proof and continuum/zeta identification must follow.

Uncompiled source-level candidate. No Lean/Lake/CI, no new branch.
-/

@[expose] public noncomputable section

open Set Filter
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardElliptic

open ArithCoh.Jorgenson.ForwardKronecker
open ArithCoh.Jorgenson.ForwardSquareEpstein
open ArithCoh.Jorgenson.ForwardFlatTorus

/-- Generic identity for a genuine summable Z² kernel with ONLY
simultaneous negation invariance. Unlike the square-lattice
specialization, no false evenness-in-each-axis is assumed. -/
theorem tsum_int_pair_simultaneous_even_split (f : ℤ × ℤ → ℝ)
    (hf : Summable f)
    (hsym : ∀ m n : ℤ, f (-m,-n) = f (m,n)) :
    (∑' p : ℤ × ℤ, f p) =
      (∑' n : ℤ, f (0,n)) +
        2 * (∑' m : ℕ,
          ∑' n : ℤ, f (((m : ℤ)+1),n)) := by
  let g : ℤ → ℝ := fun m => ∑' n : ℤ, f (m,n)
  have hg : Summable g := hf.prod
  have hsymOuter (m : ℤ) : g (-m) = g m := by
    dsimp [g]
    calc
      (∑' n : ℤ, f (-m,n)) =
          ∑' n : ℤ, f (m,-n) := by
            apply tsum_congr
            intro n
            simpa using hsym m (-n)
      _ = ∑' n : ℤ, f (m,n) := by
            exact (Equiv.neg ℤ).tsum_eq (fun n : ℤ => f (m,n))
  have hpositive : Summable (fun m : ℕ => g ((m : ℤ)+1)) := by
    apply hg.comp_injective
    intro m n he
    have hh : (m : ℤ) = (n : ℤ) := add_right_cancel he
    exact_mod_cast hh
  have hnegative : Summable (fun m : ℕ => g (-((m : ℤ)+1))) := by
    apply hg.comp_injective
    intro m n he
    have hh : (m : ℤ) + 1 = (n : ℤ) + 1 := neg_injective he
    have hh' : (m : ℤ) = (n : ℤ) := add_right_cancel hh
    exact_mod_cast hh'
  calc
    (∑' p : ℤ × ℤ, f p) = ∑' m : ℤ, g m := hf.tsum_prod
    _ = (∑' m : ℕ, g ((m : ℤ)+1)) +
          g 0 + (∑' m : ℕ, g (-((m : ℤ)+1))) :=
          tsum_of_add_one_of_neg_add_one hpositive hnegative
    _ = (∑' n : ℤ, f (0,n)) +
          2 * (∑' m : ℕ,
            ∑' n : ℤ, f (((m : ℤ)+1),n)) := by
          simp_rw [hsymOuter]
          dsimp [g]
          ring

/-- LITERAL original arbitrary-period Epstein kernel; no independent
eta value, row formula, or analytic continuation in its definition. -/
def originalGeneralEpsteinKernel (a b s : ℝ) (p : ℤ × ℤ) : ℝ :=
  (1 / originalEllipticQuadratic a b p.1 p.2) ^ s

def originalGeneralEpsteinSeries (a b s : ℝ) : ℝ :=
  ∑' p : ℤ × ℤ, originalGeneralEpsteinKernel a b s p

theorem originalGeneralEpsteinKernel_nonneg
    (a b s : ℝ) (p : ℤ × ℤ) :
    0 ≤ originalGeneralEpsteinKernel a b s p := by
  unfold originalGeneralEpsteinKernel
  exact Real.rpow_nonneg (one_div_nonneg.mpr
    (add_nonneg (sq_nonneg _) (sq_nonneg _))) _

/-- The only unconditional Z² parity is simultaneous
(m,n)->(-m,-n); separate m or n parity is FALSE for a != 0. -/
theorem originalGeneralEpsteinKernel_simultaneous_even
    (a b s : ℝ) (m n : ℤ) :
    originalGeneralEpsteinKernel a b s (-m,-n) =
      originalGeneralEpsteinKernel a b s (m,n) := by
  unfold originalGeneralEpsteinKernel originalEllipticQuadratic
  push_cast
  congr 1
  ring

/-- The original harmonic lattice origin is omitted automatically
for any positive real exponent, rather than counted twice. -/
theorem originalGeneralEpsteinKernel_origin_zero
    (a b s : ℝ) (hs : 0 < s) :
    originalGeneralEpsteinKernel a b s (0,0) = 0 := by
  simp [originalGeneralEpsteinKernel,originalEllipticQuadratic,
    Real.zero_rpow (ne_of_gt hs)]

/-- EVERY positive m-row is exactly the original Z-indexed
shifted real Fourier spectral kernel, with b*m retained. -/
theorem originalGeneralEpsteinKernel_positive_row
    (a b s : ℝ) (m : ℕ) (n : ℤ) :
    originalGeneralEpsteinKernel a b s (((m : ℤ)+1),n) =
      actualRealRowKernel (((m : ℝ)+1)*b) s
        ((n : ℝ)-(((m : ℝ)+1)*a)) := by
  unfold originalGeneralEpsteinKernel originalEllipticQuadratic
    actualRealRowKernel
  push_cast
  congr 1
  ring

/-- The m=0 row is the untouched ordinary even 1D Riemann
zeta kernel; only this special row may be doubled over n>0. -/
theorem originalGeneralEpsteinKernel_zero_row
    (a b s : ℝ) (n : ℤ) :
    originalGeneralEpsteinKernel a b s (0,n) =
      (1 / (n : ℝ)^2) ^ s := by
  simp [originalGeneralEpsteinKernel,originalEllipticQuadratic]

/-- SOURCE-LEVEL original-lattice Fubini cut. A full Z²
summability hypothesis is displayed EXPLICITLY, not silently
promoted to a completed producer. This reduces the genuine
general Epstein series to a zero row plus TWO signs of m,
with each shifted n-row summed over ALL integers. -/
theorem originalGeneralEpsteinSeries_row_split_of_summable
    (a b s : ℝ) (hs : 0 < s)
    (hsum : Summable (originalGeneralEpsteinKernel a b s)) :
    originalGeneralEpsteinSeries a b s =
      2 * (∑' n : ℕ,
        (1 / (((n : ℝ)+1)^2)) ^ s) +
      2 * (∑' m : ℕ,
        originalRealIntegerShiftRow (((m : ℝ)+1)*b) s
          (-(((m : ℝ)+1)*a))) := by
  have hsplit := tsum_int_pair_simultaneous_even_split
    (originalGeneralEpsteinKernel a b s) hsum
    (originalGeneralEpsteinKernel_simultaneous_even a b s)
  have hrowzero : Summable (fun n : ℤ =>
      originalGeneralEpsteinKernel a b s (0,n)) :=
    hsum.prod_factor 0
  have hEvenZero (n : ℤ) :
      originalGeneralEpsteinKernel a b s (0,-n) =
        originalGeneralEpsteinKernel a b s (0,n) := by
    simp [originalGeneralEpsteinKernel_zero_row]
  have hzero := tsum_int_even_zero_add_two_positive
    (fun n : ℤ => originalGeneralEpsteinKernel a b s (0,n))
    hrowzero hEvenZero
  unfold originalGeneralEpsteinSeries
  rw [hsplit, hzero]
  simp only [originalGeneralEpsteinKernel_origin_zero a b s hs, zero_add]
  congr 2
  · apply tsum_congr
    intro n
    rw [originalGeneralEpsteinKernel_zero_row]
    norm_num
  · apply tsum_congr
    intro m
    unfold originalRealIntegerShiftRow
    apply tsum_congr
    intro n
    exact originalGeneralEpsteinKernel_positive_row a b s m n

end ArithCoh.Jorgenson.ForwardElliptic
