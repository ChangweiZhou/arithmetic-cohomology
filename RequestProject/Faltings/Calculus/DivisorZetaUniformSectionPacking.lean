module

public import RequestProject.Faltings.Calculus.DivisorZetaDyadicPoleFactor
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Tactic

@[expose] public section

/-!
# Faltings 1984, Theorem 8, printed pp.421–422: uniformity producer

The global pole argument in DivisorZetaGlobalPole uses a class-uniform,
summable majorant. Merely bounding the MINIMUM of the logarithmic
section height in each divisor class is not sufficient: one also needs
to count all integral sections. This file carries out the analytic
implication from explicit finite-shell PACKING counts.

Key mechanism:
  Hodge + adjunction: lambda_E(f) >= alpha * size(E)^2 - beta.
  Jensen: lambda_E(f) <= k * log (EuclideanNorm(f)).
  Thus every nonzero section has norm
        >= exp((alpha * size(E)^2-beta)/k).
  A shell with norms between 2^n times this minimum and 2^(n+1)
  times it has <= A * 2^(n*N) lattice points by a volume-packing
  bound in real rank N, independent of lattice *shape*.
  The Green-product / Dirichlet-unit comparison bounds each
  zeta summand by B * norm(f)^(-(N+rk*t)), where
  sigma = N/(r*k) and t = s-sigma > 0.
  The shell mass is therefore
        <= A*B*exp(-(N+rk*t)*(alpha'*size(E)^2-beta'))
           * exp(-n*rk*t*log 2).
  The normalized geometric sum t/(1-exp(-rk*t*log 2)) stays bounded.
  This yields a single Gaussian envelope UNIFORM in t and in class.

This module proves (i) the exact Jensen shortest-vector consequence,
(ii) finite dyadic shell mass from per-term Epstein comparison and
packing counts, and (iii) the UNIFORM normalized class series estimate
by an actual convergent geometric sum.

What is still geometric, and NOT derived here:
  * the original arithmetic section lattices as the indexed sections;
  * the unit-representative and Green/archimedean term comparison;
  * the class-uniform packing estimate from volume in the REAL rank-N
    Euclidean space (requires actual normed lattice and separation);
  * that the chosen shells partition original sections modulo K-units.
These are concrete earlier-section producers; the old assumption
'hUniform' on the entire CLASS ZETA SERIES is NOT used in this file.

Do not add this WIP to accepted root before narrow Lean and axiom checks.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

/-- The missing Jensen-to-shortest-vector implication. The lower
bound on Faltings's log-section integral is obtained in earlier files
from the ORIGINAL Hodge form, not presumed to bound the L² norm.
Here the latter genuinely follows from Jensen. -/
theorem class_minimum_L2_norm_of_gaussian_height
    (k alpha beta size lambda euclidNorm : ℝ)
    (hk : 0 < k) (hNorm : 0 < euclidNorm)
    (hLower : alpha * size^2 - beta ≤ lambda)
    (hJensen : lambda ≤ k * Real.log euclidNorm) :
    Real.exp ((alpha * size^2 - beta) / k) ≤ euclidNorm := by
  have hLog : (alpha * size^2 - beta) / k ≤
      Real.log euclidNorm :=
    (div_le_iff₀ hk).2 (by linarith [hLower.trans hJensen])
  calc
    Real.exp ((alpha * size^2 - beta) / k) ≤
        Real.exp (Real.log euclidNorm) :=
      Real.exp_le_exp.mpr hLog
    _ = euclidNorm := Real.exp_log hNorm

/-- A source-specific FINITE dyadic-shell bound. The 'hCount'
hypothesis is an independent finite-dimensional lattice packing
assertion; it is NOT a direct hypothesis about the zeta series.
The 'hEpstein' hypothesis is an individual-section comparison
derived from the original Green metric and K-unit balancing.

Unlike the global Tannery envelope, the desired shell bound is
computed from a finite sum, norm monotonicity and exponent algebra. -/
theorem class_dyadic_shell_bound_of_count_and_norm
    {Section : Type*} (shell : Finset Section)
    (weight : Section → ℝ) (logNorm : Section → ℝ)
    (n : ℕ) (N rk t alpha beta size A B : ℝ)
    (hN : 0 ≤ N) (hrk : 0 < rk) (ht : 0 < t)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hCount : (shell.card : ℝ) ≤
      A * Real.exp ((n : ℝ) * N * Real.log 2))
    (hShell : ∀ f ∈ shell,
      alpha * size^2 - beta + (n : ℝ) * Real.log 2 ≤ logNorm f)
    (hEpstein : ∀ f ∈ shell,
      weight f ≤ B * Real.exp (-(N + rk*t) * logNorm f)) :
    (∑ f ∈ shell, weight f) ≤
      (A*B) * Real.exp (-(N+rk*t)*(alpha*size^2-beta)) *
        Real.exp (-(n : ℝ)*rk*t*Real.log 2) := by
  have hq : 0 ≤ N + rk*t := by
    have hkt : 0 ≤ rk*t := (mul_pos hrk ht).le
    linarith
  let c : ℝ := B * Real.exp (-(N+rk*t) *
    (alpha*size^2-beta+(n : ℝ)*Real.log 2))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hterm (f : Section) (hf : f ∈ shell) :
      weight f ≤ c := by
    have hbound := hShell f hf
    have hneg :
        -(N+rk*t)*logNorm f ≤
          -(N+rk*t)*(alpha*size^2-beta+(n : ℝ)*Real.log 2) := by
      have hh := mul_le_mul_of_nonneg_left hbound hq
      nlinarith
    exact (hEpstein f hf).trans
      (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr hneg) hB)
  have hsum : (∑ f ∈ shell, weight f) ≤ (shell.card : ℝ)*c := by
    calc
      _ ≤ ∑ _f ∈ shell, c :=
        Finset.sum_le_sum (fun f hf => hterm f hf)
      _ = (shell.card : ℝ)*c := by
        simp [Finset.sum_const, nsmul_eq_mul]
  have hcount' : (shell.card : ℝ)*c ≤
      (A * Real.exp ((n : ℝ)*N*Real.log 2))*c :=
    mul_le_mul_of_nonneg_right hCount hc
  have hIdentity :
      (A*Real.exp ((n : ℝ)*N*Real.log 2))*c =
      (A*B) * Real.exp (-(N+rk*t)*(alpha*size^2-beta)) *
        Real.exp (-(n : ℝ)*rk*t*Real.log 2) := by
    dsimp [c]
    calc
      (A * Real.exp ((n : ℝ) * N * Real.log 2)) *
          (B * Real.exp (-(N+rk*t) *
            (alpha*size^2-beta+(n : ℝ)*Real.log 2))) =
        (A*B) * Real.exp
          ((n : ℝ)*N*Real.log 2 -
            (N+rk*t)*(alpha*size^2-beta+(n : ℝ)*Real.log 2)) := by
              rw [show (n : ℝ)*N*Real.log 2 -
                  (N+rk*t)*(alpha*size^2-beta+(n : ℝ)*Real.log 2) =
                  (n : ℝ)*N*Real.log 2 +
                  (-(N+rk*t)*(alpha*size^2-beta+(n : ℝ)*Real.log 2)) by ring,
                Real.exp_add]
              ring
      _ = (A*B) * (Real.exp (-(N+rk*t)*(alpha*size^2-beta)) *
            Real.exp (-(n : ℝ)*rk*t*Real.log 2)) := by
              rw [← Real.exp_add]
              congr 1
              ring
      _ = _ := by ring
  exact hsum.trans (hcount'.trans (le_of_eq hIdentity))

/-- The analytic core of the desired UNIFORM envelope: no class-zeta
majorant is hypothesized. One only assumes the shellwise bound that
the preceding theorem computes from actual lattice point counting
and individual section estimates.

Here N is the (maximal) real section rank, rk=r*[K:Q],
alpha*size²-beta is the Hodge/Jensen shortest-log-norm estimate.
The explicit envelope decays as exp(-N*alpha*size²), while the
pole-normalization factor is uniform in t near zero. -/
theorem class_series_uniform_gaussian_of_shell_bounds
    (shellMass : ℕ → ℝ)
    (N rk t delta alpha beta size A B : ℝ)
    (hN : 0 ≤ N) (hrk : 0 < rk) (ht : 0 < t)
    (htdelta : t ≤ delta)
    (halpha : 0 ≤ alpha) (hbeta : 0 ≤ beta)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hSmall : rk*t*Real.log 2 ≤ 1)
    (hShellNonneg : ∀ n, 0 ≤ shellMass n)
    (hShellBound : ∀ n,
      shellMass n ≤ (A*B) *
        Real.exp (-(N+rk*t)*(alpha*size^2-beta)) *
        Real.exp (-(n : ℝ)*rk*t*Real.log 2)) :
    Summable shellMass ∧
      t * (∑' n : ℕ, shellMass n) ≤
        (2*A*B/(rk*Real.log 2)) *
        Real.exp ((N+rk*delta)*beta) *
        Real.exp (-N*alpha*size^2) := by
  have hlog : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hrkl : 0 < rk*Real.log 2 := mul_pos hrk hlog
  have hu : 0 < rk*t*Real.log 2 := by
    exact mul_pos (mul_pos hrk ht) hlog
  let u : ℝ := rk*t*Real.log 2
  let q : ℝ := Real.exp (-u)
  have hqpos : 0 ≤ q := (Real.exp_pos _).le
  have hqlt : q < 1 := by
    dsimp [q]
    exact (Real.exp_lt_one_iff).2 (neg_lt_zero.mpr hu)
  let factor : ℝ := (A*B) *
    Real.exp (-(N+rk*t)*(alpha*size^2-beta))
  have hfactor : 0 ≤ factor := by
    dsimp [factor]
    positivity
  have hBound (n : ℕ) :
      shellMass n ≤ factor * q^n := by
    have h := hShellBound n
    have he :
        Real.exp (-(n : ℝ)*rk*t*Real.log 2) = q^n := by
      dsimp [q,u]
      have hExp := Real.exp_nat_mul (-rk*t*Real.log 2) n
      convert hExp using 1 <;> ring
    simpa only [factor, he] using h
  have hGeo : Summable (fun n : ℕ => q^n) :=
    summable_geometric_of_lt_one hqpos hqlt
  have hMajor : Summable (fun n : ℕ => factor*q^n) :=
    hGeo.mul_left factor
  have hSummable : Summable shellMass :=
    hMajor.of_nonneg_of_le hShellNonneg hBound
  have hSum :
      (∑' n : ℕ, shellMass n) ≤ factor * (1-q)⁻¹ := by
    have hcomp := hSummable.tsum_le_tsum hBound hMajor
    rw [tsum_mul_left, tsum_geometric_of_lt_one hqpos hqlt] at hcomp
    exact hcomp
  have hden : 0 < 1-q := by linarith
  have hPole := dyadicPoleFactor_le_two u hu (by simpa only [u] using hSmall)
  have hPole' : u / (1-q) ≤ 2 := by
    simpa only [u, q, div_eq_mul_inv] using hPole
  have hTRatio : t/(1-q) ≤ 2/(rk*Real.log 2) := by
    apply (le_div_iff₀ hrkl).2
    have hIdentity : (t/(1-q))*(rk*Real.log 2) = u/(1-q) := by
      dsimp [u]
      field_simp [ne_of_gt hden]
    rw [hIdentity]
    exact hPole'
  have hexp :
      Real.exp (-(N+rk*t)*(alpha*size^2-beta)) ≤
        Real.exp ((N+rk*delta)*beta - N*alpha*size^2) := by
    apply Real.exp_le_exp.mpr
    have hpositive : 0 ≤ alpha*size^2 :=
      mul_nonneg halpha (sq_nonneg _)
    have htpos : 0 ≤ rk*t := (mul_pos hrk ht).le
    have hδt : 0 ≤ rk*(delta-t) :=
      mul_nonneg hrk.le (sub_nonneg.mpr htdelta)
    nlinarith [mul_nonneg htpos hpositive,
      mul_nonneg hδt hbeta]
  have hFactorBound :
      factor ≤ (A*B) * Real.exp ((N+rk*delta)*beta) *
          Real.exp (-N*alpha*size^2) := by
    dsimp [factor]
    calc
      (A*B) * Real.exp (-(N+rk*t)*(alpha*size^2-beta)) ≤
          (A*B) * Real.exp ((N+rk*delta)*beta-N*alpha*size^2) :=
        mul_le_mul_of_nonneg_left hexp (mul_nonneg hA hB)
      _ = _ := by
        rw [show (A*B) * Real.exp ((N+rk*delta)*beta) *
              Real.exp (-N*alpha*size^2) =
            (A*B) *
              (Real.exp ((N+rk*delta)*beta) *
                Real.exp (-N*alpha*size^2)) by ring]
        rw [← Real.exp_add]
        congr 1
        ring
  constructor
  · exact hSummable
  · calc
      t*(∑' n : ℕ, shellMass n) ≤ t*(factor*(1-q)⁻¹) :=
        mul_le_mul_of_nonneg_left hSum ht.le
      _ = (t/(1-q))*factor := by ring
      _ ≤ (2/(rk*Real.log 2))*factor :=
        mul_le_mul_of_nonneg_right hTRatio hfactor
      _ ≤ (2/(rk*Real.log 2))*
          ((A*B)*Real.exp ((N+rk*delta)*beta) *
             Real.exp (-N*alpha*size^2)) :=
        mul_le_mul_of_nonneg_left hFactorBound
          (div_nonneg (by norm_num) hrkl.le)
      _ = (2*A*B/(rk*Real.log 2)) *
          Real.exp ((N+rk*delta)*beta) *
          Real.exp (-N*alpha*size^2) := by ring

end ArithCoh.Faltings.Calculus
