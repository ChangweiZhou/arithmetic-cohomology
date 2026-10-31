module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

/-!
# Faltings 1984 p.421: positive fixed-class pole, rank-one test case

Theorem 8's fixed-class simple-pole claim (register Z07) is NOT a
consequence of convergence in the right half-plane. The general
number-field / unit-quotiented lattice statement still requires a
Poisson/Mellin or equivalent geometry-of-numbers producer.

Here we formalize a genuine SPECIAL CASE of that endpoint, rather
than assuming a generic positive fixed-class residue:

Take the rank-one integral section lattice Z over Q and quotient
its nonzero elements by the genuine units {±1}. One representative
per orbit is a positive integer n; the lattice model Dirichlet
series is Σ_(n>=1) n^(-r s). Mathlib already proves the exact
Riemann zeta residue
 (t-1) Σ_(n>=1) n^(-t) -> 1 at t -> 1+.

We derive, for EVERY positive polarization degree r,
  (r*s-1) Σ_(n>=1) n^(-r*s) -> 1
as s -> 1/r from the right. Hence the residue normalized by
(s-1/r) is 1/r>0, with exact dependence on r. The proof
really changes variables through the right-neighborhood filter;
it does not assume a pole at 1/r or a meromorphic conclusion.

The identification with actual O_Q section orbits and the
original Arakelov Green metrics is not established by this
rank-one numerical model. Higher-rank / general number fields,
including the source fixed-class positive residue Z07, remain OPEN.

Lean WIP; not typechecked under pinned toolchain.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped Topology BigOperators

namespace ArithCoh.Faltings.Calculus

/-- The real-parameter rank-one fixed-class lattice model. The
n=0 term is zero for positive exponents, so sum over all natural
numbers agrees with sum over positive integers. -/
noncomputable def rankOneArithmeticDivisorSeries (r s : ℝ) : ℝ :=
  ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (s*r)

/-- The relevant scaling map sends a right neighborhood of 1/r to
a right neighborhood of 1, and is continuous at the endpoints.
This explicit map is needed to transport the *actual* zeta residue. -/
private theorem rankOne_pole_scaling_right
    (r : ℝ) (hr : 0 < r) :
    Tendsto (fun s : ℝ => s*r)
      (𝓝[>] (1/r)) (𝓝[>] (1:ℝ)) := by
  have htarget : ((1:ℝ)/r)*r = 1 := by
    field_simp [ne_of_gt hr]
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h :=
      (tendsto_id : Tendsto (fun s : ℝ => s)
        (𝓝 ((1:ℝ)/r)) (𝓝 ((1:ℝ)/r))).mul_const r
    simpa only [htarget] using h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (div_lt_iff₀ hr).mp hs

/-- Positive simple right-hand pole with numerator normalized by
r*s-1. This is DERIVED from the already established Riemann zeta
residue, not a new pole axiom. -/
theorem rankOneArithmeticDivisorSeries_positive_pole
    (r : ℝ) (hr : 0 < r) :
    Tendsto (fun s : ℝ =>
      (s*r-1) * rankOneArithmeticDivisorSeries r s)
      (𝓝[>] (1/r)) (𝓝 (1:ℝ)) := by
  have hz := tendsto_sub_mul_tsum_nat_rpow.comp
    (rankOne_pole_scaling_right r hr)
  simpa only [rankOneArithmeticDivisorSeries] using hz

/-- Exact POSITIVE simple-pole residue, normalized with the
source's critical abscissa sigma=1/r. -/
theorem rankOneArithmeticDivisorSeries_residue
    (r : ℝ) (hr : 0 < r) :
    Tendsto (fun s : ℝ =>
      (s-1/r)*rankOneArithmeticDivisorSeries r s)
      (𝓝[>] (1/r)) (𝓝 (1/r)) := by
  have hscale := rankOneArithmeticDivisorSeries_positive_pole r hr
  have hdiv :
      Tendsto (fun s : ℝ =>
        ((s*r-1)*rankOneArithmeticDivisorSeries r s)/r)
        (𝓝[>] (1/r)) (𝓝 (1/r)) := by
    have h := hscale.div_const r
    simpa only [one_div] using h
  have hident (s : ℝ) :
      (s-1/r)*rankOneArithmeticDivisorSeries r s =
        ((s*r-1)*rankOneArithmeticDivisorSeries r s)/r := by
    field_simp [ne_of_gt hr] <;> ring
  simpa only [hident] using hdiv

theorem rankOneArithmeticDivisorSeries_residue_pos
    (r : ℝ) (hr : 0 < r) : 0 < 1/r :=
  div_pos (by norm_num) hr

end ArithCoh.Faltings.Calculus
