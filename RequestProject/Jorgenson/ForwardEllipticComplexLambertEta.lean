module

public import RequestProject.Jorgenson.ForwardOriginalEllipticComplexLambertEtaCore

/- Compatibility facade: this entire module is explicitly uncompiled.
The moved declarations are checked in the imported source-bound cores.
Every original import and unmoved byte is retained; any remaining original declaration keeps its prior unvalidated status. -/

public import RequestProject.Jorgenson.ForwardEllipticComplexLambert
public import RequestProject.Jorgenson.ForwardDedekindEtaLogProduct
public import Mathlib.NumberTheory.EulerProduct.ExpLog
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Arbitrary-period elliptic Lambert series and the ACTUAL Dedekind eta

The preceding complex-Lambert source constructed the equality between
the nonreal-q Lambert series and the genuine complex-logarithm product.
Here both sides are shown summable independently so that the real part
can be taken through the infinite sums. We then specialize q to the
original complex period tau=a+i*b, b>0, and connect the logarithms to
Mathlib's ORIGINAL Dedekind eta_q terms, not an eta-valued assumption.

The precise, phase-sensitive target is

  sum_(m>=1) Re[q^m/(m*(1-q^m))]
    = -log |eta(tau)| - pi*b/12.

The 1/m is essential; losing it would change the Kronecker constant.
This is a source-level candidate: no Lean/Lake compilation or CI.
-/

@[expose] public noncomputable section

open Complex
open scoped UpperHalfPlane BigOperators

namespace ArithCoh.Jorgenson.ForwardElliptic

/-- Absolute summability of the literal positive powers of a
genuine complex q of modulus strictly below one. -/
theorem elliptic_nome_powers_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q ^ (n + 1)) := by
  have hr := summable_geometric_of_lt_one (norm_nonneg q) hq
  have hs : Summable (fun n : ℕ => ‖q‖ ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hr
  have hs' : Summable (fun n : ℕ => ‖q ^ (n + 1)‖) := by
    simpa only [norm_pow] using hs
  exact hs'.of_norm


end ArithCoh.Jorgenson.ForwardElliptic
