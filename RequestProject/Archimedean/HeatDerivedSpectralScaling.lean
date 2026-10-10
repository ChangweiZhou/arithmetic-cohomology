module

public import RequestProject.Archimedean.HeatConstructedZetaDeterminantScaling

/-!
# Constructed heat/zeta scaling data from an existing spectral control

This is a GENERIC consequence of the original spectral input, not another
named spectral scaling hypothesis. Given actual eigenvalues ev and a real
r>0, the rescaled family i ↦ r * ev i has:
  - an actual SpectralControl, derived from the original heat bound;
  - a true TwoTermExpansion, derived by time substitution;
  - a constructed zeta continuation and determinant ratio scaling.

The leading coefficient scales by r^(-1), the constant term is unchanged,
and the remainder bound carries the exact r^exponent factor. No Quillen
metric, cohomology comparison, geometric heat-semigroup identity, or Mumford
isomorphism is presumed. Application to the ACTUAL cA operator requires the
independently checked geometric transported-eigenbasis identification.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter
open scoped Topology

namespace ArithCoh.Archimedean.HeatZetaBridge

variable {ι : Type*} {ev : ι → ℝ}

/-- The true heat trace of multiplied eigenvalues is the old trace
evaluated at multiplied time, including zero eigenvalues and their
multiplicities. -/
theorem spectralTrace_mul (ev : ι → ℝ) (r t : ℝ) :
    spectralTrace (fun i => r * ev i) t = spectralTrace ev (t * r) := by
  unfold spectralTrace
  apply tsum_congr
  intro i
  congr 1
  ring

/-- Construct the FULL spectral-control certificate after multiplication
by r>0. Positivity, heat summability and quantitative trace growth are
derived. The time cutoff is transformed exactly; no added control input. -/
def spectralControl_mul (S : SpectralControl ev) (r : ℝ) (hr : 0 < r) :
    SpectralControl (fun i => r * ev i) where
  eigenvalue_nonneg := by
    intro i
    exact mul_nonneg hr.le (S.eigenvalue_nonneg i)
  heat_summable := by
    intro t ht
    have h := S.heat_summable (t * r) (mul_pos ht hr)
    have hfun :
        (fun i => Real.exp (-t * (r * ev i))) =
        (fun i => Real.exp (-(t * r) * ev i)) := by
      funext i
      congr 1
      ring
    change Summable (fun i => Real.exp (-t * (r * ev i)))
    rw [hfun]
    exact h
  time := S.time / r
  time_pos := div_pos S.time_pos hr
  growth := S.growth / r
  growth_nonneg := div_nonneg S.growth_nonneg hr.le
  trace_le := by
    intro t ht htBound
    have htorig : t * r ≤ S.time := (le_div_iff₀ hr).mp htBound
    calc
      spectralTrace (fun i => r * ev i) t =
          spectralTrace ev (t * r) := spectralTrace_mul ev r t
      _ ≤ S.growth / (t * r) :=
        S.trace_le (t * r) (mul_pos ht hr) htorig
      _ = (S.growth / r) / t := by
        rw [div_div_eq_div_mul, mul_comm r t]

/-- The actual two-term heat expansion under λ ↦ rλ follows by the
exact time replacement t ↦ rt. This construction is independent of
any Quillen-metric identification. -/
def twoTermExpansion_mul (E : TwoTermExpansion ev) (r : ℝ) (hr : 0 < r) :
    TwoTermExpansion (fun i => r * ev i) where
  leading := E.leading / r
  constantTerm := E.constantTerm
  exponent := E.exponent
  exponent_pos := E.exponent_pos
  time := E.time / r
  time_pos := div_pos E.time_pos hr
  errorConstant := E.errorConstant * r ^ E.exponent
  errorConstant_nonneg := mul_nonneg E.errorConstant_nonneg
    (Real.rpow_nonneg hr.le _)
  remainder := by
    intro t ht htBound
    have htorig : t * r ≤ E.time := (le_div_iff₀ hr).mp htBound
    have hrem := E.remainder (t * r) (mul_pos ht hr) htorig
    have hlead : (E.leading / r) / t = E.leading / (t * r) := by
      rw [div_div_eq_div_mul, mul_comm r t]
    have herr :
        E.errorConstant * (t * r) ^ E.exponent =
          (E.errorConstant * r ^ E.exponent) * t ^ E.exponent := by
      rw [Real.mul_rpow ht.le hr.le]
      ring
    rw [spectralTrace_mul ev r t, hlead, ← herr]
    exact hrem

/-- The constructed spectral zeta derivative scales from the original
genuine analytic data; its scaling relation is definitionally
rλ_i = r * λ_i, not a supplied hscale equality. -/
theorem constructedZetaContinuation_mul_deriv_zero
    (S : SpectralControl ev) (E : TwoTermExpansion ev)
    (r : ℝ) (hr : 0 < r) :
    deriv (constructedZetaContinuation
        (spectralControl_mul S r hr) (twoTermExpansion_mul E r hr)).zeta 0 =
      deriv (constructedZetaContinuation S E).zeta 0 -
        (Real.log r : ℂ) * (constructedZetaContinuation S E).zeta 0 :=
  constructedZetaContinuation_scaling_deriv_zero
    S (spectralControl_mul S r hr) E (twoTermExpansion_mul E r hr)
    hr (fun _ => rfl)

/-- A genuine zeta-regularized POSITIVE spectral determinant scaling
conclusion: only the original spectral control and original heat
expansion enter. The zero-mode cardinality is retained exactly.
This scalar equality is not a Quillen determinant-line isometry. -/
theorem constructedZetaDeterminant_mul_ratio
    (S : SpectralControl ev) (E : TwoTermExpansion ev)
    (r : ℝ) (hr : 0 < r) :
    constructedZetaDeterminant
        (spectralControl_mul S r hr) (twoTermExpansion_mul E r hr) /
      constructedZetaDeterminant S E =
        r ^ (E.constantTerm - (Nat.card (ZeroIndex ev) : ℝ)) :=
  constructedZetaDeterminant_ratio_scaling
    S (spectralControl_mul S r hr) E (twoTermExpansion_mul E r hr)
    hr (fun _ => rfl)

end ArithCoh.Archimedean.HeatZetaBridge
