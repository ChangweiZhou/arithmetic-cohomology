module

public import RequestProject.Faltings.Calculus.DivisorZetaCoverDensity
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-!
# Faltings 1984, §8, pp. 421–424: divisor-series monotonicity

Unlike heat/spectral zeta, Faltings's series has terms
  exp(-s * (L,D))
where (L,D) is strictly positive for the relevant nonzero effective divisor
D. Hence its real-axis series is pointwise decreasing as s increases.

This file proves from ONE convergence certificate at a0:
  * the series converges at every t ≥ a0;
  * its sum is at most its value at a0;
  * Theorem 9(b)'s prior abstract bounded-cover-series assumption can be
    replaced by the single convergence assertion at the base abscissa / μ.

The geometric interpretation of the index type as actual irreducible
arithmetic divisors, and the exceptional-term counting majorization, are
not supplied here. They remain visible hypotheses for later backwards glue.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

/-- Real-axis version of Faltings's original effective-divisor Dirichlet
series, with a concrete weight for each index. No use of spectral zeta. -/
def arithmeticDivisorWeightedSeries {ι : Type*} (weight : ι → ℝ) (s : ℝ) : ℝ :=
  ∑' D : ι, Real.exp (-s * weight D)

/-- The termwise inequality follows from nonnegative intersection weights:
the proof uses the monotonicity of the actual real exponential. -/
theorem arithmeticDivisorWeight_term_antitone
    {ι : Type*} (weight : ι → ℝ) (hw : ∀ D, 0 ≤ weight D)
    {t₀ t : ℝ} (ht : t₀ ≤ t) (D : ι) :
    Real.exp (-t * weight D) ≤ Real.exp (-t₀ * weight D) := by
  apply Real.exp_le_exp.mpr
  have hprod : 0 ≤ (t - t₀) * weight D :=
    mul_nonneg (sub_nonneg.mpr ht) (hw D)
  nlinarith

/-- Convergence at one real value implies convergence everywhere to its
right; this is the exact comparison test needed from the fixed-class
Theorem 8 conclusion to control Theorem 9's covering series. -/
theorem arithmeticDivisorWeightedSeries_summable_of_ge
    {ι : Type*} (weight : ι → ℝ) (hw : ∀ D, 0 ≤ weight D)
    {t₀ t : ℝ} (ht : t₀ ≤ t)
    (hsum : Summable (fun D : ι => Real.exp (-t₀ * weight D))) :
    Summable (fun D : ι => Real.exp (-t * weight D)) := by
  exact Summable.of_nonneg_of_le
    (fun D => (Real.exp_pos (-t * weight D)).le)
    (arithmeticDivisorWeight_term_antitone weight hw ht) hsum

/-- The global real-axis divisor zeta is nonincreasing, with an actual
uniform bound equal to its first convergent value (not a supplied C). -/
theorem arithmeticDivisorWeightedSeries_antitone
    {ι : Type*} (weight : ι → ℝ) (hw : ∀ D, 0 ≤ weight D)
    {t₀ t : ℝ} (ht : t₀ ≤ t)
    (hsum : Summable (fun D : ι => Real.exp (-t₀ * weight D))) :
    arithmeticDivisorWeightedSeries weight t ≤
      arithmeticDivisorWeightedSeries weight t₀ := by
  unfold arithmeticDivisorWeightedSeries
  exact Summable.tsum_le_tsum
    (arithmeticDivisorWeight_term_antitone weight hw ht)
    (arithmeticDivisorWeightedSeries_summable_of_ge weight hw ht hsum)
    hsum

/-- The constant in the right-half-line bound is nonnegative because all
of the *original divisor-series terms* are positive. -/
theorem arithmeticDivisorWeightedSeries_nonneg
    {ι : Type*} (weight : ι → ℝ) (s : ℝ) :
    0 ≤ arithmeticDivisorWeightedSeries weight s := by
  unfold arithmeticDivisorWeightedSeries
  exact tsum_nonneg (fun D => (Real.exp_pos (-s * weight D)).le)

/-- Reverse-formalized Theorem 9(b), fixed residue degree, with the
covering series explicitly a sum of its positive exponential weights.

The previously supplied global bound hCoverBound and arbitrary C are now
derived using one hypothesis of convergence at σ_base/μ. This is the
precise consequence Theorem 8 must provide, since the strict pole
separation was already deduced from the printed weak Riemann–Hurwitz.

Still missing: actual geometric construction of cover divisor index and
weight, and the inequality hExceptionalMajorize arising from pushforward.
The base pole lower estimate is retained from Theorem 8. -/
theorem theorem9b_fixedResidueDegree_from_cover_convergence
    {CoverDiv : Type*}
    (m μ d g gp r ρ δ : ℝ)
    (Z E : ℝ → ℝ) (weight : CoverDiv → ℝ)
    (hm : 0 < m) (hμ : 1 ≤ μ) (hμsq : μ * μ < m)
    (hd : 0 < d) (hg : 1 ≤ g)
    (hHurwitz : m * (g - 1) ≤ gp - 1) (hr : 0 < r)
    (hρ : 0 < ρ) (hδ : 0 < δ)
    (hw : ∀ D, 0 ≤ weight D)
    (hCoverSummable : Summable (fun D : CoverDiv =>
      Real.exp (-(arithmeticDivisorBasePole d g r / μ) * weight D)))
    (hBasePole : ∀ s, arithmeticDivisorBasePole d g r < s →
      s < arithmeticDivisorBasePole d g r + δ →
      ρ ≤ (s - arithmeticDivisorBasePole d g r) * Z s)
    (hExceptionalMajorize : ∀ s,
      arithmeticDivisorBasePole d g r < s →
      s < arithmeticDivisorBasePole d g r + δ →
      0 ≤ E s ∧ E s ≤ arithmeticDivisorWeightedSeries weight (s / μ)) :
    ∀ ε : ℝ, 0 < ε →
      ∃ η : ℝ, 0 < η ∧ ∀ s : ℝ,
        arithmeticDivisorBasePole d g r < s →
        s < arithmeticDivisorBasePole d g r + η →
        0 ≤ E s / Z s ∧ E s / Z s < ε := by
  have hC : 0 ≤ arithmeticDivisorWeightedSeries weight
      (arithmeticDivisorBasePole d g r / μ) :=
    arithmeticDivisorWeightedSeries_nonneg weight _
  apply theorem9b_fixedResidueDegree_conditional
    m μ d g gp r ρ
    (arithmeticDivisorWeightedSeries weight
      (arithmeticDivisorBasePole d g r / μ)) δ
    Z (arithmeticDivisorWeightedSeries weight) E
    hm hμ hμsq hd hg hHurwitz hr hρ hC hδ hBasePole
  · intro t _ ht
    exact arithmeticDivisorWeightedSeries_antitone
      weight hw ht hCoverSummable
  · exact hExceptionalMajorize

end ArithCoh.Faltings.Calculus
