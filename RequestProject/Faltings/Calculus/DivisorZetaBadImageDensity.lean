module

public import RequestProject.Faltings.Calculus.DivisorZetaCoverPushforward

@[expose] public section

/-!
Faltings 1984, pp. 423-424, Theorem 9(a):
conditional density-zero theorem for bad-image divisors in ONE linear class.

The paper's preceding p.421 fixed-class subvariety estimate says that
sections on a K-star-invariant algebraic subvariety of dimension m have
a convergent weighted Dirichlet series for Re(s) > m/r.
If this dimension is strictly less than the full section dimension n,
the bad-image sum is summable at the full leading pole n/r.

This file proves the subsequent density-zero conclusion, NOT its
geometric/dimension-saving premise. It uses positive intersection
weights to deduce monotonicity of that actual subseries from the
single convergence value. It does not confuse this divisor series
with spectral zeta functions and does not assume density zero.

To instantiate it on original curve divisors, one must produce:
* the degree-d irreducible divisor set in the fixed linear class;
* the bad-image predicate from the actual finite morphism;
* a proper K-star-invariant image-degeneration algebraic locus;
* the earlier dimensional fixed-class zeta estimate;
* the main-class positive pole, supplied by Theorem 8.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Calculus

/-- Faltings 1984 Theorem 9(a), reverse conditional REAL-AXIS endpoint.

At the full-class leading pole sigma, bad-image divisor terms are
already summable by the lower-dimensional subvariety estimate of p.421.
Positivity of the polarisation gives monotonicity, hence a locally
bounded bad subseries. The separate Theorem 8 positive-pole input
then forces its relative Dirichlet density to vanish.

No density conclusion or uniform bad-series bound is an input. -/
theorem theorem9a_fixedClass_of_bad_locus_summable
    {Div : Type*}
    (bad : Div → Prop) (height : Div → ℝ)
    (sigma rho delta : ℝ)
    (hRho : 0 < rho) (hDelta : 0 < delta)
    (hHeight : ∀ D, 0 ≤ height D)
    (hBadAtPole : Summable (fun D : {E : Div // bad E} =>
      Real.exp (-sigma * height D.val)))
    (hPole : ∀ s, sigma < s → s < sigma + delta →
      rho ≤ (s - sigma) * arithmeticDivisorWeightedSeries height s) :
    ∀ epsilon : ℝ, 0 < epsilon →
      ∃ eta : ℝ, 0 < eta ∧
        ∀ s : ℝ, sigma < s → s < sigma + eta →
          0 ≤ arithmeticDivisorExceptionalSeries bad height s /
            arithmeticDivisorWeightedSeries height s ∧
          arithmeticDivisorExceptionalSeries bad height s /
            arithmeticDivisorWeightedSeries height s < epsilon := by
  let C : ℝ := arithmeticDivisorExceptionalSeries bad height sigma
  have hC : 0 ≤ C := by
    dsimp [C, arithmeticDivisorExceptionalSeries]
    exact tsum_nonneg (fun D => (Real.exp_pos _).le)
  apply divisorSeries_density_zero_of_pole_and_bounded
    (arithmeticDivisorWeightedSeries height)
    (arithmeticDivisorExceptionalSeries bad height)
    sigma rho C delta hRho hC hDelta hPole
  intro s hs _
  have hMono : arithmeticDivisorExceptionalSeries bad height s ≤ C := by
    dsimp [C, arithmeticDivisorExceptionalSeries]
    exact arithmeticDivisorWeightedSeries_antitone
      (fun D : {E : Div // bad E} => height D.val)
      (fun D => hHeight D.val) hs.le hBadAtPole
  exact ⟨by
    unfold arithmeticDivisorExceptionalSeries
    exact tsum_nonneg (fun D => (Real.exp_pos _).le),
    hMono⟩

end ArithCoh.Faltings.Calculus
