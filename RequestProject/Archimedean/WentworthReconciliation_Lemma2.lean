module

public import RequestProject.Archimedean.WentworthConstants

/-!
# Reconciliation lemma 2: the reconciliation from the three sources

Re-derives the Gillet–Soulé reconciliation
`ã(g) = a(g) − 2(1−g)·log2 − 2(1−g)·log(2π)` from the three normalization
sources of addendum §4 (complementary proof path to worker 1's
`gillet_soule_reconciliation`, which goes directly from the closed-form
definitions), and decomposes the total shift into the three sources'
contributions.

Part of the divide-and-rule split of `WentworthReconciliation`.
-/

public noncomputable section

namespace ArithCoh.Archimedean.Wentworth

/-- Addendum §4, the displayed computation: with the three normalization
differences accounted for (via (21), (22) and Definition 3.2),
`ã(g)/4 = a(g)/4 + (g−1)/6·log2 + (g−1)/3·log2 + (g−1)/2·log(2π)`.
NAMED ANALYTIC HYPOTHESIS: packages the determinant-scaling analysis of §4. -/
def bgsIdentityComparison (ζd : ℝ) (g : ℕ) : Prop :=
  gilletSouleAg ζd g / 4 = deligneAg ζd g / 4
    + (1/6) * ((g : ℝ) - 1) * Real.log 2
    + (1/3) * ((g : ℝ) - 1) * Real.log 2
    + (1/2) * ((g : ℝ) - 1) * Real.log (2 * Real.pi)

/-- The Gillet–Soulé reconciliation, derived from the three normalization
sources: `ã(g) = a(g) − 2(1−g)·log2 − 2(1−g)·log(2π)`. -/
theorem gillet_soule_via_sources (ζd : ℝ) (g : ℕ)
    (h : bgsIdentityComparison ζd g) :
    gilletSouleAg ζd g = deligneAg ζd g
      - 2 * (1 - (g : ℝ)) * Real.log 2
      - 2 * (1 - (g : ℝ)) * Real.log (2 * Real.pi) := by
  have h' : gilletSouleAg ζd g / 4 = deligneAg ζd g / 4
      + (1/6) * ((g : ℝ) - 1) * Real.log 2
      + (1/3) * ((g : ℝ) - 1) * Real.log 2
      + (1/2) * ((g : ℝ) - 1) * Real.log (2 * Real.pi) := h
  unfold gilletSouleAg gilletSouleA0 deligneAg deligneA0 at h' ⊢
  linarith

/-- Contribution of the BGS Laplacian halving (addendum §4(i), via (21)):
`(1/6)(g−1)·4 = −(2/3)(1−g)` times `log 2`. -/
def bgsShift_laplace (g : ℕ) : ℝ := -(2/3) * (1 - (g : ℝ)) * Real.log 2

/-- Contribution of the BGS scalar-Laplacian determinant (addendum §4(i),
via (21)): `(1/3)(g−1)·4 = −(4/3)(1−g)` times `log 2`. -/
def bgsShift_detstar (g : ℕ) : ℝ := -(4/3) * (1 - (g : ℝ)) * Real.log 2

/-- Contribution of the BGS L² and canonical-metric normalizations
(addendum §4(ii)+(iii), via (22)): `(1/2)(g−1)·4 = −2(1−g)` times
`log(2π)`. -/
def bgsShift_metric (g : ℕ) : ℝ := -2 * (1 - (g : ℝ)) * Real.log (2 * Real.pi)

/-- The three normalization sources sum to the total Gillet–Soulé shift:
`ã(g) − a(g) = (Laplacian) + (det*) + (metric)`. -/
theorem bgs_shift_sum (ζd : ℝ) (g : ℕ) (h : bgsIdentityComparison ζd g) :
    gilletSouleAg ζd g - deligneAg ζd g
      = bgsShift_laplace g + bgsShift_detstar g + bgsShift_metric g := by
  have hr := gillet_soule_via_sources ζd g h
  unfold bgsShift_laplace bgsShift_detstar bgsShift_metric
  linarith

end ArithCoh.Archimedean.Wentworth
