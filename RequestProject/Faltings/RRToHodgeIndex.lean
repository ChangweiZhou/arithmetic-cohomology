import RequestProject.Faltings.RRToHodgeIdentity

/-!
# Faltings 1984, Theorem 4(c): Hodge index from RR and theta

The Hodge sign for horizontal degree-zero divisors, and the full
degree-zero Hodge index after the geometric orthogonal decomposition.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings

variable {D : Type*} [AddCommGroup D]

/-- **Conditional Hodge index inequality** from Faltings RR, the
metrized theta comparison and the nonnegative Jacobian canonical height.

This gives the horizontal degree-zero component of Theorem 4.
The fibre intersection theorem already exists separately in
Calculus.WeightedFibreHodge; extending to every divisor perpendicular
to one fibre requires the actual geometric orthogonal decomposition.
-/
theorem hodge_index_nonpos_of_rr_theta
    (I : AdditiveIntersection D)
    (omega E d : D) (chi : D → ℝ) (chiO : ℝ)
    (degreeK : ℝ) (thetaHeight : ℕ → ℝ)
    (hNeron metricConstant growthConstant : ℝ)
    (hDegreeK : 0 < degreeK)
    (hRR : ∀ x : D, chi x = rrQuadratic I omega chiO x)
    (hThetaDegree : ∀ n : ℕ,
      chi (E + n • d) = metricConstant - degreeK * thetaHeight n)
    (hThetaGrowth : ∀ n : ℕ,
      |thetaHeight n - (n : ℝ)^2 * hNeron| ≤
        growthConstant * ((n : ℝ) + 1))
    (hHeightNonneg : 0 ≤ hNeron) :
    I.pair d d ≤ 0 := by
  have h := hodge_height_identity_of_rr_theta
    I omega E d chi chiO degreeK thetaHeight
    hNeron metricConstant growthConstant
    hDegreeK hRR hThetaDegree hThetaGrowth
  have hNonneg := mul_nonneg (le_of_lt hDegreeK) hHeightNonneg
  linarith


/-- Conditional whole-degree-zero Hodge index, after the actual geometric
orthogonal decomposition into a fibre-perpendicular Jacobian class and a
vertical divisor.  The vertical sign is supplied by Theorem 4(a,b)
(WeightedFibreHodge after attaching the ACTUAL component intersections);
the horizontal sign is the RR/theta theorem above.

The mathematical gap in this endpoint is the original geometric
orthogonal decomposition hSplit and the actual vertical pairing hVertical.
Neither is a free consequence of the RR equation alone. -/
theorem hodge_index_nonpos_of_vertical_orthogonal_decomposition
    (I : AdditiveIntersection D)
    (omega E total horizontal vertical : D)
    (chi : D → ℝ) (chiO : ℝ)
    (degreeK : ℝ) (thetaHeight : ℕ → ℝ)
    (hNeron metricConstant growthConstant : ℝ)
    (hSplit : total = horizontal + vertical)
    (hOrthogonal : I.pair horizontal vertical = 0)
    (hVertical : I.pair vertical vertical ≤ 0)
    (hDegreeK : 0 < degreeK)
    (hRR : ∀ x : D, chi x = rrQuadratic I omega chiO x)
    (hThetaDegree : ∀ n : ℕ,
      chi (E + n • horizontal) =
        metricConstant - degreeK * thetaHeight n)
    (hThetaGrowth : ∀ n : ℕ,
      |thetaHeight n - (n : ℝ)^2 * hNeron| ≤
        growthConstant * ((n : ℝ) + 1))
    (hHeightNonneg : 0 ≤ hNeron) :
    I.pair total total ≤ 0 := by
  have hHorizontal := hodge_index_nonpos_of_rr_theta
    I omega E horizontal chi chiO degreeK thetaHeight
    hNeron metricConstant growthConstant
    hDegreeK hRR hThetaDegree hThetaGrowth hHeightNonneg
  rw [hSplit]
  have hSquare :
      I.pair (horizontal + vertical) (horizontal + vertical) =
        I.pair horizontal horizontal + I.pair vertical vertical := by
    rw [I.add_left, I.add_right, I.add_right]
    simp only [I.symm vertical horizontal, hOrthogonal,
      add_zero, zero_add]
  rw [hSquare]
  exact add_nonpos hHorizontal hVertical

end ArithCoh.Faltings
