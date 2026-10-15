import RequestProject.Faltings.RRVariation

/-!
# Faltings 1984, §5: the theta-height input package (Theorem 4c)

For a divisor `d` of degree zero (perpendicular to all fibre components),
the Euler characteristic `chi (E + n • d)` is computed by the theta height
`thetaHeight n` on the Jacobian: this is the degree of the determinant line
bundle identified with `𝒪(−Θ)`.  The theta height grows quadratically, with
leading coefficient the Néron–Tate canonical height `hNeron ≥ 0` of `𝒪(d)`
(Faltings 1984, pp. 408–409; the Hodge index theorem §5).

This bundles the three named hypotheses `hThetaDegree`, `hThetaGrowth`,
and `hHeightNonneg` consumed by `hodge_height_identity_of_rr_theta` (and
its downstream uses in `RRToHodgeIndex` / `RRToHodgeCanonical`) into a
single structured geometric input.  It mirrors the Calculus-level
`NeronTateInput` (`HodgeIndex_Interfaces.lean`), but at the top level with
the exact signatures the RR-to-Hodge chain needs.

These are genuine geometric inputs from the Jacobian/theta theory, NOT
proved here and NOT derivable from the arithmetic Riemann–Roch axioms.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings

variable {D : Type*} [AddCommGroup D]

/-- Named input for Faltings 1984 §5 (Theorem 4c): the theta-height package.

`thetaDegree` is the degree formula: `chi` of the translate `E + n • d`
equals a metric constant minus `[K:ℚ]` times the theta height.  `thetaGrowth`
is the Néron–Tate quadratic growth estimate for the theta height.
`heightNonneg` is the nonnegativity of the canonical height. -/
structure ThetaHeightData (chi : D → ℝ) (degreeK : ℝ) (E d : D) where
  thetaHeight : ℕ → ℝ
  hNeron : ℝ
  metricConstant : ℝ
  growthConstant : ℝ
  heightNonneg : 0 ≤ hNeron
  thetaDegree : ∀ n : ℕ,
    chi (E + n • d) = metricConstant - degreeK * thetaHeight n
  thetaGrowth : ∀ n : ℕ,
    |thetaHeight n - (n : ℝ) ^ 2 * hNeron| ≤ growthConstant * ((n : ℝ) + 1)

end ArithCoh.Faltings
