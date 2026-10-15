import RequestProject.Faltings.RRToHodgeNsmul
import RequestProject.Faltings.RRToHodgeCoeff

/-!
# Faltings 1984, Theorem 4(c): height identity from RR and theta

For degree-zero d orthogonal to all original fibre components, the
geometric determinant/theta comparison should produce hThetaDegree with
E of degree g-1.  Its theta height satisfies hThetaGrowth, with
hNeron the canonical Neron--Tate height of O(d).

Proves the exact factor and sign
    (d,d) = -2 [K:Q] hNeron(d).
Assumes arithmetic RR but NOT the Hodge sign or this identity.

The hypotheses hThetaDegree and hThetaGrowth are major mathematical
predecessors, NOT innocuous algebraic conditions and NOT proved here.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings

variable {D : Type*} [AddCommGroup D]

/-- **Conditional Faltings 1984 Theorem 4(c), numerical content.** -/
theorem hodge_height_identity_of_rr_theta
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
        growthConstant * ((n : ℝ) + 1)) :
    I.pair d d = -2 * degreeK * hNeron := by
  let a : ℝ := I.pair d d / 2 + degreeK * hNeron
  let b : ℝ := I.pair E d - I.pair d omega / 2
  let c : ℝ := rrQuadratic I omega chiO E - metricConstant
  have hExact (n : ℕ) :
      a * (n : ℝ)^2 + b * (n : ℝ) + c =
        -(degreeK * (thetaHeight n - (n : ℝ)^2 * hNeron)) := by
    calc
      _ = rrQuadratic I omega chiO (E + n • d) -
            metricConstant + degreeK * hNeron * (n : ℝ)^2 := by
          rw [rrQuadratic_translate_nsmul]
          dsimp [a, b, c]
          ring
      _ = chi (E + n • d) -
            metricConstant + degreeK * hNeron * (n : ℝ)^2 := by
          rw [hRR (E + n • d)]
      _ = _ := by
          rw [hThetaDegree n]
          ring
  have hAbs (n : ℕ) :
      |a * (n : ℝ)^2 + b * (n : ℝ) + c| ≤
        (degreeK * growthConstant) * ((n : ℝ) + 1) := by
    calc
      _ = degreeK *
          |thetaHeight n - (n : ℝ)^2 * hNeron| := by
        rw [hExact n, abs_neg, abs_mul, abs_of_pos hDegreeK]
      _ ≤ degreeK * (growthConstant * ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (hThetaGrowth n) (le_of_lt hDegreeK)
      _ = _ := by ring
  have hA := quadraticCoeff_zero_of_linear_abs_bound
    a b c (degreeK * growthConstant) hAbs
  dsimp [a] at hA
  linarith

end ArithCoh.Faltings
