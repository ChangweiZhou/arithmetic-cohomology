import RequestProject.Faltings.RRToHodgeNsmul
import RequestProject.Faltings.RRToHodgeIndex

/-!
# Faltings Theorem 5(b), p.410: horizontal-section inequality

For genus g = m+1 > 1, a horizontal section S satisfies adjunction
(S,S)=-(S,omega).  Applying the previous Hodge index to the
degree-zero divisor 2m*S-omega gives
  (omega,omega) <= 4m(m+1)*(omega,S).
This is exactly the source's canonical lower bound in its integral
denominator-free form.  No independent "canonical positivity" or
desired lower inequality is assumed; the difficult producer remains
the genuine theta/Hodge comparison for 2m*S-omega.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings

variable {D : Type*} [AddCommGroup D]

/-- The p.410 Hodge/adjunction step, preserving the integral divisor
2(g-1) S - omega, instead of trying an invalid real scalar multiple
of an integral Weil divisor. -/
theorem canonical_section_bound_of_hodge
    (I : AdditiveIntersection D) (omega s : D) (m : ℕ)
    (hm : 0 < m)
    (hAdjunction : I.pair s s + I.pair s omega = 0)
    (hDegreeZeroHodge :
      I.pair ((2*m) • s - omega) ((2*m) • s - omega) ≤ 0) :
    I.pair omega omega ≤
      4 * (m : ℝ) * ((m : ℝ) + 1) * I.pair omega s := by
  let q : ℕ := 2 * m
  have hExpanded :
      I.pair (q • s - omega) (q • s - omega) =
        (q : ℝ)^2 * I.pair s s -
          2 * (q : ℝ) * I.pair s omega +
          I.pair omega omega := by
    calc
      _ = I.pair (q • s) (q • s) - I.pair (q • s) omega -
            I.pair omega (q • s) + I.pair omega omega := by
          rw [I.sub_left, I.sub_right, I.sub_right]
          ring
      _ = _ := by
          rw [pair_nsmul_left I s (q • s) q,
            pair_nsmul_right I s s q,
            pair_nsmul_left I s omega q,
            pair_nsmul_right I omega s q,
            I.symm omega s]
          ring
  have hAdjSquare : I.pair s s = -I.pair s omega := by
    linarith [hAdjunction]
  have hHodge :
      (q : ℝ)^2 * I.pair s s -
        2 * (q : ℝ) * I.pair s omega +
        I.pair omega omega ≤ 0 := by
    rw [← hExpanded]
    exact hDegreeZeroHodge
  rw [hAdjSquare] at hHodge
  have hq : (q : ℝ) = 2 * (m : ℝ) := by
    simp [q]
  rw [hq] at hHodge
  rw [I.symm omega s]
  nlinarith

/-- The SAME canonical-section bound obtained from assumed Faltings RR
and independently supplied metric theta/height data.  In this endpoint
Hodge negativity is derived by `hodge_index_nonpos_of_rr_theta`. -/
theorem canonical_section_bound_of_rr_theta
    (I : AdditiveIntersection D) (omega E s : D)
    (m : ℕ) (hm : 0 < m)
    (chi : D → ℝ) (chiO degreeK : ℝ)
    (thetaHeight : ℕ → ℝ)
    (hNeron metricConstant growthConstant : ℝ)
    (hDegreeK : 0 < degreeK)
    (hRR : ∀ x : D, chi x = rrQuadratic I omega chiO x)
    (hThetaDegree : ∀ n : ℕ,
      chi (E + n • ((2*m) • s - omega)) =
        metricConstant - degreeK * thetaHeight n)
    (hThetaGrowth : ∀ n : ℕ,
      |thetaHeight n - (n : ℝ)^2 * hNeron| ≤
        growthConstant * ((n : ℝ) + 1))
    (hHeightNonneg : 0 ≤ hNeron)
    (hAdjunction : I.pair s s + I.pair s omega = 0) :
    I.pair omega omega ≤
      4 * (m : ℝ) * ((m : ℝ) + 1) * I.pair omega s := by
  have hHodge := hodge_index_nonpos_of_rr_theta
    I omega E ((2*m) • s - omega)
    chi chiO degreeK thetaHeight
    hNeron metricConstant growthConstant
    hDegreeK hRR hThetaDegree hThetaGrowth hHeightNonneg
  exact canonical_section_bound_of_hodge
    I omega s m hm hAdjunction hHodge

end ArithCoh.Faltings
