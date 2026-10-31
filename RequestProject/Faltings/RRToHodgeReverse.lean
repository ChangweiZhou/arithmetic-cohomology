import RequestProject.Faltings.RRVariation

/-!
# Faltings 1984, Theorem 4(c): reverse implication from RR to Hodge

The geometric proof on printed p.409 evaluates the metrized determinant/theta
comparison on E + nD, with deg(E) = g-1 and D perpendicular to the fibre
components.  Riemann--Roch gives the coefficient of n^2 in chi(E+nD) as
(D,D)/2.  The theta height has quadratic coefficient the Neron--Tate height.
Thus (D,D) = -2 [K:Q] * h_NT(D).

This module proves the numerical coefficient comparison AND the Hodge sign,
without assuming either as a premise.  Geometric inputs are deliberately
separate: hRR is the original arithmetic Euler-characteristic RR formula;
hThetaDegree is the actual metrized determinant/O(-Theta) degree comparison;
hThetaGrowth expresses theta height = n^2 * Neron--Tate height + O(n).
Only the first input is to be provisionally assumed in this reverse track.
The theta isometry, its finite-type Pic^(g-1) extension and height growth,
and positivity of the actual Jacobian height still require producers.

The dependency is on the existing RRVariation interface only.  This is NOT
yet a proof about the actual Arakelov divisor group or actual Picard scheme.
Do not include this file in the accepted root without a focused kernel check.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings

variable {D : Type*} [AddCommGroup D]

private theorem pair_nsmul_right
    (I : AdditiveIntersection D) (a b : D) (n : ℕ) :
    I.pair a (n • b) = (n : ℝ) * I.pair a b := by
  induction n with
  | zero =>
      simp only [zero_smul, I.zero_right, Nat.cast_zero, zero_mul]
  | succ n ih =>
      rw [succ_nsmul, I.add_right, ih]
      push_cast
      ring

private theorem pair_nsmul_left
    (I : AdditiveIntersection D) (a b : D) (n : ℕ) :
    I.pair (n • a) b = (n : ℝ) * I.pair a b := by
  calc
    I.pair (n • a) b = I.pair b (n • a) := I.symm _ _
    _ = (n : ℝ) * I.pair b a := pair_nsmul_right I b a n
    _ = (n : ℝ) * I.pair a b := by rw [I.symm b a]

/-- Exactly the polynomial RR expansion along E + nD.
This is DERIVED from the existing symmetric biadditive pairing and the
RR quadratic expression, not introduced as a hypothesis. -/
theorem rrQuadratic_translate_nsmul
    (I : AdditiveIntersection D) (omega E d : D) (chiO : ℝ) (n : ℕ) :
    rrQuadratic I omega chiO (E + n • d) =
      (n : ℝ)^2 * I.pair d d / 2 +
        (n : ℝ) * (I.pair E d - I.pair d omega / 2) +
        rrQuadratic I omega chiO E := by
  have h := rrQuadratic_add I omega chiO E (n • d)
  have hED : I.pair E (n • d) = (n : ℝ) * I.pair E d :=
    pair_nsmul_right I E d n
  have hSelf :
      I.pair (n • d) ((n • d) - omega) =
        (n : ℝ)^2 * I.pair d d - (n : ℝ) * I.pair d omega := by
    rw [I.sub_right,
      pair_nsmul_left I d (n • d) n,
      pair_nsmul_right I d d n,
      pair_nsmul_left I d omega n]
    ring
  rw [hED, hSelf] at h
  linarith

/-- A quadratic polynomial bounded in absolute value by a linear function
on all natural numbers has zero quadratic coefficient.  No limit theorem or
unjustified coefficient-comparison meta-rule is used. -/
private theorem quadraticCoeff_nonpos_of_linear_upper
    (a b c C : ℝ)
    (hUpper : ∀ n : ℕ,
      a * (n : ℝ)^2 + b * (n : ℝ) + c ≤ C * ((n : ℝ) + 1)) :
    a ≤ 0 := by
  by_contra hNot
  have ha : 0 < a := lt_of_not_ge hNot
  let T : ℝ := |b| + |c| + |C| + 1
  have hT : 0 < T := by dsimp [T]; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * T / a + 2)
  have hDivNonneg : 0 ≤ 2 * T / a :=
    div_nonneg (le_of_lt (by positivity : 0 < 2 * T)) (le_of_lt ha)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have haN : 2 * T < a * (n : ℝ) := by
    have hd : 2 * T / a < (n : ℝ) := by linarith
    calc
      2 * T < (n : ℝ) * a := (div_lt_iff₀ ha).mp hd
      _ = a * (n : ℝ) := mul_comm _ _
  have haNsq : 2 * T * (n : ℝ) < a * (n : ℝ)^2 := by
    have hh := mul_lt_mul_of_pos_right haN hnpos
    nlinarith
  have hb : -|b| * (n : ℝ) ≤ b * (n : ℝ) :=
    mul_le_mul_of_nonneg_right (neg_abs_le b) (le_of_lt hnpos)
  have hc : -|c| * (n : ℝ) ≤ c := by
    have ht : 0 ≤ |c| * ((n : ℝ) - 1) :=
      mul_nonneg (abs_nonneg c) (by linarith)
    nlinarith [neg_abs_le c]
  have hC : C * ((n : ℝ) + 1) ≤ 2 * |C| * (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right
      (le_abs_self C) (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1)
    have h2 : 0 ≤ |C| * ((n : ℝ) - 1) :=
      mul_nonneg (abs_nonneg C) (by linarith)
    nlinarith
  have hRemainderPos : 0 < (|b| + |c| + 2) * (n : ℝ) :=
    mul_pos (by positivity) hnpos
  have hBoundN := hUpper n
  dsimp [T] at haNsq
  nlinarith [abs_nonneg b, abs_nonneg c, abs_nonneg C]

private theorem quadraticCoeff_zero_of_linear_abs_bound
    (a b c C : ℝ)
    (hBound : ∀ n : ℕ,
      |a * (n : ℝ)^2 + b * (n : ℝ) + c| ≤
        C * ((n : ℝ) + 1)) :
    a = 0 := by
  have hUpper (n : ℕ) :
      a * (n : ℝ)^2 + b * (n : ℝ) + c ≤
        C * ((n : ℝ) + 1) :=
    (abs_le.mp (hBound n)).2
  have hLower (n : ℕ) :
      (-a) * (n : ℝ)^2 + (-b) * (n : ℝ) + (-c) ≤
        C * ((n : ℝ) + 1) := by
    have hh := (abs_le.mp (hBound n)).1
    nlinarith
  have h1 := quadraticCoeff_nonpos_of_linear_upper a b c C hUpper
  have h2 := quadraticCoeff_nonpos_of_linear_upper (-a) (-b) (-c) C hLower
  linarith

/-- **Conditional Faltings 1984 Theorem 4(c), numerical content.**

For degree-zero d orthogonal to all original fibre components, the
geometric determinant/theta comparison should produce hThetaDegree with
E of degree g-1.  Its theta height satisfies hThetaGrowth, with
hNeron the canonical Neron--Tate height of O(d).

The theorem below proves the exact factor and sign
    (d,d) = -2 [K:Q] hNeron(d).
It assumes arithmetic RR but NOT the Hodge sign or this identity.

The hypotheses hThetaDegree and hThetaGrowth are major mathematical
predecessors, NOT innocuous algebraic conditions and NOT proved here.
-/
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


/-!
## Faltings Theorem 5(b), p.410: horizontal-section inequality

For genus g = m+1 > 1, a horizontal section S satisfies adjunction
(S,S)=-(S,omega).  Applying the previous Hodge index to the
degree-zero divisor 2m*S-omega gives
  (omega,omega) <= 4m(m+1)*(omega,S).
This is exactly the source's canonical lower bound in its integral
denominator-free form.  No independent "canonical positivity" or
desired lower inequality is assumed; the difficult producer remains
the genuine theta/Hodge comparison for 2m*S-omega.
-/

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

/-! ## Port note (Z lane, M21a follow-up, 2026-10-31)

This file had never been built. Minimal compile fix:
`canonical_section_bound_of_hodge`, step `hHodge`: `simpa only [hExpanded] using
hDegreeZeroHodge` failed, because simp does not see through `let q := 2 * m`. Replaced by
`rw [← hExpanded]; exact hDegreeZeroHodge`. Proof-only; no statement changed.
-/
