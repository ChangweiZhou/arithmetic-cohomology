import RequestProject.Faltings.NoetherToRRReverse
import RequestProject.Faltings.RRToHodgeReverse
import RequestProject.Faltings.Calculus.DivisorZetaCoerciveGaussian

/-!
# Faltings 1984, reverse proof: §6 -> §4 -> §5 -> §8

This is a genuine COMPOSITION of existing branch declarations, not
another self-contained arithmetic intersection theory.

Source checkpoints:
* §6, pp. 411–416: Noether gives the absolute arithmetic χ constant.
* §4, pp. 405–406: three actual divisor insertion rules imply RR.
* §5, p. 409: metrized theta comparison and quadratic Néron–Tate
  height growth imply the Hodge sign for differences of sections.
* §8, p. 422: section adjunction and that Hodge sign imply
  (D,D) + d(D,ω) >= 0; the divisor-decomposition equality then
  gives a coercive Gaussian lower bound for the class height λ.

Here the RR, Hodge sign, effective-divisor inequality, and coercive
Gaussian conclusion are ALL DERIVED by invoking the previously
written named proofs. No premise assumes one of these conclusions.

Remaining genuinely geometric PREMISES are precisely:
  1. Noether's *metrical* constant and the metrized Serre equality;
  2. actual horizontal/vertical/infinite insertion increments and
     arithmetic-divisor decomposition;
  3. theta-det metric, quadratic growth and nonnegative canonical
     heights for the differences of geometric sections;
  4. section adjunction and the exact p.422 divisor-class decomposition
     identity, including finite/infinite-place normalizations;
  5. a coercive geometric bound for the degree-zero intersection form
     and an upper bound on the linear term.

Thus this file is a conditional reverse-STRATEGY bridge, NOT an
unconditional theorem about the original arithmetic surface. Keep it
out of the umbrella import until focused Lean and axiom checks pass.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

open ArithCoh.Faltings

variable {D ι : Type*} [AddCommGroup D] [Fintype ι]

/-- Connect Noether's absolute constant through RR and theta Hodge
to Faltings's p.422 coercive Gaussian lower bound.

Compared with the three separate conditional tracks:
- no `hRR` premise survives: RR comes from Noether and the three rules;
- no `hHodge` premise for differences survives: it comes from theta;
- no `hEffective` or Gaussian-bound premise survives: it comes
  from section adjunction, Hodge, and the source's one-sided decomposition estimate.

The `hClassExpansion` equality is NOT the desired inequality: it is
the missing geometric calculation of how a positive divisor
decomposes as D0 + E plus archimedean fibres and exceptional components.
-/
theorem reverse_noether_rr_theta_to_zeta_gaussian
    (I : AdditiveIntersection D)
    (omega Eref D₀ E : D) (S : ι → D)
    (chi : D → ℝ)
    (chiOmega finiteDelta infiniteDelta degreeK : ℝ)
    (horizontal vertical infinite : D → Prop)
    (thetaHeight : ι → ι → ℕ → ℝ)
    (neronHeight thetaConstant growthConstant : ι → ι → ℝ)
    (g lambda kappa B C size : ℝ)
    (hg : 0 < g)
    (hd : (0 : ℝ) < (Fintype.card ι : ℝ))
    (hkappa : 0 < kappa)
    (hDegreeK : 0 < degreeK)
    (hMetricSerre : chi 0 = chiOmega)
    (hNoether :
      12 * chiOmega = I.pair omega omega + finiteDelta + infiniteDelta)
    (hHorizontal : ∀ d c, horizontal c →
      chi (d + c) - chi d = I.pair c (2 • d + c - omega) / 2)
    (hVertical : ∀ d c, vertical c →
      chi (d + c) - chi d = I.pair c (2 • d + c - omega) / 2)
    (hInfinite : ∀ d c, infinite c →
      chi (d + c) - chi d = I.pair c (2 • d + c - omega) / 2)
    (hDecompose : ∀ d : D, ∃ xs : List D,
      (∀ c ∈ xs, horizontal c ∨ vertical c ∨ infinite c) ∧ xs.sum = d)
    (hThetaDegree : ∀ (i j : ι) (n : ℕ),
      chi (Eref + n • (S i - S j)) =
        thetaConstant i j - degreeK * thetaHeight i j n)
    (hThetaGrowth : ∀ (i j : ι) (n : ℕ),
      |thetaHeight i j n - (n : ℝ)^2 * neronHeight i j| ≤
        growthConstant i j * ((n : ℝ) + 1))
    (hNeronNonneg : ∀ i j, 0 ≤ neronHeight i j)
    (hAdjunction : ∀ i,
      I.pair (S i) (S i) + I.pair (S i) omega = 0)
    (hClassExpansion :
      I.pair (∑ i : ι, S i) (∑ i : ι, S i) +
          (Fintype.card ι : ℝ) * I.pair (∑ i : ι, S i) omega ≤
        I.pair (D₀ + E) (D₀ + E) +
          2 * g * (Fintype.card ι : ℝ) * lambda +
          (Fintype.card ι : ℝ) * I.pair omega (D₀ + E))
    (hClassCoercive : kappa * size^2 ≤ -I.pair E E)
    (hClassLinear :
      2 * I.pair D₀ E +
        (Fintype.card ι : ℝ) * I.pair omega E ≤ B * size)
    (hClassConstant :
      I.pair D₀ D₀ +
        (Fintype.card ι : ℝ) * I.pair omega D₀ ≤ C) :
    ((kappa / 2) * size ^ 2 -
      (B ^ 2 / (2 * kappa) + C)) /
      (2 * g * (Fintype.card ι : ℝ)) ≤ lambda := by
  -- The RR formula is obtained from the three local geometric
  -- insertions, with the absolute constant fixed by Noether.
  have hRR (x : D) :
      chi x = rrQuadratic I omega
        ((I.pair omega omega + finiteDelta + infiniteDelta) / 12) x := by
    have h := rr_with_noether_constant_of_three_rules
      I omega chi chiOmega (I.pair omega omega)
      finiteDelta infiniteDelta horizontal vertical infinite
      hMetricSerre hNoether hHorizontal hVertical hInfinite hDecompose x
    simpa only [rrQuadratic] using h
  -- Theta height, together with this derived RR, supplies exactly the
  -- Hodge inequality for each degree-zero section difference.
  have hHodge (i j : ι) :
      I.pair (S i - S j) (S i - S j) ≤ 0 := by
    exact hodge_index_nonpos_of_rr_theta
      I omega Eref (S i - S j) chi
      ((I.pair omega omega + finiteDelta + infiniteDelta) / 12)
      degreeK (thetaHeight i j)
      (neronHeight i j) (thetaConstant i j) (growthConstant i j)
      hDegreeK hRR (hThetaDegree i j) (hThetaGrowth i j)
      (hNeronNonneg i j)
  -- This is Faltings p.422, derived from section adjunction and the
  -- Hodge inequality rather than postulated as a zeta hypothesis.
  have hSections :
      0 ≤ I.pair (∑ i : ι, S i) (∑ i : ι, S i) +
        (Fintype.card ι : ℝ) * I.pair (∑ i : ι, S i) omega :=
    effective_section_sum_quadratic_nonneg I S omega hAdjunction hHodge
  have hEffective :
      0 ≤ I.pair (D₀ + E) (D₀ + E) +
        2 * g * (Fintype.card ι : ℝ) * lambda +
        (Fintype.card ι : ℝ) * I.pair omega (D₀ + E) := by
    exact le_trans hSections hClassExpansion
  -- The previously isolated p.421-422 square completion is now fed
  -- by genuine conditional §6, §4 and §5 producers.
  exact divisorClass_lambda_coercive
    I D₀ E omega g (Fintype.card ι : ℝ)
    lambda kappa B C size hg hd hkappa
    hClassCoercive hClassLinear hClassConstant hEffective

end ArithCoh.Faltings.Calculus
