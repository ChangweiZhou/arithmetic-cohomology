import RequestProject.Faltings.Calculus.ReverseNodeNoetherToRR
import RequestProject.Faltings.Calculus.ReverseNoetherRRHodgeZetaGlue

/-!
# Faltings 1984: ONE stitched conditional path §6 -> §4 -> §5 -> §8

This file closes a concrete dependency edge between concurrent
reverse formalization tracks on codex/faltings-branch:

 actual node cotangent corrections + powered metrized Mumford scalar
   -> Noether's absolute chi(omega) formula
   -> three-rule arithmetic RR induction
   -> theta/Neron-Tate Hodge inequality on section differences
   -> section adjunction and p.422 effective-divisor inequality
   -> coercive lower bound for class logarithmic height.

Everything after each arrow is PRODUCED by existing Lean declarations.
The premises remain original GEOMETRIC producers, not the desired
Noether, RR, Hodge, effective inequality or class height lower bound.
Most importantly, the powered Mumford comparison must eventually be
produced without circularly invoking the same Faltings RR conclusion.

This is intentionally NOT added to RequestProject/Faltings.lean until
the source is checked with pinned Lean/Mathlib and #print axioms.
-/

set_option autoImplicit false
noncomputable section
open NumberField ArithCoh.Parshin ArithCoh.DRR.Noether
open scoped BigOperators nonZeroDivisors

namespace ArithCoh.Faltings.Calculus

open ArithCoh.Faltings

variable {K : Type} [Field K] [NumberField K]
variable {D ι : Type*} [AddCommGroup D] [Fintype ι]

/-- The combined reverse source-to-zeta Gaussian endpoint.

Compared to `reverse_noether_rr_theta_to_zeta_gaussian`, its Noether
hypothesis is DISCHARGED by the actual finite-node-correction theorem,
rather than supplied numerically.

The crucial live geometric equalities are the powered Mumford
lattice/metric comparison, `hOmegaComparison` for Deligne pairing,
theta-height comparators, and `hClassExpansion`. They have not been
identified with independently checked actual surface constructions.
-/
theorem reverse_original_node_noether_to_zeta_gaussian
    {Z : Type} [Fintype Z]
    (P : Z → Ideal (𝓞 K)) [∀ z, (P z).IsMaximal]
    (hP : ∀ z, P z ≠ ⊥)
    (T : Z → Type) [∀ z, CommRing (T z)]
    [∀ z, Algebra (𝓞 K) (T z)]
    (t : ∀ z, T z)
    (ht : ∀ z, ∀ s : T z, t z * s = 0 → s = 0)
    (e : Z → ℕ)
    [∀ z, Module (𝓞 K ⧸ P z) (T z ⧸ Ideal.span {t z})]
    [∀ z, IsScalarTower (𝓞 K) (𝓞 K ⧸ P z) (T z ⧸ Ideal.span {t z})]
    [∀ z, Module.Finite (𝓞 K ⧸ P z) (T z ⧸ Ideal.span {t z})]
    (lambdaLine kappaLine : MetrizedFractionalLine K)
    {N : ℕ} (hN : N ≠ 0) (b : K) (hb : b ≠ 0)
    (hIntegral :
      FractionalIdeal.spanSingleton (𝓞 K)⁰ b * lambdaLine.lattice ^ (12 * N) =
        (kappaLine.lattice *
          (boundaryCorrection P hP T t e).lattice) ^ N)
    (a : InfinitePlace K → ℝ)
    (hNorm : ∀ w : InfinitePlace K,
      Real.log (w b) +
        (N : ℝ) * (kappaLine.logMetric w +
          (boundaryCorrection P hP T t e).logMetric w) =
        (N : ℝ) * (12 * lambdaLine.logMetric w + a w))
    (I : AdditiveIntersection D)
    (omega Eref D₀ E : D) (S : ι → D)
    (chi : D → ℝ)
    (degreeK : ℝ)
    (horizontal vertical infinite : D → Prop)
    (thetaHeight : ι → ι → ℕ → ℝ)
    (neronHeight thetaConstant growthConstant : ι → ι → ℝ)
    (g lambdaHeight kappa B C size : ℝ)
    (hg : 0 < g) (hd : (0 : ℝ) < (Fintype.card ι : ℝ))
    (hkappa : 0 < kappa) (hDegreeK : 0 < degreeK)
    (hOmegaComparison : I.pair omega omega = kappaLine.degree)
    (hMetricSerre : chi 0 = lambdaLine.degree)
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
          (Fintype.card ι : ℝ) * I.pair (∑ i : ι, S i) omega =
        I.pair (D₀ + E) (D₀ + E) +
          2 * g * (Fintype.card ι : ℝ) * lambdaHeight +
          (Fintype.card ι : ℝ) * I.pair omega (D₀ + E))
    (hClassCoercive : kappa * size^2 ≤ -I.pair E E)
    (hClassLinear :
      2 * I.pair D₀ E +
        (Fintype.card ι : ℝ) * I.pair omega E ≤ B * size)
    (hClassConstant :
      I.pair D₀ D₀ +
        (Fintype.card ι : ℝ) * I.pair omega D₀ ≤ C) :
    ((kappa / 2) * size^2 -
      (B^2 / (2 * kappa) + C)) /
      (2 * g * (Fintype.card ι : ℝ)) ≤ lambdaHeight := by
  -- This arithmetic Noether constant uses ACTUAL local node length
  -- and the powered Mumford norm comparison, not a numerical axiom.
  have hNode := noether_node_family_of_powered_mumford
    P hP T t ht e lambdaLine kappaLine hN b hb hIntegral a hNorm
  have hNoether :
      12 * lambdaLine.degree =
        I.pair omega omega +
          (∑ z : Z,
            (e z * Module.finrank (𝓞 K ⧸ P z)
              (T z ⧸ Ideal.span {t z}) : ℕ) *
                Real.log (Nat.card (𝓞 K ⧸ P z))) +
          ∑ w : InfinitePlace K, (w.mult : ℝ) * a w := by
    rw [hOmegaComparison]
    exact hNode
  -- Everything from original conditional RR through Hodge, p.422
  -- adjunction, and the Gaussian lower bound is reused byte-exactly.
  exact reverse_noether_rr_theta_to_zeta_gaussian
    I omega Eref D₀ E S chi
    lambdaLine.degree
    (∑ z : Z,
      (e z * Module.finrank (𝓞 K ⧸ P z)
        (T z ⧸ Ideal.span {t z}) : ℕ) *
          Real.log (Nat.card (𝓞 K ⧸ P z)))
    (∑ w : InfinitePlace K, (w.mult : ℝ) * a w)
    degreeK horizontal vertical infinite
    thetaHeight neronHeight thetaConstant growthConstant
    g lambdaHeight kappa B C size
    hg hd hkappa hDegreeK hMetricSerre hNoether
    hHorizontal hVertical hInfinite hDecompose
    hThetaDegree hThetaGrowth hNeronNonneg hAdjunction
    hClassExpansion hClassCoercive hClassLinear hClassConstant

end ArithCoh.Faltings.Calculus
