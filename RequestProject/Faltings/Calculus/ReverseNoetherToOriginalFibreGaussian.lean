import RequestProject.Faltings.Calculus.ReverseNodeNoetherToRR
import RequestProject.Faltings.Calculus.ReverseFibreWeightedMatrixBridge
import RequestProject.Faltings.Calculus.ReverseThetaClassCoercivity

/-!
# Faltings 1984: joined conditional §6 -> §4 -> §5 -> §8 producer

This is the reverse strategy applied to the ORIGINAL finite/infinite
Arakelov divisor bookkeeping, not a second arithmetic-zeta abstraction.

The single composite starts from the constructed node-cotangent
Noether correction (given a powered Mumford comparison), derives
Riemann–Roch using the existing three geometric insertion rules,
derives Hodge negativity and quantitative class coercivity using the
existing theta/Néron–Tate comparison, and then uses:

  * the original Green/finite-divisor intersection RESTRICTION as input;
  * the constructed real/complex-weighted INFINITE-fibre extension;
  * the proved weighted special-fibre matrix sign;
  * actual section adjunction and the source p.422 presentation.

The two vertical/fibre constants, full p.422 upper expansion, Hodge
nonpositivity and coercive Gaussian conclusion are ALL derived, not
assumed. The surviving inputs are genuine geometric constructions
(e.g. the powered Mumford metric comparison, theta heights,
finite-divisor intersection, principal invariance, actual vertical
matrix, section presentation, and Néron–Tate norm lower bound).

The powered Mumford producer must eventually be established
INDEPENDENTLY of Faltings RR to avoid a circular unconditional proof.

Source: Faltings, Calculus on arithmetic surfaces, §§2,4,5,6,8,
especially original printed pages 405-406, 409, 411-416, 421-422.

WARNING: pending focused Lean typecheck and kernel-axiom audit.
-/

set_option autoImplicit false
noncomputable section
open NumberField ArithCoh.Parshin ArithCoh.DRR.Noether
open scoped BigOperators nonZeroDivisors

namespace ArithCoh.Faltings.Calculus

open ArithCoh.Faltings ArithCoh.Faltings.Arithmetic

variable {K : Type} [Field K] [NumberField K]
variable {Prime ι V : Type*} [Fintype ι] [Fintype V]

/-- The first source-connected continuous chain from §6 Noether nodes,
through §4 RR and §5 theta/Hodge, to the §8 coercive class bound.

Crucially, there is NO hNoether, hRR, hHodge, hClassExpansion,
hVerticalNegative, hFibreDegreePairing or hClassCoercive premise.
Only the geometric inputs from the earlier sections remain explicit.
-/
theorem reverse_node_rr_theta_to_arithmetic_class_gaussian
    {Z : Type} [Fintype Z]
    (nodes : Z → Ideal (𝓞 K)) [∀ z, (nodes z).IsMaximal]
    (hNodes : ∀ z, nodes z ≠ ⊥)
    (T : Z → Type) [∀ z, CommRing (T z)]
    [∀ z, Algebra (𝓞 K) (T z)]
    (t : ∀ z, T z)
    (ht : ∀ z, ∀ s : T z, t z * s = 0 → s = 0)
    (e : Z → ℕ)
    [∀ z, Module (𝓞 K ⧸ nodes z) (T z ⧸ Ideal.span {t z})]
    [∀ z, IsScalarTower (𝓞 K) (𝓞 K ⧸ nodes z)
      (T z ⧸ Ideal.span {t z})]
    [∀ z, Module.Finite (𝓞 K ⧸ nodes z)
      (T z ⧸ Ideal.span {t z})]
    (lambdaLine kappaLine : MetrizedFractionalLine K)
    {N : ℕ} (hN : N ≠ 0) (b : K) (hb : b ≠ 0)
    (hIntegral :
      FractionalIdeal.spanSingleton (𝓞 K)⁰ b *
        lambdaLine.lattice ^ (12 * N) =
        (kappaLine.lattice *
          (boundaryCorrection nodes hNodes T t e).lattice) ^ N)
    (alpha : InfinitePlace K → ℝ)
    (hNorm : ∀ w : InfinitePlace K,
      Real.log (w b) +
        (N : ℝ) * (kappaLine.logMetric w +
          (boundaryCorrection nodes hNodes T t e).logMetric w) =
        (N : ℝ) * (12 * lambdaLine.logMetric w + alpha w))
    (finiteI : AdditiveIntersection (FiniteWeilFormal Prime))
    (degree : FiniteWeilFormal Prime →+ ℝ)
    (omega Eref D₀ E verticalCorrection principal :
      FormalArakelovDivisor Prime (NumberField.InfinitePlace K))
    (S : ι → FormalArakelovDivisor Prime (NumberField.InfinitePlace K))
    (r : NumberField.InfinitePlace K → ℝ)
    (chi :
      FormalArakelovDivisor Prime (NumberField.InfinitePlace K) → ℝ)
    (degreeK : ℝ)
    (horizontal vertical infinite :
      FormalArakelovDivisor Prime (NumberField.InfinitePlace K) → Prop)
    (thetaHeight : ι → ι → ℕ → ℝ)
    (neronHeight thetaConstant growthConstant : ι → ι → ℝ)
    (thetaClass : ℕ → ℝ)
    (neronClass thetaClassConstant growthClassConstant : ℝ)
    (M : V → V → ℝ) (fibreMultiplicity fibreCoefficients : V → ℝ)
    (g lambdaHeight kappa B C size : ℝ)
    (hg : 0 < g)
    (hd : (0 : ℝ) < (Fintype.card ι : ℝ))
    (hkappa : 0 < kappa)
    (hDegreeK : 0 < degreeK)
    (hOmegaComparison :
      (arakelovInfinityExtension finiteI degree).pair omega omega =
        kappaLine.degree)
    (hMetricSerre : chi 0 = lambdaLine.degree)
    (hHorizontal : ∀ d c, horizontal c →
      chi (d + c) - chi d =
        (arakelovInfinityExtension finiteI degree).pair
          c (2 • d + c - omega) / 2)
    (hVertical : ∀ d c, vertical c →
      chi (d + c) - chi d =
        (arakelovInfinityExtension finiteI degree).pair
          c (2 • d + c - omega) / 2)
    (hInfinite : ∀ d c, infinite c →
      chi (d + c) - chi d =
        (arakelovInfinityExtension finiteI degree).pair
          c (2 • d + c - omega) / 2)
    (hDecompose : ∀ d, ∃ xs : List
        (FormalArakelovDivisor Prime (NumberField.InfinitePlace K)),
      (∀ c ∈ xs, horizontal c ∨ vertical c ∨ infinite c) ∧ xs.sum = d)
    (hThetaDegree : ∀ (i j : ι) (n : ℕ),
      chi (Eref + n • (S i - S j)) =
        thetaConstant i j - degreeK * thetaHeight i j n)
    (hThetaGrowth : ∀ (i j : ι) (n : ℕ),
      |thetaHeight i j n - (n : ℝ)^2 * neronHeight i j| ≤
        growthConstant i j * ((n : ℝ) + 1))
    (hNeronNonneg : ∀ i j, 0 ≤ neronHeight i j)
    (hThetaDegreeClass : ∀ n : ℕ,
      chi (Eref + n • E) =
        thetaClassConstant - degreeK * thetaClass n)
    (hThetaGrowthClass : ∀ n : ℕ,
      |thetaClass n - (n : ℝ)^2 * neronClass| ≤
        growthClassConstant * ((n : ℝ) + 1))
    (hNeronCoercive :
      kappa * size^2 ≤ 2 * degreeK * neronClass)
    (hAdjunction : ∀ i,
      (arakelovInfinityExtension finiteI degree).pair
        (S i) (S i) +
        (arakelovInfinityExtension finiteI degree).pair
          (S i) omega = 0)
    (hSectionPresentation :
      (∑ i : ι, S i) =
        D₀ + E +
          includeInfinite Prime (NumberField.InfinitePlace K) r +
          verticalCorrection + principal)
    (hPrincipal : ∀ X,
      (arakelovInfinityExtension finiteI degree).pair
        principal X = 0)
    (hDegreeBase :
      degree (D₀ + E).1 = (Fintype.card ι : ℝ))
    (hDegreeOmega : degree omega.1 = 2 * g - 2)
    (hMass : archFibreMass r = lambdaHeight)
    (hVerticalBase :
      (arakelovInfinityExtension finiteI degree).pair
        verticalCorrection (D₀ + E) = 0)
    (hVerticalFibre :
      (arakelovInfinityExtension finiteI degree).pair
        verticalCorrection
          (includeInfinite Prime (NumberField.InfinitePlace K) r) = 0)
    (hVerticalOmega :
      (arakelovInfinityExtension finiteI degree).pair
        verticalCorrection omega = 0)
    (hVerticalMatrix :
      (arakelovInfinityExtension finiteI degree).pair
        verticalCorrection verticalCorrection =
          componentIntersection M fibreCoefficients fibreCoefficients)
    (hFibreMultiplicities : ∀ v, 0 < fibreMultiplicity v)
    (hSym : ∀ i j, M i j = M j i)
    (hFibre : ∀ i,
      (∑ j : V, M i j * fibreMultiplicity j) = 0)
    (hOff : ∀ i j, i ≠ j → 0 ≤ M i j)
    (hClassLinear :
      2 * (arakelovInfinityExtension finiteI degree).pair D₀ E +
        (Fintype.card ι : ℝ) *
          (arakelovInfinityExtension finiteI degree).pair omega E ≤
        B * size)
    (hClassConstant :
      (arakelovInfinityExtension finiteI degree).pair D₀ D₀ +
        (Fintype.card ι : ℝ) *
          (arakelovInfinityExtension finiteI degree).pair omega D₀ ≤ C) :
    ((kappa / 2) * size^2 -
      (B^2 / (2 * kappa) + C)) /
      (2 * g * (Fintype.card ι : ℝ)) ≤ lambdaHeight := by
  let I := arakelovInfinityExtension (K := K) finiteI degree
  let finiteDelta : ℝ :=
    ∑ z : Z,
      (e z * Module.finrank (𝓞 K ⧸ nodes z)
        (T z ⧸ Ideal.span {t z}) : ℕ) *
        Real.log (Nat.card (𝓞 K ⧸ nodes z))
  let infiniteDelta : ℝ :=
    ∑ w : InfinitePlace K, (w.mult : ℝ) * alpha w
  -- §6 Noether: the finite node lengths are produced in the earlier
  -- cotangent-cokernel module and are NOT synthetic scalar metadata.
  have hNode :
      12 * lambdaLine.degree =
        kappaLine.degree + finiteDelta + infiniteDelta :=
    noether_node_family_of_powered_mumford
      nodes hNodes T t ht e lambdaLine kappaLine
      hN b hb hIntegral alpha hNorm
  have hNoether :
      12 * lambdaLine.degree =
        I.pair omega omega + finiteDelta + infiniteDelta := by
    rw [hOmegaComparison]
    exact hNode
  -- §4: arithmetic RR is derived from exactly the three stated
  -- geometric Euler-characteristic insertion rules.
  have hRR (x :
      FormalArakelovDivisor Prime (NumberField.InfinitePlace K)) :
      chi x = rrQuadratic I omega
        ((I.pair omega omega + finiteDelta + infiniteDelta) / 12) x := by
    have h := rr_with_noether_constant_of_three_rules
      I omega chi lambdaLine.degree (I.pair omega omega)
      finiteDelta infiniteDelta horizontal vertical infinite
      hMetricSerre hNoether
      hHorizontal hVertical hInfinite hDecompose x
    simpa only [rrQuadratic] using h
  -- §5: the theta height law gives both (i) Hodge negativity of
  -- differences of sections and (ii) QUANTITATIVE class coercivity.
  have hHodge (i j : ι) :
      I.pair (S i - S j) (S i - S j) ≤ 0 :=
    hodge_index_nonpos_of_rr_theta
      I omega Eref (S i - S j) chi
      ((I.pair omega omega + finiteDelta + infiniteDelta) / 12)
      degreeK (thetaHeight i j)
      (neronHeight i j) (thetaConstant i j)
      (growthConstant i j)
      hDegreeK hRR (hThetaDegree i j) (hThetaGrowth i j)
      (hNeronNonneg i j)
  have hClassCoercive :
      kappa * size^2 ≤ -I.pair E E :=
    class_intersection_coercive_of_rr_theta
      I omega Eref E chi
      ((I.pair omega omega + finiteDelta + infiniteDelta) / 12)
      degreeK thetaClass neronClass thetaClassConstant
      growthClassConstant kappa size
      hDegreeK hRR hThetaDegreeClass hThetaGrowthClass
      hNeronCoercive
  -- Original §8 p.422: section adjunction plus Hodge, then the
  -- precise source divisor class expansion. The infinite-place
  -- fibre formulas and the vertical matrix sign are PRODUCED.
  have hSectionBound :
      0 ≤ I.pair (∑ i : ι, S i) (∑ i : ι, S i) +
        (Fintype.card ι : ℝ) *
          I.pair (∑ i : ι, S i) omega :=
    effective_section_sum_quadratic_nonneg
      I S omega hAdjunction hHodge
  have hClassExpansion :=
    p422_expansion_from_infinite_fibres_and_weighted_matrix
      finiteI degree D₀ E verticalCorrection principal omega S r
      M fibreMultiplicity fibreCoefficients g lambdaHeight
      hSectionPresentation hPrincipal hDegreeBase hDegreeOmega
      hMass hVerticalBase hVerticalFibre hVerticalOmega
      hVerticalMatrix hFibreMultiplicities hSym hFibre hOff
  have hEffective :
      0 ≤ I.pair (D₀ + E) (D₀ + E) +
        2 * g * (Fintype.card ι : ℝ) * lambdaHeight +
        (Fintype.card ι : ℝ) * I.pair omega (D₀ + E) :=
    le_trans hSectionBound hClassExpansion
  -- The paper's p.421 Gaussian class lower bound follows by
  -- the EXISTING, independently written square-completion theorem.
  exact divisorClass_lambda_coercive
    I D₀ E omega g (Fintype.card ι : ℝ) lambdaHeight
    kappa B C size hg hd hkappa
    hClassCoercive hClassLinear hClassConstant hEffective

end ArithCoh.Faltings.Calculus

/-! ## Port note (Z lane, M21a follow-up, 2026-10-31)

This file had never been built. Minimal compile fix:
The same stuck-`K` fix as in ReverseFibreWeightedMatrixBridge: the untyped
`let I := arakelovInfinityExtension finiteI degree` became
`arakelovInfinityExtension (K := K) finiteI degree`. Proof-only; no statement changed.
-/
