import RequestProject.Faltings.Calculus.NoetherReverse
import RequestProject.Faltings.NoetherToRRReverse

/-!
# Faltings 1984, reverse §6 -> §4: real nodes feed the RR constant

Unlike a hypothetical scalar Noether axiom, the Noether premise here
is obtained from the EXISTING proof
`noether_node_family_of_powered_mumford`.
Its finite correction is the actually constructed node-cotangent
cokernel and its fractional-ideal logarithmic degree.

That computed constant is inserted into the EXISTING three-case
divisor induction `rr_with_noether_constant_of_three_rules`.

Hypotheses which remain genuinely geometric and visible:
- the powered global Mumford comparison and its archimedean metric;
- identifying the kappa metrized fractional line with the ORIGINAL
  self-intersection of the canonical bundle;
- metric Serre duality chi(O)=degree(lambda(omega));
- the actual three local arithmetic Euler-characteristic increments;
- finite divisor decomposition into permitted additions.

No arithmetic RR, Noether *numerical formula*, or arbitrary
`chiO` value is supplied as an assumption. This is a conditional
source-level producer of the earlier RR interface, not the full
geometric Faltings theorem. Do not import into the root until
focused typecheck/axiom audit.
-/

set_option autoImplicit false
noncomputable section
open NumberField ArithCoh.Parshin ArithCoh.DRR.Noether
open scoped BigOperators nonZeroDivisors

namespace ArithCoh.Faltings.Calculus

open ArithCoh.Faltings

variable {K : Type} [Field K] [NumberField K]
variable {D : Type*} [AddCommGroup D]

theorem rr_of_actual_node_noether_three_insertion_rules
    {Z : Type} [Fintype Z]
    (P : Z → Ideal (𝓞 K)) [∀ z, (P z).IsMaximal]
    (hP : ∀ z, P z ≠ ⊥)
    (S : Z → Type) [∀ z, CommRing (S z)]
    [∀ z, Algebra (𝓞 K) (S z)]
    (t : ∀ z, S z)
    (ht : ∀ z, ∀ s : S z, t z * s = 0 → s = 0)
    (e : Z → ℕ)
    [∀ z, Module (𝓞 K ⧸ P z) (S z ⧸ Ideal.span {t z})]
    [∀ z, IsScalarTower (𝓞 K) (𝓞 K ⧸ P z) (S z ⧸ Ideal.span {t z})]
    [∀ z, Module.Finite (𝓞 K ⧸ P z) (S z ⧸ Ideal.span {t z})]
    (lambda kappa : MetrizedFractionalLine K)
    {N : ℕ} (hN : N ≠ 0) (b : K) (hb : b ≠ 0)
    (hIntegral :
      FractionalIdeal.spanSingleton (𝓞 K)⁰ b * lambda.lattice ^ (12 * N) =
        (kappa.lattice * (boundaryCorrection P hP S t e).lattice) ^ N)
    (a : InfinitePlace K → ℝ)
    (hNorm : ∀ w : InfinitePlace K,
      Real.log (w b) +
        (N : ℝ) * (kappa.logMetric w +
          (boundaryCorrection P hP S t e).logMetric w) =
        (N : ℝ) * (12 * lambda.logMetric w + a w))
    (I : AdditiveIntersection D) (omega : D) (chi : D → ℝ)
    (horizontal vertical infinite : D → Prop)
    (hOmegaComparison : I.pair omega omega = kappa.degree)
    (hMetricSerre : chi 0 = lambda.degree)
    (hHorizontal : ∀ d c, horizontal c →
      chi (d + c) - chi d = I.pair c (2 • d + c - omega) / 2)
    (hVertical : ∀ d c, vertical c →
      chi (d + c) - chi d = I.pair c (2 • d + c - omega) / 2)
    (hInfinite : ∀ d c, infinite c →
      chi (d + c) - chi d = I.pair c (2 • d + c - omega) / 2)
    (hDecompose : ∀ d : D, ∃ xs : List D,
      (∀ c ∈ xs, horizontal c ∨ vertical c ∨ infinite c) ∧ xs.sum = d)
    (x : D) :
    chi x = I.pair x (x - omega) / 2 +
      (I.pair omega omega +
        (∑ z : Z,
          (e z * Module.finrank (𝓞 K ⧸ P z)
            (S z ⧸ Ideal.span {t z}) : ℕ) *
              Real.log (Nat.card (𝓞 K ⧸ P z))) +
        ∑ w : InfinitePlace K, (w.mult : ℝ) * a w) / 12 := by
  have hNoether := noether_node_family_of_powered_mumford
    P hP S t ht e lambda kappa hN b hb hIntegral a hNorm
  have hRR := rr_with_noether_constant_of_three_rules
    I omega chi lambda.degree kappa.degree
    (∑ z : Z,
      (e z * Module.finrank (𝓞 K ⧸ P z)
        (S z ⧸ Ideal.span {t z}) : ℕ) *
          Real.log (Nat.card (𝓞 K ⧸ P z)))
    (∑ w : InfinitePlace K, (w.mult : ℝ) * a w)
    horizontal vertical infinite
    hMetricSerre hNoether
    hHorizontal hVertical hInfinite hDecompose x
  rw [← hOmegaComparison] at hRR
  exact hRR

end ArithCoh.Faltings.Calculus
