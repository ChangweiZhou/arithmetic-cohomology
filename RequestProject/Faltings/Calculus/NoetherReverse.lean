import RequestProject.DRR.Noether.PoweredComparison

/-!
# Faltings 1984, Theorem 6: reverse endpoint with actual finite node corrections

This is the Noether step of the backwards §6 -> §5 -> §4 sweep.
The finite correction is the *constructed* cotangent-cokernel fractional
lattice from DRR.Noether.Boundary, not an arbitrary real delta.

A single powered integral comparison and its actual archimedean norm
give the formula. In particular, this file does NOT supply (or assume):
* a global geometric Mumford comparison on the original surface;
* identification of the kappa fractional line with <omega,omega>;
* the original normalised Euler-characteristic metric on lambda(omega);
* identification of the residual archimedean term with Faltings delta.

These are precisely the visible geometric predecessors of Theorem 6.
This file is deliberately outside the Faltings umbrella import until a
focused Lean/kernel check has been performed.
-/

set_option autoImplicit false
noncomputable section

open NumberField ArithCoh.Parshin ArithCoh.DRR.Noether
open scoped BigOperators nonZeroDivisors

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/--
Reverse Noether with the ORIGINAL finite node correction, computed from
cotangent-cokernel lengths. The only comparison input is one actual
nonzero powered generic scalar, its equality on fractional lattices,
and its archimedean norm formula. No numerical Noether equality is an
input. The analytic correction `a` remains explicit.

For a semistable geometric node the e-factor specializes to its local
thickness; identifying the node chart family with the given surface
remains a separate geometric construction.
-/
theorem noether_node_family_of_powered_mumford
    {Z : Type} [Fintype Z]
    (P : Z → Ideal (𝓞 K)) [∀ z, (P z).IsMaximal]
    (hP : ∀ z, P z ≠ ⊥)
    (S : Z → Type) [∀ z, CommRing (S z)] [∀ z, Algebra (𝓞 K) (S z)]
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
        (N : ℝ) * (kappa.logMetric w + (boundaryCorrection P hP S t e).logMetric w) =
        (N : ℝ) * (12 * lambda.logMetric w + a w)) :
    12 * lambda.degree =
      kappa.degree +
        (∑ z : Z,
          (e z * Module.finrank (𝓞 K ⧸ P z) (S z ⧸ Ideal.span {t z}) : ℕ) *
            Real.log (Nat.card (𝓞 K ⧸ P z))) +
        ∑ w : InfinitePlace K, (w.mult : ℝ) * a w := by
  have h := noether_degree_of_powered_integral_norm
    lambda kappa (boundaryCorrection P hP S t e)
    hN b hb hIntegral a hNorm
  simpa only [boundaryCorrection_degree P hP S t ht e] using h

/--
Paper-level numerical Noether from the preceding actual-node calculation,
once the original (still missing) geometric metric and intersection
identifications are supplied. Neither identification is made by the
Picard-class Serre theorem alone.
-/
theorem noether_chiOmega_of_node_comparison
    {Z : Type} [Fintype Z]
    (P : Z → Ideal (𝓞 K)) [∀ z, (P z).IsMaximal]
    (hP : ∀ z, P z ≠ ⊥)
    (S : Z → Type) [∀ z, CommRing (S z)] [∀ z, Algebra (𝓞 K) (S z)]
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
        (N : ℝ) * (kappa.logMetric w + (boundaryCorrection P hP S t e).logMetric w) =
        (N : ℝ) * (12 * lambda.logMetric w + a w))
    (chiOmega omegaSquare : ℝ)
    (hChiOmega : chiOmega = lambda.degree)
    (hOmegaSquare : omegaSquare = kappa.degree) :
    chiOmega =
      (omegaSquare +
        (∑ z : Z,
          (e z * Module.finrank (𝓞 K ⧸ P z) (S z ⧸ Ideal.span {t z}) : ℕ) *
            Real.log (Nat.card (𝓞 K ⧸ P z))) +
        ∑ w : InfinitePlace K, (w.mult : ℝ) * a w) / 12 := by
  have h := noether_node_family_of_powered_mumford
    P hP S t ht e lambda kappa hN b hb hIntegral a hNorm
  rw [← hChiOmega, ← hOmegaSquare] at h
  linarith

end ArithCoh.Faltings.Calculus
