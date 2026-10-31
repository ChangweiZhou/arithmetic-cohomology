module

public import RequestProject.DRR.Noether.Comparison

/-!
# DRR internal bisection: local cotangent defects to the arithmetic Noether degree

This file *does not* assume that a Picard-class equality induces an integral
isometry. It specializes the already-proved fixed-scalar arithmetic product
formula to the actual finite family of nodal cotangent corrections defined in
`Noether.Boundary`. Thus the boundary contribution is explicitly the sum of
thickness times residue degree times the prime norm logarithm.

The scalar c and (where needed) its original lattice/metric compatibility are
still separate geometric inputs. In particular no canonical Mumford section,
global node chart gluing, or archimedean comparison is manufactured here.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open NumberField ArithCoh.Parshin
open scoped BigOperators nonZeroDivisors

namespace ArithCoh.DRR.Noether

variable {K : Type} [Field K] [NumberField K]

section NodeFamily

variable {Z : Type} [Fintype Z] (P : Z → Ideal (𝓞 K))
  [∀ z, (P z).IsMaximal] (hP : ∀ z, P z ≠ ⊥)
  (S : Z → Type) [∀ z, CommRing (S z)] [∀ z, Algebra (𝓞 K) (S z)]
  (t : ∀ z, S z) (ht : ∀ z, ∀ s : S z, t z * s = 0 → s = 0)
  (e : Z → ℕ)
  [∀ z, Module (𝓞 K ⧸ P z) (S z ⧸ Ideal.span {t z})]
  [∀ z, IsScalarTower (𝓞 K) (𝓞 K ⧸ P z) (S z ⧸ Ideal.span {t z})]
  [∀ z, Module.Finite (𝓞 K ⧸ P z) (S z ⧸ Ideal.span {t z})]

include ht in
/-- Arithmetic Noether *before* discarding the original map's finite and
infinite defects, with the finite node weights computed rather than named. -/
theorem node_noether_degree_ledger
    (lambda kappa : MetrizedFractionalLine K) (c : K) (hc : c ≠ 0) :
    12 * lambda.degree =
      kappa.degree +
        (∑ z, (e z * Module.finrank (𝓞 K ⧸ P z) (S z ⧸ Ideal.span {t z}) : ℕ) *
          Real.log (Nat.card (𝓞 K ⧸ P z))) -
        finiteDefect (lambda.tensorPower 12)
          (kappa.tensor (boundaryCorrection P hP S t e)) c +
        ∑ w : InfinitePlace K, (w.mult : ℝ) *
          infiniteDefect (lambda.tensorPower 12)
            (kappa.tensor (boundaryCorrection P hP S t e)) c w := by
  calc
    12 * lambda.degree =
        kappa.degree + (boundaryCorrection P hP S t e).degree -
          finiteDefect (lambda.tensorPower 12)
            (kappa.tensor (boundaryCorrection P hP S t e)) c +
          ∑ w : InfinitePlace K, (w.mult : ℝ) *
            infiniteDefect (lambda.tensorPower 12)
              (kappa.tensor (boundaryCorrection P hP S t e)) c w :=
      noether_degree_ledger lambda kappa (boundaryCorrection P hP S t e) c hc
    _ = _ := by rw [boundaryCorrection_degree P hP S t ht e]

include ht in
/-- The fixed original map's integral lattice identity removes the finite
defect, but leaves the *actual* sum of archimedean defects present. -/
theorem node_noether_degree_of_integral_comparison
    (lambda kappa : MetrizedFractionalLine K) (c : K) (hc : c ≠ 0)
    (hlattice : FractionalIdeal.spanSingleton (𝓞 K)⁰ c *
      (lambda.tensorPower 12).lattice =
        (kappa.tensor (boundaryCorrection P hP S t e)).lattice) :
    12 * lambda.degree =
      kappa.degree +
        (∑ z, (e z * Module.finrank (𝓞 K ⧸ P z) (S z ⧸ Ideal.span {t z}) : ℕ) *
          Real.log (Nat.card (𝓞 K ⧸ P z))) +
        ∑ w : InfinitePlace K, (w.mult : ℝ) *
          infiniteDefect (lambda.tensorPower 12)
            (kappa.tensor (boundaryCorrection P hP S t e)) c w := by
  calc
    12 * lambda.degree =
        kappa.degree + (boundaryCorrection P hP S t e).degree +
          ∑ w : InfinitePlace K, (w.mult : ℝ) *
            infiniteDefect (lambda.tensorPower 12)
              (kappa.tensor (boundaryCorrection P hP S t e)) c w :=
      noether_degree_of_integral_comparison lambda kappa
        (boundaryCorrection P hP S t e) c hc hlattice
    _ = _ := by rw [boundaryCorrection_degree P hP S t ht e]

include ht in
/-- Numerical node-corrected Noether, once the *same* canonical scalar
identifies the genuine integral lattices and all infinite-place norms. -/
theorem node_noether_degree_of_integral_isometry
    (lambda kappa : MetrizedFractionalLine K) (c : K) (hc : c ≠ 0)
    (hlattice : FractionalIdeal.spanSingleton (𝓞 K)⁰ c *
      (lambda.tensorPower 12).lattice =
        (kappa.tensor (boundaryCorrection P hP S t e)).lattice)
    (hmetric : ∀ w : InfinitePlace K,
      Real.log (w c) +
        (kappa.tensor (boundaryCorrection P hP S t e)).logMetric w =
        (lambda.tensorPower 12).logMetric w) :
    12 * lambda.degree =
      kappa.degree +
        ∑ z, (e z * Module.finrank (𝓞 K ⧸ P z) (S z ⧸ Ideal.span {t z}) : ℕ) *
          Real.log (Nat.card (𝓞 K ⧸ P z)) := by
  calc
    12 * lambda.degree =
        kappa.degree + (boundaryCorrection P hP S t e).degree :=
      noether_degree_of_integral_isometry lambda kappa
        (boundaryCorrection P hP S t e) c hc hlattice hmetric
    _ = _ := by rw [boundaryCorrection_degree P hP S t ht e]

end NodeFamily
end ArithCoh.DRR.Noether
