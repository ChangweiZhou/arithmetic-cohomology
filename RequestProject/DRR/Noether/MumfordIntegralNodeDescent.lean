module

public import RequestProject.Mumford.CriticalPathScalarRigidity
public import RequestProject.DRR.Noether.CotangentBoundaryDiscriminant

/-!
# One original Mumford section: nodal orders -> genuine integral map

This connects two previously separate parts of the DRR critical path:
  * the original Noether comparison tests the SAME nonzero rational
    scalar `c` in the fixed uncorrected lattice `J . 1`, where
    `J = lambda(O)^12 * <omega,omega>^(-1)`;
  * Mumford.CriticalPath converts the local orders of a rational section
    in the CORRECT frame to a genuine O_K-linear equivalence.

The critical frame is `Jc = J * (c^(-1))`: `J . 1 = Jc . c`.
Failing to change the fractional ideal before invoking the integral
Mumford descent would replace the actual geometric line by another one.
The theorem below proves this frame identity from GenericLine's
multiplication, uses exactly the original local-order hypothesis, and
returns a linear equivalence of the corrected ORIGINAL lattice.

We then specialize the finite divisor to actual quotients of the nodal
cotangent-to-dualizing map. Thickness, residue degrees and collisions of
nodes over the same prime come from the existing NodeDiscriminantLine and
CotangentBoundaryDiscriminant theorems; no fictitious discriminant input
is inserted. An arithmetic degree formula retains the infinite defect.

IMPORTANT: `lambda` and `kappa` here are the existing
`MetrizedFractionalLine` inputs of the Noether ledger. These inputs are
NOT yet proved to be the original geometric `arithmeticLambdaLine C O`
and the norm-defined `DelignePairing(omega,omega)` of a fixed curve.
The result concerns their *fixed-section lattice realization* only.
Constructing and checking the comparison to those geometric objects
is a separate essential arrow of the global Mumford critical path.

OPEN geometry, deliberately NOT asserted here:
1. construct the canonical `c` on the original generic fibre;
2. derive the *same* `c`'s local orders from the original global surface;
3. compare the corrected lattice with the original determinant/Deligne
   line functorially, and determine its Quillen/Deligne metric.
The `hTensor` argument is only the rank-one tensor dimension statement.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open NumberField IsDedekindDomain FractionalIdeal nonZeroDivisors
open ArithCoh.Mumford ArithCoh.Mumford.CriticalPath ArithCoh.Parshin
open scoped TensorProduct BigOperators

namespace ArithCoh.DRR.Noether

variable {K : Type} [Field K] [NumberField K]

/-- The actual uncorrected determinant ratio is a nonzero fractional
ideal, without invoking Mumford. -/
private theorem original_uncorrected_ideal_ne_zero
    (lambda kappa : MetrizedFractionalLine K) :
    uncorrectedMumfordIdeal lambda kappa ≠ 0 := by
  unfold uncorrectedMumfordIdeal
  exact mul_ne_zero (pow_ne_zero 12 lambda.lattice_ne_zero)
    (inv_ne_zero kappa.lattice_ne_zero)

/-- Change the frame of the *same* original Mumford-difference lattice
from `1` to the specified nonzero generic Mumford scalar `c`. In
particular, the factor is `(c⁻¹)` and cannot be silently discarded. -/
theorem original_mumford_frame_change
    (lambda kappa : MetrizedFractionalLine K)
    (c : K) (hc : c ≠ 0) :
    lineSpan
        ((uncorrectedMumfordIdeal lambda kappa *
          spanSingleton (𝓞 K)⁰ (c⁻¹) : FractionalIdeal (𝓞 K)⁰ K) :
          Submodule (𝓞 K) K) c =
      lineSpan ((uncorrectedMumfordIdeal lambda kappa :
        FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) (1 : K) := by
  have h := lineSpan_rescale (uncorrectedMumfordIdeal lambda kappa)
    (1 : K) c hc
  simpa only [smul_eq_mul, mul_one] using h.symm

/-- The original section frame still has a genuine nonzero lattice.
No Picard-class equality or Mumford input is used. -/
theorem original_section_ideal_ne_zero
    (lambda kappa : MetrizedFractionalLine K)
    (c : K) (hc : c ≠ 0) :
    uncorrectedMumfordIdeal lambda kappa *
      spanSingleton (𝓞 K)⁰ (c⁻¹) ≠ 0 :=
  mul_ne_zero (original_uncorrected_ideal_ne_zero lambda kappa)
    (spanSingleton_ne_zero_iff.mpr (inv_ne_zero hc))

/-- CP2 -> CP3 for the ORIGINAL nonzero rational Mumford scalar.
This returns a real O_K-linear equivalence of the corrected integral
lattice, not a Picard-class equation or an unrelated chosen `J . c`.

The genuine remaining CP2 hypothesis concerns the finite orders of
this one original section `c` in the ORIGINAL `J . 1` lattice. -/
noncomputable def original_mumford_integral_trivialization_of_node_orders
    {Z : Type*} [Fintype Z]
    (lambda kappa : MetrizedFractionalLine K)
    (v : Z → HeightOneSpectrum (𝓞 K)) (n : Z → ℕ)
    (c : K) (hc : c ≠ 0)
    (hTensor : Module.finrank K (K ⊗[K] Module.Dual K K) = 1)
    (hOrders : ∀ p : HeightOneSpectrum (𝓞 K),
      sectionOrd K p
        (lineSpan ((uncorrectedMumfordIdeal lambda kappa :
          FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) (1 : K)) c =
        nodeDiscriminantDivisor v n p) :
    correctedMumfordLine
        (uncorrectedMumfordIdeal lambda kappa *
          spanSingleton (𝓞 K)⁰ (c⁻¹)) c
        (nodeDiscriminantDivisor v n) ≃ₗ[𝓞 K] (𝓞 K) := by
  have hOrders' : ∀ p : HeightOneSpectrum (𝓞 K),
      sectionOrd K p
        (lineSpan
          ((uncorrectedMumfordIdeal lambda kappa *
            spanSingleton (𝓞 K)⁰ (c⁻¹) :
            FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) c) c =
        nodeDiscriminantDivisor v n p := by
    intro p
    rw [original_mumford_frame_change lambda kappa c hc]
    exact hOrders p
  exact correctedMumfordTrivialization
    (original_section_ideal_ne_zero lambda kappa c hc) hc
      (nodeDiscriminantDivisor v n) hTensor hOrders'

section CotangentNodes

variable {Z : Type*} [Fintype Z]
  (v : Z → HeightOneSpectrum (𝓞 K))
  [∀ z, ((v z).asIdeal).IsMaximal]
  (S : Z → Type) [∀ z, CommRing (S z)] [∀ z, Algebra (𝓞 K) (S z)]
  (t : ∀ z, S z)
  (ht : ∀ z, ∀ s : S z, t z * s = 0 → s = 0)
  (e : Z → ℕ)
  [∀ z, Module (𝓞 K ⧸ (v z).asIdeal) (S z ⧸ Ideal.span {t z})]
  [∀ z, IsScalarTower (𝓞 K) (𝓞 K ⧸ (v z).asIdeal)
    (S z ⧸ Ideal.span {t z})]
  [∀ z, Module.Finite (𝓞 K ⧸ (v z).asIdeal)
    (S z ⧸ Ideal.span {t z})]

/-- A genuine integral Mumford normalization for the SPECIFIED local
cotangent models, conditional only on the actual original generic
comparison's local geometric order computation. The boundary divisor
is derived from the existing node cokernel lengths, not a new `delta`.
Global identification of these charts with a given arithmetic surface
is still a geometric obligation. -/
noncomputable def original_mumford_of_cotangent_node_orders
    (lambda kappa : MetrizedFractionalLine K)
    (c : K) (hc : c ≠ 0)
    (hTensor : Module.finrank K (K ⊗[K] Module.Dual K K) = 1)
    (hOrders : ∀ p : HeightOneSpectrum (𝓞 K),
      sectionOrd K p
        (lineSpan ((uncorrectedMumfordIdeal lambda kappa :
          FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) (1 : K)) c =
        nodeDiscriminantDivisor v (cotangentNodeMultiplicity v S t e) p) :
    correctedMumfordLine
        (uncorrectedMumfordIdeal lambda kappa *
          spanSingleton (𝓞 K)⁰ (c⁻¹)) c
        (nodeDiscriminantDivisor v (cotangentNodeMultiplicity v S t e))
      ≃ₗ[𝓞 K] (𝓞 K) :=
  original_mumford_integral_trivialization_of_node_orders
    lambda kappa v (cotangentNodeMultiplicity v S t e) c hc hTensor hOrders

/-- The SAME `c` also yields the genuine arithmetic-degree comparison.
The nodal term is the sum of actual cotangent cokernel lengths, and the
analytic metric defect is *retained*, not assumed to vanish. -/
theorem noether_degree_of_original_cotangent_mumford_orders
    (lambda kappa : MetrizedFractionalLine K)
    (c : K) (hc : c ≠ 0)
    (hOrders : ∀ p : HeightOneSpectrum (𝓞 K),
      sectionOrd K p
        (lineSpan ((uncorrectedMumfordIdeal lambda kappa :
          FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) (1 : K)) c =
        nodeDiscriminantDivisor v (cotangentNodeMultiplicity v S t e) p) :
    12 * lambda.degree = kappa.degree +
      (∑ z : Z, (cotangentNodeMultiplicity v S t e z : ℝ) *
        Real.log (Nat.card (𝓞 K ⧸ (v z).asIdeal))) +
      ∑ w : InfinitePlace K, (w.mult : ℝ) *
        infiniteDefect (lambda.tensorPower 12)
          (kappa.tensor (boundaryCorrection
            (fun z => (v z).asIdeal) (fun z => (v z).ne_bot) S t e))
          c⁻¹ w := by
  have h := noether_degree_of_node_section_orders lambda kappa v
    (cotangentNodeMultiplicity v S t e) c hc hOrders
  rw [← cotangentBoundary_eq_nodeBoundary v S t ht e] at h
  exact h

end CotangentNodes
end ArithCoh.DRR.Noether
