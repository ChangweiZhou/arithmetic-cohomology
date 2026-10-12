import RequestProject.Faltings.Calculus.ArakelovPairingReverse
import RequestProject.Faltings.Calculus.ArakelovFractionalLineDegree

/-!
# Faltings 1984 §2: conditional principal-trivialization invariance on sections

The SOURCE defines intersections with a horizontal section by pulling
back O(D) to Spec(O_K) and taking the degree of that actual metrized
rank-one lattice. The prior ArakelovFractionalLineDegree.lean ALREADY
proves invariance under rational multiplication of an ACTUAL fractional
ideal using the number-field product formula.

Here the input `pullback` denotes the (still unconstructed) geometric
line O(D)|_s with its admissible metric. The predecessor hypothesis
identifies the pullback under D -> D + div(f) with the actual number-
field fractional ideal transport, for the nonzero rational generic change-of-frame scalar x.
Whether the geometric scalar is f|_s or its inverse depends on the
chosen O(D) generator convention and remains part of hPullback. The equality of arithmetic degrees is a DERIVED consequence,
not an assumed principal-invariance field.

This covers sections over the original base, or sections after the
original paper's field-extension reduction. It does NOT construct all
horizontal irreducible Weil primes, their residue-field extensions,
or the original global pairing; those remain conditional §2 geometry.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Calculus

variable {K : Type*} [Field K] [NumberField K]
variable {Prime : Type*}

abbrev OriginalFormalDivisor (K : Type*) [Field K] [NumberField K] (Prime : Type*) :=
  FormalArakelovDivisor Prime (NumberField.InfinitePlace K)

/-- The source-defined arithmetic intersection with one horizontal
section, in terms of the actual fractional-ideal degree of the
geometric pullback of its metrized divisor line. -/
def sectionPullbackArakelovIntersection
    (pullback : OriginalFormalDivisor K Prime → MetrizedFractionalLine K)
    (D : OriginalFormalDivisor K Prime) : ℝ :=
  (pullback D).arakelovDegree

/-- Principal-divisor gauge invariance for the section intersection,
DERIVED from the original rank-one lattice's product formula.

The transport identity is purely a geometric line/pullback hypothesis,
NOT equality of arithmetic degrees. The nonzero scalar is exactly
the generic restriction/trivialization scalar in K; it is NOT
identified with f or f^-1 until the actual geometric map is proved. -/
theorem sectionPullback_principal_transport_invariant
    (pullback : OriginalFormalDivisor K Prime → MetrizedFractionalLine K)
    (D principal : OriginalFormalDivisor K Prime)
    (x : K) (hx : x ≠ 0)
    (hPullback :
      pullback (D + principal) = (pullback D).transport x hx) :
    sectionPullbackArakelovIntersection pullback (D + principal) =
      sectionPullbackArakelovIntersection pullback D := by
  unfold sectionPullbackArakelovIntersection
  rw [hPullback]
  exact MetrizedFractionalLine.transport_degree (pullback D) x hx

/-- Connect the independently constructed formal finite/infinite
Arakelov intersection pairing to the source's section-pullback
definition. Only identification of the original section restriction
with the actual degree is conditional; principal invariance follows
without a separate intersection-vanishing premise. -/
theorem arakelovPairingReverse_section_principal_invariant
    (kernel : Prime → Prime → ℝ) (degree : Prime → ℝ)
    (sectionDivisor : OriginalFormalDivisor K Prime)
    (pullback : OriginalFormalDivisor K Prime → MetrizedFractionalLine K)
    (hSection : ∀ E : OriginalFormalDivisor K Prime,
      arakelovPairingReverse kernel degree E sectionDivisor =
        sectionPullbackArakelovIntersection pullback E)
    (D principal : OriginalFormalDivisor K Prime)
    (x : K) (hx : x ≠ 0)
    (hPullback :
      pullback (D + principal) = (pullback D).transport x hx) :
    arakelovPairingReverse kernel degree (D + principal) sectionDivisor =
      arakelovPairingReverse kernel degree D sectionDivisor := by
  calc
    _ = sectionPullbackArakelovIntersection pullback (D + principal) :=
      hSection (D + principal)
    _ = sectionPullbackArakelovIntersection pullback D :=
      sectionPullback_principal_transport_invariant pullback D principal x hx hPullback
    _ = _ := (hSection D).symm

/-- By the separately derived symmetry of the full arithmetic kernel,
sectionwise principal invariance holds with the sectionDivisor in the FIRST
argument as well. -/
theorem arakelovPairingReverse_section_principal_invariant_right
    (kernel : Prime → Prime → ℝ) (degree : Prime → ℝ)
    (hKernel : ∀ p q, kernel p q = kernel q p)
    (sectionDivisor : OriginalFormalDivisor K Prime)
    (pullback : OriginalFormalDivisor K Prime → MetrizedFractionalLine K)
    (hSection : ∀ E : OriginalFormalDivisor K Prime,
      arakelovPairingReverse kernel degree E sectionDivisor =
        sectionPullbackArakelovIntersection pullback E)
    (D principal : OriginalFormalDivisor K Prime)
    (x : K) (hx : x ≠ 0)
    (hPullback :
      pullback (D + principal) = (pullback D).transport x hx) :
    arakelovPairingReverse kernel degree sectionDivisor (D + principal) =
      arakelovPairingReverse kernel degree sectionDivisor D := by
  rw [arakelovPairingReverse_symm kernel degree hKernel sectionDivisor (D + principal)]
  rw [arakelovPairingReverse_symm kernel degree hKernel sectionDivisor D]
  exact arakelovPairingReverse_section_principal_invariant
    kernel degree sectionDivisor pullback hSection D principal x hx hPullback

end ArithCoh.Faltings.Calculus
