import RequestProject.Faltings.Calculus.ForwardOriginalBaseNormalization
import RequestProject.Faltings.Calculus.Section1SupportDescentReverse

/-!
# Faltings 1984: first genuine forward/reverse meeting point (§1 -> §2)

The reverse project identified an arbitrary finite Cartier/Green kernel
with the formal Arakelov pairing, and proved invariance when a finite
prime-label chart is enlarged.

This PRELIMINARY GLUE uses the base-prime-weighted auxiliary kernel.
It is source-faithful only on charts whose closed intersection points
have residue degree ONE over their base primes. For general residue
extensions use ForwardResidueReverseGlue, whose finite kernel uses the
ACTUAL residue field of each surface point. The present theorem remains
a correct formal base-weighted identity but does not by itself establish
the original arithmetic-surface pairing.
This file connects the two tracks using only the still-open
GEOMETRIC comparison that the global codimension-one intersection
kernel agrees with these computed local values on finite support.

The equality of the full pairings, their local symmetry, and local
Cartier frame invariance are conclusions. None is assumed as a
global theorem, and nothing in this file uses Faltings's RR,
Noether, Hodge or theta-height identities.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField ArithCoh.Curves

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]
variable {Prime Z : Type*} [Fintype Prime] [DecidableEq Prime] [Fintype Z]

/-- The forward §2 arithmetic kernel, built from actual Cartier quotient
lengths and the actual finite-place prime under the arithmetic morphism,
agrees on any finite chart with the reverse §1 height-one Weil index.

The premises do NOT assert any of the three displayed conclusions:
hLocalKernel and hLocalDegree are comparisons of raw local intersection
values on finite supports, not of full arithmetic pairings or metrics. -/
theorem originalSurface_forward_reverse_chart_glue
    (C : ProjectiveFlatRelativeCurve K)
    (chart : Prime ↪ section1HeightOnePoint C.X)
    (point : Z → C.X)
    (equation : Prime → (z : Z) → C.X.presheaf.stalk (point z))
    (hClosed : ∀ z, (originalSurfaceBaseIdeal C point z).IsMaximal)
    (hFinite : ∀ p q, p ≠ q → ∀ z,
      finiteCartierIntersectionAt C.X (point z)
        (equation p z) (equation q z) ≠ ⊤)
    (selfFinite : Prime → ℝ)
    (green : Prime → Prime → NumberField.InfinitePlace K → ℝ)
    (hGreen : ∀ p q w, green p q w = green q p w)
    (globalKernel :
      section1HeightOnePoint C.X → section1HeightOnePoint C.X → ℝ)
    (globalDegree : section1HeightOnePoint C.X → ℝ)
    (chartDegree : Prime → ℝ)
    (D E : FormalArakelovDivisor Prime (NumberField.InfinitePlace K))
    (hLocalKernel : ∀ p ∈ D.1.support, ∀ q ∈ E.1.support,
      globalKernel (chart p) (chart q) =
        originalSurfacePrimePairKernel C point equation selfFinite green p q)
    (hDegreeD : ∀ p ∈ D.1.support,
      globalDegree (chart p) = chartDegree p)
    (hDegreeE : ∀ p ∈ E.1.support,
      globalDegree (chart p) = chartDegree p) :
    (arakelovPairingReverse globalKernel globalDegree
        (pushArakelovDivisor chart D) (pushArakelovDivisor chart E) =
      arakelovPairingReverse
        (originalSurfacePrimePairKernel C point equation selfFinite green)
        chartDegree D E)
    ∧
    (arakelovPairingReverse
        (originalSurfacePrimePairKernel C point equation selfFinite green)
        chartDegree D E =
      arakelovPairingReverse
        (originalSurfacePrimePairKernel C point equation selfFinite green)
        chartDegree E D)
    ∧
    (∀ (units : Prime → (z : Z) → (C.X.presheaf.stalk (point z))ˣ),
      arakelovPairingReverse
        (originalSurfacePrimePairKernel C point
          (schemeCartierUnitFrameChange C.X point equation units)
          selfFinite green)
        chartDegree D E =
      arakelovPairingReverse
        (originalSurfacePrimePairKernel C point equation selfFinite green)
        chartDegree D E) := by
  refine ⟨?_, ?_, ?_⟩
  · exact section1_arithmeticPairing_of_geometric_chart
      C chart globalKernel globalDegree
      (originalSurfacePrimePairKernel C point equation selfFinite green)
      chartDegree D E hLocalKernel hDegreeD hDegreeE
  · exact arakelovPairingReverse_symm
      (originalSurfacePrimePairKernel C point equation selfFinite green)
      chartDegree
      (originalSurfacePrimePairKernel_symm C point equation hClosed hFinite
        selfFinite green hGreen)
      D E
  · intro units
    exact originalSurfaceArakelovPairing_frame_change
      C point equation units selfFinite green chartDegree D E

end ArithCoh.Faltings.Calculus
