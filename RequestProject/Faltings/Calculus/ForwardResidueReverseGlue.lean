import RequestProject.Faltings.Calculus.ForwardResidueCorrectedCartier
import RequestProject.Faltings.Calculus.Section1SupportDescentReverse

/-!
# Faltings 1984: source-correct forward/reverse meeting at §§1–2

Corrected from the preliminary base-prime kernel: for a genuine closed
intersection point x the coefficient is
  length_{O_{X,x}} O_{X,x}/(f,g) * log #κ(x),
not the same length times log #κ(v) unless [κ(x):κ(v)] = 1.

This is the forward theorem used for the GENERAL arithmetic surface.
It joins the ACTUAL quotient-length/residue-field producer to the
reverse height-one Weil-divisor chart using a support-local comparison.

The theorem derives the pairing equality, local symmetry and
unit-frame invariance. The only remaining comparison assumptions
are equality of the individually computed geometric kernel values
and the generic degrees ON the finite supports, not a hypothesis
asserting the final global intersection identity.

The finite-residue, proper-intersection, diagonal self-adjunction and
Green reciprocity hypotheses remain visible predecessors.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField ArithCoh.Curves

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]
variable {Prime Z : Type*} [Fintype Prime] [DecidableEq Prime] [Fintype Z]

/-- First source-correct forward/backward meeting theorem.

The finite kernel is built from genuine scheme-stalk Cartier quotients
and the ACTUAL residue field of each intersection point; `chart`
injects the finite set of labelled Weil primes into the original
arithmetic surface's height-one scheme points.

None of the three conclusions is an assumption. -/
theorem originalSurface_residue_forward_reverse_glue
    (C : ProjectiveFlatRelativeCurve K)
    (chart : Prime ↪ section1HeightOnePoint C.X)
    (point : Z → C.X)
    (equation : Prime → (z : Z) → C.X.presheaf.stalk (point z))
    (hFinite : ∀ p q, p ≠ q → ∀ z,
      finiteCartierIntersectionAt C.X (point z)
        (equation p z) (equation q z) ≠ ⊤)
    (hResidueFinite : ∀ z,
      Finite (C.X.presheaf.stalk (point z) ⧸
        IsLocalRing.maximalIdeal (C.X.presheaf.stalk (point z))))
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
        schemeResidueTotalKernel C.X point equation selfFinite green p q)
    (hDegreeD : ∀ p ∈ D.1.support,
      globalDegree (chart p) = chartDegree p)
    (hDegreeE : ∀ p ∈ E.1.support,
      globalDegree (chart p) = chartDegree p) :
    (arakelovPairingReverse globalKernel globalDegree
        (pushArakelovDivisor chart D) (pushArakelovDivisor chart E) =
      arakelovPairingReverse
        (schemeResidueTotalKernel C.X point equation selfFinite green)
        chartDegree D E)
    ∧
    (arakelovPairingReverse
        (schemeResidueTotalKernel C.X point equation selfFinite green)
        chartDegree D E =
      arakelovPairingReverse
        (schemeResidueTotalKernel C.X point equation selfFinite green)
        chartDegree E D)
    ∧
    (∀ (units : Prime → (z : Z) → (C.X.presheaf.stalk (point z))ˣ),
      arakelovPairingReverse
        (schemeResidueTotalKernel C.X point
          (schemeCartierUnitFrameChange C.X point equation units)
          selfFinite green)
        chartDegree D E =
      arakelovPairingReverse
        (schemeResidueTotalKernel C.X point equation selfFinite green)
        chartDegree D E) := by
  refine ⟨?_, ?_, ?_⟩
  · exact section1_arithmeticPairing_of_geometric_chart
      C chart globalKernel globalDegree
      (schemeResidueTotalKernel C.X point equation selfFinite green)
      chartDegree D E hLocalKernel hDegreeD hDegreeE
  · exact arakelovPairingReverse_symm
      (schemeResidueTotalKernel C.X point equation selfFinite green)
      chartDegree
      (schemeResidueTotalKernel_symm C.X point equation selfFinite green hGreen)
      D E
  · intro units
    exact schemeResidueArakelovPairing_frame_change
      C.X point equation units selfFinite green chartDegree D E

end ArithCoh.Faltings.Calculus
