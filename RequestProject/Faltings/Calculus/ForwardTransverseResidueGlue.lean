import RequestProject.Faltings.Calculus.ForwardTransverseCartierIntersection
import RequestProject.Faltings.Calculus.ForwardResidueReverseGlue

/-!
# Faltings 1984 §1 -> §2: a fully computed transverse Cartier/Green chart

This is a genuine forward-to-reverse specialization at a reduced transverse
intersection, not a repetition of the conditional numeric §2 pairing.

On a chosen finite chart of the ORIGINAL arithmetic scheme, for every pair
of DISTINCT Cartier primes and every chosen closed intersection stalk,
assume the local equations either generate the unit ideal (disjoint) or
the maximal ideal (transverse). The *numerical* multiplicity is NOT an
input: it is proved to be exactly zero or one from the quotient.

Consequently the earlier forward/reverse §2 theorem can be instantiated
WITHOUT a separate local-length-finiteness premise, Noetherianity
premise, Artinianity premise, or abstract intersection multiplicities.
The archimedean Green/repeated-diagonal correction and geometric
comparison of local kernels on the finite chart remain visible inputs.

This addresses reduced transverse crossings, not general tangencies,
self-intersections, or the original global principal-divisor theorem.
-/

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry NumberField ArithCoh.Curves
open ArithCoh.Mumford.SurfaceCartierIntersection

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]
variable {Prime Z : Type*} [Fintype Prime] [DecidableEq Prime] [Fintype Z]

/-- A genuine local intersection which is disjoint or reduced transverse
has finite Cartier length. There is NO independent assumption of
finite length or of Krull dimension zero. -/
theorem schemeCartier_length_finite_of_disjoint_or_transverse
    (X : Scheme) (point : Z → X)
    (equation : Prime → (z : Z) → X.presheaf.stalk (point z))
    (p q : Prime) (z : Z)
    (hLocal :
      intersectionIdeal (X.presheaf.stalk (point z))
        (equation p z) (equation q z) = ⊤ ∨
      intersectionIdeal (X.presheaf.stalk (point z))
        (equation p z) (equation q z) =
          IsLocalRing.maximalIdeal (X.presheaf.stalk (point z))) :
    finiteCartierIntersectionAt X (point z)
        (equation p z) (equation q z) ≠ ⊤ := by
  change finiteCartierIntersectionLength (X.presheaf.stalk (point z))
    (equation p z) (equation q z) ≠ ⊤
  rcases hLocal with hd | ht
  · rw [(finiteCartierIntersectionLength_eq_zero_iff
      (X.presheaf.stalk (point z))
      (equation p z) (equation q z)).mpr hd]
    simp
  · rw [finiteCartierIntersectionLength_eq_one_of_transverse
      (X.presheaf.stalk (point z))
      (equation p z) (equation q z) ht]
    simp

/-- Source-correct full Cartier/Green/Weil chart identity in the
transverse/disjoint case, with no unproved length or symmetry premise.

The actual arithmetic finite weights come from the residue fields
of the selected original surface points. The three conclusions are:
(1) forward/reverse full-pairing agreement, (2) symmetry,
(3) unit-frame independence.
-/
theorem originalSurface_residue_forward_reverse_glue_of_transverse
    (C : ProjectiveFlatRelativeCurve K)
    (chart : Prime ↪ section1HeightOnePoint C.X)
    (point : Z → C.X)
    (equation : Prime → (z : Z) → C.X.presheaf.stalk (point z))
    (hLocal : ∀ (p q : Prime), p ≠ q → ∀ z : Z,
      intersectionIdeal (C.X.presheaf.stalk (point z))
        (equation p z) (equation q z) = ⊤ ∨
      intersectionIdeal (C.X.presheaf.stalk (point z))
        (equation p z) (equation q z) =
          IsLocalRing.maximalIdeal (C.X.presheaf.stalk (point z)))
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
    (∀ units : Prime → (z : Z) → (C.X.presheaf.stalk (point z))ˣ,
      arakelovPairingReverse
        (schemeResidueTotalKernel C.X point
          (schemeCartierUnitFrameChange C.X point equation units)
          selfFinite green)
        chartDegree D E =
      arakelovPairingReverse
        (schemeResidueTotalKernel C.X point equation selfFinite green)
        chartDegree D E) := by
  apply originalSurface_residue_forward_reverse_glue C chart point equation
    ?_ hResidueFinite selfFinite green hGreen
    globalKernel globalDegree chartDegree D E
    hLocalKernel hDegreeD hDegreeE
  intro p q hpq z
  exact schemeCartier_length_finite_of_disjoint_or_transverse
    C.X point equation p q z (hLocal p q hpq z)

end ArithCoh.Faltings.Calculus
