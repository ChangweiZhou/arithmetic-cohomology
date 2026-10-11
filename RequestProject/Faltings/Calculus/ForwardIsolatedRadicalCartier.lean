import RequestProject.Faltings.Calculus.ForwardProjectiveNoetherianStalk
import RequestProject.Faltings.Calculus.ForwardResidueIsolatedIntersection
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic

/-!
# Faltings 1984 forward §2: isolated Cartier intersections beyond transversality

The previous forward iteration handles a local ideal (f,g) equal to the
maximal ideal, giving length one. For tangential and nonreduced but ISOLATED
intersections, the natural geometric condition is instead

    radical((f,g)) = maximalIdeal(A).

Here A is the ACTUAL local ring of the projective arithmetic surface.
This condition permits length > 1 and does not assume the desired
intersection number or local finite length.

The proof invokes pinned commutative algebra on the original quotient:
  radical((f,g)) = m
   => m is a minimal prime over (f,g)
   => A/(f,g) is Artinian (for Noetherian local A)
   => its A-module length is finite.

Projectivity over O_K ALREADY supplies the Noetherian stalk via
ForwardProjectiveNoetherianStalk. We then connect this producer to the
ACTUAL residue-field-weighted arithmetic intersection and the existing
forward/reverse §1-to-§2 chart theorem.

The local equations, their radical condition, geometric finite support
of the chosen closed intersection points, diagonal adjunction and the
normalized Green kernel remain genuine predecessor conditions.
No proof assumes RR, Noether, Hodge, or a numeric local multiplicity.

Isolated source draft: must typecheck and receive a kernel axiom audit
before being treated as a verified Lean theorem.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField ArithCoh.Curves
open ArithCoh.Mumford.SurfaceCartierIntersection

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]
variable {Prime Z : Type*} [Fintype Prime] [DecidableEq Prime] [Fintype Z]

/-- An ideal primary to the maximal ideal defines an isolated local
intersection of finite length. The proof establishes Artinianity of
the ACTUAL quotient; neither the dimension-zero premise nor the
length-finiteness conclusion is assumed. -/
theorem finiteCartierIntersectionLength_ne_top_of_radical
    (A : Type*) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (f g : A)
    (hRadical :
      (intersectionIdeal A f g).radical = IsLocalRing.maximalIdeal A) :
    finiteCartierIntersectionLength A f g ≠ ⊤ := by
  let I : Ideal A := intersectionIdeal A f g
  change I.radical = IsLocalRing.maximalIdeal A at hRadical
  letI : (IsLocalRing.maximalIdeal A).IsPrime :=
    (IsLocalRing.maximalIdeal.isMaximal A).isPrime
  have hMin :
      IsLocalRing.maximalIdeal A ∈ I.minimalPrimes := by
    rw [← Ideal.radical_minimalPrimes, hRadical,
      Ideal.minimalPrimes_eq_subsingleton_self]
    simp
  haveI : IsArtinianRing (A ⧸ I) :=
    IsLocalRing.quotient_artinian_of_mem_minimalPrimes_of_isLocalRing I hMin
  have hSurjective : Function.Surjective (algebraMap A (A ⧸ I)) := by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨a, rfl⟩
  haveI : IsArtinian A (A ⧸ I) :=
    isArtinian_of_surjective_algebraMap hSurjective
  haveI : IsNoetherian A (A ⧸ I) := inferInstance
  change Module.length A (A ⧸ I) ≠ ⊤
  exact Module.length_ne_top

/-- On the ORIGINAL projective-flat arithmetic curve no extra
Noetherian-ring hypothesis is required: the existing projectivity
producer proves it for every actual scheme stalk. -/
theorem projectiveCurve_cartier_length_ne_top_of_radical
    (C : ProjectiveFlatRelativeCurve K) (x : C.X)
    (f g : C.X.presheaf.stalk x)
    (hRadical :
      (intersectionIdeal (C.X.presheaf.stalk x) f g).radical =
        IsLocalRing.maximalIdeal (C.X.presheaf.stalk x)) :
    finiteCartierIntersectionAt C.X x f g ≠ ⊤ := by
  letI : IsNoetherianRing (C.X.presheaf.stalk x) :=
    projectiveCurve_stalk_noetherian C x
  exact finiteCartierIntersectionLength_ne_top_of_radical
    (C.X.presheaf.stalk x) f g hRadical

/-- The source-correct arithmetic finite intersection additivity
holds even with nonreduced / higher-multiplicity isolated crossings:
the former length-finiteness hypotheses follow from radical
conditions on the two original Cartier quotient ideals. -/
theorem projectiveCurve_finiteResidueIntersection_mul_left_of_radical
    (C : ProjectiveFlatRelativeCurve K)
    (point : Z → C.X)
    (f g d : (z : Z) → C.X.presheaf.stalk (point z))
    (hResidueFinite : ∀ z,
      Finite (C.X.presheaf.stalk (point z) ⧸
        IsLocalRing.maximalIdeal (C.X.presheaf.stalk (point z))))
    (hRegular : ∀ z,
      IsRegular
        (Ideal.Quotient.mk
          (firstIdeal (C.X.presheaf.stalk (point z)) (d z)) (g z)))
    (hRadF : ∀ z,
      intersectionIdeal (C.X.presheaf.stalk (point z)) (f z) (d z) = ⊤ ∨
      (intersectionIdeal (C.X.presheaf.stalk (point z)) (f z) (d z)).radical =
        IsLocalRing.maximalIdeal (C.X.presheaf.stalk (point z)))
    (hRadG : ∀ z,
      intersectionIdeal (C.X.presheaf.stalk (point z)) (g z) (d z) = ⊤ ∨
      (intersectionIdeal (C.X.presheaf.stalk (point z)) (g z) (d z)).radical =
        IsLocalRing.maximalIdeal (C.X.presheaf.stalk (point z))) :
    schemeFiniteResidueIntersection C.X point
        (schemeCartierEquationProduct C.X point f g) d =
      schemeFiniteResidueIntersection C.X point f d +
        schemeFiniteResidueIntersection C.X point g d := by
  apply schemeFiniteResidueIntersection_mul_left
    C.X point f g d hResidueFinite hRegular
  · intro z
    rcases hRadF z with hDisjoint | hIsolated
    · change finiteCartierIntersectionLength (C.X.presheaf.stalk (point z))
        (f z) (d z) ≠ ⊤
      rw [(finiteCartierIntersectionLength_eq_zero_iff
        (C.X.presheaf.stalk (point z)) (f z) (d z)).mpr hDisjoint]
      simp
    · exact projectiveCurve_cartier_length_ne_top_of_radical
        C (point z) (f z) (d z) hIsolated
  · intro z
    rcases hRadG z with hDisjoint | hIsolated
    · change finiteCartierIntersectionLength (C.X.presheaf.stalk (point z))
        (g z) (d z) ≠ ⊤
      rw [(finiteCartierIntersectionLength_eq_zero_iff
        (C.X.presheaf.stalk (point z)) (g z) (d z)).mpr hDisjoint]
      simp
    · exact projectiveCurve_cartier_length_ne_top_of_radical
        C (point z) (g z) (d z) hIsolated

/-- Full corrected Weil-Cartier/Green §2 forward/reverse join on actual
height-one scheme points, now without a separate finite-length or
zero-dimensionality premise. Unlike the transverse case, arbitrary
positive local intersection multiplicities are retained as actual
quotient lengths. -/
theorem originalSurface_residue_forward_reverse_glue_of_radical
    (C : ProjectiveFlatRelativeCurve K)
    (chart : Prime ↪ section1HeightOnePoint C.X)
    (point : Z → C.X)
    (equation : Prime → (z : Z) → C.X.presheaf.stalk (point z))
    (hRadical : ∀ p q, p ≠ q → ∀ z,
      intersectionIdeal (C.X.presheaf.stalk (point z))
        (equation p z) (equation q z) = ⊤ ∨
      (intersectionIdeal (C.X.presheaf.stalk (point z))
        (equation p z) (equation q z)).radical =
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
  apply originalSurface_residue_forward_reverse_glue
    C chart point equation ?_ hResidueFinite
    selfFinite green hGreen globalKernel globalDegree
    chartDegree D E hLocalKernel hDegreeD hDegreeE
  intro p q hpq z
  rcases hRadical p q hpq z with hDisjoint | hIsolated
  · change finiteCartierIntersectionLength (C.X.presheaf.stalk (point z))
      (equation p z) (equation q z) ≠ ⊤
    rw [(finiteCartierIntersectionLength_eq_zero_iff
      (C.X.presheaf.stalk (point z))
      (equation p z) (equation q z)).mpr hDisjoint]
    simp
  · exact projectiveCurve_cartier_length_ne_top_of_radical
      C (point z) (equation p z) (equation q z) hIsolated

end ArithCoh.Faltings.Calculus
