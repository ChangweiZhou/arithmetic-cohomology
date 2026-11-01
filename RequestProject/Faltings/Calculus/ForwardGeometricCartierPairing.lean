import RequestProject.Faltings.Calculus.ForwardGeometricCartierMeeting
import RequestProject.Faltings.Calculus.ForwardCartierIdealReverseGlue

/-!
# Faltings 1984 §2 — arithmetic intersection on the genuine Cartier meeting

The previous §1-to-§2 pairing construction required an arbitrary
FINITE type Z of local intersection points. This file removes that
freely chosen finiteness input for the true geometric situation:

  E, F : DRR.Divisor.RelEffCartierDivisor C.f
  W := E.D ×_C.X F.D  (an ACTUAL closed Cartier intersection scheme)
  hZero : topologicalKrullDim W <= 0.

The existing projective/Artinian construction PROVES Finite W and
therefore provides its Fintype. We evaluate the intrinsic quotient
`length(O_{X,x}/(I_p+I_q))` over precisely these genuine points,
with the already corrected weight log #kappa(x).

The finite pairing is independent of any Cartier equation even
before a local-principality proof: its symmetry comes directly
from commutativity of the sum of original ideals. At infinity
Green reciprocity gives the total kernel symmetry.

This does NOT invent `I_p` as actual height-one prime ideal sheaves.
Those genuine stalk ideals and their self-adjunction/Green metric
still must be constructed. But the arbitrary FINITE INTERSECTION INDEX
is no longer a predecessor input, and the construction REUSES the
verified DRR relative effective Cartier-divisor infrastructure
rather than building another category of divisors.

Compiles cleanly (`lake build` exit 0); kernel verification of the
claimed source correspondence is not asserted beyond the stated
theorems.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField ArithCoh.Curves ArithCoh.DRR.Divisor
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]
variable {Prime : Type*} [Fintype Prime] [DecidableEq Prime]

/-- The original relative Cartier intersection scheme provides the
finite index of all chosen intersection points; no Fintype parameter
for its points is an input. -/
noncomputable def originalCartierMeetingIntrinsicKernel
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (hZero : topologicalKrullDim
      (originalCartierIntersectionScheme C E F) ≤ 0)
    (ideals : Prime →
      (z : originalCartierIntersectionScheme C E F) →
        Ideal (C.X.presheaf.stalk
          (originalCartierIntersectionImmersion C E F z)))
    (selfFinite : Prime → ℝ)
    (green : Prime → Prime → NumberField.InfinitePlace K → ℝ) :
    Prime → Prime → ℝ := by
  letI : Finite (originalCartierIntersectionScheme C E F) :=
    originalCartierIntersection_finite C E F hZero
  letI : Fintype (originalCartierIntersectionScheme C E F) :=
    Fintype.ofFinite _
  exact schemeCartierIdealResidueTotalKernel C.X
    (originalCartierIntersectionImmersion C E F)
    ideals selfFinite green

/-- Intrinsic local Cartier intersection length is symmetric because
the original ideal sum is commutative. No local equations or
principality assumption is needed to derive THIS numerical fact. -/
theorem schemeCartierIdealIntersectionLength_symm
    {X : Scheme} {Z : Type*}
    (point : Z → X)
    (ideals : Prime → (z : Z) → Ideal (X.presheaf.stalk (point z)))
    (p q : Prime) (z : Z) :
    schemeCartierIdealIntersectionLength X point ideals p q z =
      schemeCartierIdealIntersectionLength X point ideals q p z := by
  unfold schemeCartierIdealIntersectionLength
  rw [sup_comm]

/-- Symmetry of the full intrinsic finite/archimedean Cartier kernel,
derived WITHOUT selecting a local equation or postulating an
intersection pairing. The diagonal self-number is separately supplied
by actual adjunction geometry, and Green reciprocity is the sole
analytic input. -/
theorem schemeCartierIdealResidueTotalKernel_symm
    (X : Scheme) {Z : Type*} [Fintype Z]
    (point : Z → X)
    (ideals : Prime → (z : Z) →
      Ideal (X.presheaf.stalk (point z)))
    (selfFinite : Prime → ℝ)
    (green : Prime → Prime → NumberField.InfinitePlace K → ℝ)
    (hGreen : ∀ p q w, green p q w = green q p w)
    (p q : Prime) :
    schemeCartierIdealResidueTotalKernel X point ideals
      selfFinite green p q =
    schemeCartierIdealResidueTotalKernel X point ideals
      selfFinite green q p := by
  have hFinite :
      schemeCartierIdealResidueFiniteKernel X point ideals selfFinite p q =
        schemeCartierIdealResidueFiniteKernel X point ideals selfFinite q p := by
    by_cases hpq : p = q
    · subst q
      rfl
    · unfold schemeCartierIdealResidueFiniteKernel
      rw [if_neg hpq, if_neg (Ne.symm hpq)]
      apply Finset.sum_congr rfl
      intro z _
      rw [schemeCartierIdealIntersectionLength_symm point ideals p q z]
  unfold schemeCartierIdealResidueTotalKernel
  rw [hFinite, greenArithmeticKernel_symm green hGreen p q]

/-- Genuine original Cartier-meeting finite support supplies the
Fintype for the intrinsic numerical pairing. No local multiplicities,
charts, or artificial finite points appear as hypotheses. -/
theorem originalCartierMeetingIntrinsicKernel_symm
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (hZero : topologicalKrullDim
      (originalCartierIntersectionScheme C E F) ≤ 0)
    (ideals : Prime →
      (z : originalCartierIntersectionScheme C E F) →
        Ideal (C.X.presheaf.stalk
          (originalCartierIntersectionImmersion C E F z)))
    (selfFinite : Prime → ℝ)
    (green : Prime → Prime → NumberField.InfinitePlace K → ℝ)
    (hGreen : ∀ p q w, green p q w = green q p w)
    (p q : Prime) :
    originalCartierMeetingIntrinsicKernel C E F hZero
      ideals selfFinite green p q =
    originalCartierMeetingIntrinsicKernel C E F hZero
      ideals selfFinite green q p := by
  letI : Finite (originalCartierIntersectionScheme C E F) :=
    originalCartierIntersection_finite C E F hZero
  letI : Fintype (originalCartierIntersectionScheme C E F) := Fintype.ofFinite _
  unfold originalCartierMeetingIntrinsicKernel
  exact schemeCartierIdealResidueTotalKernel_symm C.X
    (originalCartierIntersectionImmersion C E F)
    ideals selfFinite green hGreen p q


/-- The source-correct forward/reverse §2 chart equality for the ACTUAL
scheme-theoretic intersection of two original Cartier subschemes.
Unlike the earlier synthetic theorem, the finite set of intersection
points is a CONSEQUENCE of zero-dimensional closed geometry.

The only comparison inputs are equality of the original global
prime-pair kernel and generic degrees with their explicitly computed
intrinsic local values ON the finite divisor supports. The FINAL
pairing equality and symmetry are both deduced, not assumed.
This theorem does not assert the unproved geometric comparison or
arithmetic Riemann–Roch. -/
theorem originalCartierMeeting_forward_reverse_pairing
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (hZero : topologicalKrullDim
      (originalCartierIntersectionScheme C E F) ≤ 0)
    (chart : Prime ↪ section1HeightOnePoint C.X)
    (ideals : Prime →
      (z : originalCartierIntersectionScheme C E F) →
        Ideal (C.X.presheaf.stalk
          (originalCartierIntersectionImmersion C E F z)))
    (selfFinite : Prime → ℝ)
    (green : Prime → Prime → NumberField.InfinitePlace K → ℝ)
    (hGreen : ∀ p q w, green p q w = green q p w)
    (globalKernel :
      section1HeightOnePoint C.X → section1HeightOnePoint C.X → ℝ)
    (globalDegree : section1HeightOnePoint C.X → ℝ)
    (chartDegree : Prime → ℝ)
    (D T : FormalArakelovDivisor Prime (NumberField.InfinitePlace K))
    (hLocalKernel : ∀ p ∈ D.1.support, ∀ q ∈ T.1.support,
      globalKernel (chart p) (chart q) =
        originalCartierMeetingIntrinsicKernel C E F hZero
          ideals selfFinite green p q)
    (hDegreeD : ∀ p ∈ D.1.support,
      globalDegree (chart p) = chartDegree p)
    (hDegreeT : ∀ p ∈ T.1.support,
      globalDegree (chart p) = chartDegree p) :
    (arakelovPairingReverse globalKernel globalDegree
        (pushArakelovDivisor chart D) (pushArakelovDivisor chart T) =
      arakelovPairingReverse
        (originalCartierMeetingIntrinsicKernel C E F hZero
          ideals selfFinite green)
        chartDegree D T)
    ∧
    (arakelovPairingReverse
        (originalCartierMeetingIntrinsicKernel C E F hZero
          ideals selfFinite green)
        chartDegree D T =
      arakelovPairingReverse
        (originalCartierMeetingIntrinsicKernel C E F hZero
          ideals selfFinite green)
        chartDegree T D) := by
  constructor
  · exact section1_arithmeticPairing_of_geometric_chart C chart
      globalKernel globalDegree
      (originalCartierMeetingIntrinsicKernel C E F hZero
        ideals selfFinite green)
      chartDegree D T hLocalKernel hDegreeD hDegreeT
  · exact arakelovPairingReverse_symm
      (originalCartierMeetingIntrinsicKernel C E F hZero
        ideals selfFinite green)
      chartDegree
      (originalCartierMeetingIntrinsicKernel_symm C E F hZero
        ideals selfFinite green hGreen)
      D T

end ArithCoh.Faltings.Calculus
