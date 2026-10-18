import RequestProject.Faltings.Calculus.ForwardFiniteCartierBadPrimes
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.AlgebraicGeometry.Fiber

/-!
# Faltings 1984 §2: generic-disjoint Cartier divisors have finite crossings

The previous forward producer derives FINITELY MANY intersection points
from an explicit nonzero a ∈ O_K vanishing at every base prime below
the meeting W = E.D ×_X F.D.

THIS file constructs that a from the ORIGINAL geometric condition
that the meeting does NOT reach the generic point of Spec(O_K).

The actual meeting morphism g : W -> Spec(O_K) is finite and hence
closed (existing Mathlib/DRR machinery). Its image is a closed
subset of the Zariski spectrum, missing the GENERIC point. By
Mathlib's preexisting basis of principal opens, there exists
D(a) containing the generic point and disjoint from image(g).
Hence a≠0 and a belongs to every prime in image(g).

The existing Dedekind `Ideal.finite_factors` and finite-fibre
theorem then show W has FINITELY MANY SCHEME POINTS — without
postulating a finite point index, geometric zero-dimensionality,
an annihilating integer, or a local intersection length.

This is precisely the case of two horizontal finite-flat Cartier
divisors with no common generic-fibre point. If they share a
generic component, the premise fails and the argument correctly
does not claim finite intersection support.

We do NOT infer that a generic-fibre disjointness follows merely
from E≠F as labels; two distinct labels may have shared support.
The actual Weil-to-Cartier comparison, horizontal/vertical
self-adjunction, principal invariance and Green metric remain
separate, honest geometric obligations.

Pending pinned Lean typecheck/kernel audit. No new axioms or sorries.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField CategoryTheory CategoryTheory.Limits
open ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- Original geometric generic-disjointness means that the actual
intersection W has NO point lying above the generic prime (0) of
O_K. It is a property of the original scheme morphism, not an
assertion about arithmetic intersection numbers. -/
def originalCartierMeetingGenericDisjoint
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f) : Prop :=
  (⊥ : PrimeSpectrum (𝓞 K)) ∉
    Set.range (originalCartierMeetingToBase C E F)

/-- The generic-disjointness condition is EXACTLY emptiness of
the ACTUAL scheme-theoretic generic fibre of the Cartier meeting.
This uses the existing Mathlib equivalence between emptiness of
a fibre product and disjointness of the corresponding morphism
images; no abstract generic-fibre disjointness class is postulated. -/
theorem originalCartierMeetingGenericDisjoint_iff_emptyGenericFibre
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f) :
    originalCartierMeetingGenericDisjoint C E F ↔
      IsEmpty ((originalCartierMeetingToBase C E F).fiber
        ((⊥ : PrimeSpectrum (𝓞 K)) : Spec (CommRingCat.of (𝓞 K)))) := by
  change
    (⊥ : PrimeSpectrum (𝓞 K)) ∉
        Set.range (originalCartierMeetingToBase C E F) ↔
      IsEmpty (pullback (C := Scheme) (originalCartierMeetingToBase C E F)
        ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField
          ((⊥ : PrimeSpectrum (𝓞 K)) : Spec (CommRingCat.of (𝓞 K)))))
  rw [Scheme.isEmpty_pullback_iff,
    Scheme.range_fromSpecResidueField]
  exact Set.disjoint_singleton_right.symm

/-- SOURCE PRODUCER: a nonzero algebraic integer annihilating the
meeting's image is DERIVED from genuine closedness of the finite
Cartier meeting and Zariski principal opens. Not a premise. -/
theorem originalCartierMeeting_exists_badBaseScalar
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (hGeneric : originalCartierMeetingGenericDisjoint C E F) :
    ∃ a : 𝓞 K, a ≠ 0 ∧
      ∀ z : originalCartierIntersectionScheme C E F,
        a ∈ (originalCartierMeetingToBase C E F z).asIdeal := by
  let g := originalCartierMeetingToBase C E F
  letI : IsFinite g := originalCartierMeetingToBase_isFinite C E F
  letI : UniversallyClosed g := inferInstance
  have hClosed : IsClosed (Set.range g) :=
    g.isClosedMap.isClosed_range
  have hGenericOpen : (⊥ : PrimeSpectrum (𝓞 K)) ∈
      (Set.range g)ᶜ := hGeneric
  obtain ⟨_, ⟨a, rfl⟩, haOpen, hOpenSub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      hGenericOpen hClosed.isOpen_compl
  have haNotBot : a ∉ (⊥ : Ideal (𝓞 K)) := by
    simpa only [PrimeSpectrum.asIdeal_bot] using
      (PrimeSpectrum.mem_basicOpen a (⊥ : PrimeSpectrum (𝓞 K))).mp haOpen
  have ha : a ≠ 0 := by
    intro e
    exact haNotBot (by simp [e])
  refine ⟨a, ha, ?_⟩
  intro z
  by_contra hz
  have hzOpen : g z ∈ PrimeSpectrum.basicOpen a :=
    (PrimeSpectrum.mem_basicOpen a (g z)).mpr hz
  have hzOutside : g z ∈ (Set.range g)ᶜ :=
    hOpenSub hzOpen
  exact hzOutside (Set.mem_range_self z)

/-- Forward §2 finite actual meeting, CONDITIONAL ONLY on geometric
generic disjointness of the two relative Cartier divisors.
No topological-dimension bound and no artificial bad scalar survive. -/
theorem originalCartierMeeting_finite_of_genericDisjoint
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (hGeneric : originalCartierMeetingGenericDisjoint C E F) :
    Finite (originalCartierIntersectionScheme C E F) := by
  obtain ⟨a, ha, hBad⟩ :=
    originalCartierMeeting_exists_badBaseScalar C E F hGeneric
  exact originalCartierMeeting_finite_of_badBaseScalar C E F a ha hBad

/-- The corresponding set of original SURFACE points is finite as
well, since it is the image of the genuinely finite Cartier
intersection scheme. -/
theorem originalCartierMeeting_image_finite_of_genericDisjoint
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (hGeneric : originalCartierMeetingGenericDisjoint C E F) :
    (Set.range (originalCartierIntersectionImmersion C E F)).Finite := by
  letI : Finite (originalCartierIntersectionScheme C E F) :=
    originalCartierMeeting_finite_of_genericDisjoint C E F hGeneric
  exact Set.finite_range _

/-- Exact finite point-support of two genuinely generic-disjoint
relative Cartier divisors on the original arithmetic surface. -/
noncomputable def originalCartierMeeting_support_of_genericDisjoint
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (hGeneric : originalCartierMeetingGenericDisjoint C E F) :
    Finset C.X :=
  (originalCartierMeeting_image_finite_of_genericDisjoint C E F hGeneric).toFinset

theorem originalCartierMeeting_support_of_genericDisjoint_coe
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (hGeneric : originalCartierMeetingGenericDisjoint C E F) :
    (originalCartierMeeting_support_of_genericDisjoint C E F hGeneric : Set C.X) =
      Set.range (originalCartierIntersectionImmersion C E F) := by
  exact Set.Finite.coe_toFinset
    (originalCartierMeeting_image_finite_of_genericDisjoint C E F hGeneric)

end ArithCoh.Faltings.Calculus
