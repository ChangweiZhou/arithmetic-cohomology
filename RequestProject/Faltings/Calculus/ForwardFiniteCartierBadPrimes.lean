import RequestProject.Faltings.Calculus.ForwardGeometricCartierMeeting
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# Faltings 1984 §2: finite original Cartier crossings from finite bad primes

The previous geometric intersection producer assumed
`topologicalKrullDim (E.D ×_X F.D) ≤ 0` to obtain a finite point
type. This forward step replaces that global dimension hypothesis
with a much more geometric number-field support condition:

  there exists a NONZERO a ∈ O_K such that every point in the
  actual scheme-theoretic intersection lies over a base prime
  containing a.

For nonzero a, only FINITELY MANY primes in Spec(O_K) contain a,
using Mathlib's existing Dedekind `Ideal.finite_factors`.
The ACTUAL meeting morphism from W = E.D ×_X F.D to Spec(O_K) is
FINITE, since E and F are the original DRR finite-flat Cartier
divisors and closed immersions are finite. Hence every fibre is
finite, and the preimage of the finite set of bad base primes is
finite. This proves `Finite W`, independently of a
zero-dimensionality or artificially chosen finite-point assumption.

The nonzero common scalar is not a numeric Arakelov pairing or
an assumption of the resulting finite set. It is the precise
generic-disjointness certificate to construct from the original
surface geometry. When E and F share a horizontal component,
such a scalar generally does not exist.

No Green, self-intersection, theta, RR, or Noether identity is used.
The arithmetic pairing with this finite index is treated separately.

NARROW SOURCE DRAFT: `lake env lean` and kernel checks remain pending.
-/

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry NumberField CategoryTheory CategoryTheory.Limits
open ArithCoh.Curves ArithCoh.DRR.Divisor
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- The genuine *base* prime ideals of O_K containing a nonzero
algebraic integer form a finite set. This derives from the existing
number-field/Dedekind factorization theorem, not a new finiteness
axiom or synthetic divisor support. -/
theorem numberField_badBasePrimes_finite
    (a : 𝓞 K) (ha : a ≠ 0) :
    {y : Spec (CommRingCat.of (𝓞 K)) | a ∈ y.asIdeal}.Finite := by
  have hI : (Ideal.span {a} : Ideal (𝓞 K)) ≠ 0 := by
    change (Ideal.span {a} : Ideal (𝓞 K)) ≠ ⊥
    intro hbot
    exact ha (Ideal.span_singleton_eq_bot.mp hbot)
  have hFactor :
      {v : HeightOneSpectrum (𝓞 K) | a ∈ v.asIdeal}.Finite := by
    simpa only [← Ideal.dvd_span_singleton] using
      (Ideal.finite_factors hI)
  letI : Finite {v : HeightOneSpectrum (𝓞 K) // a ∈ v.asIdeal} :=
    Set.finite_coe_iff.mpr hFactor
  let embed :
      {y : Spec (CommRingCat.of (𝓞 K)) // a ∈ y.asIdeal} →
        {v : HeightOneSpectrum (𝓞 K) // a ∈ v.asIdeal} := by
    intro y
    have hy : y.1.asIdeal ≠ ⊥ := by
      intro hbot
      have hz : a ∈ (⊥ : Ideal (𝓞 K)) := by
        simpa only [hbot] using y.2
      exact ha (by simpa using hz)
    exact ⟨⟨y.1.asIdeal, y.1.2, hy⟩, y.2⟩
  have hinj : Function.Injective embed := by
    intro x y h
    apply Subtype.ext
    apply PrimeSpectrum.ext
    exact congrArg (fun v : {v : HeightOneSpectrum (𝓞 K) // a ∈ v.asIdeal} =>
      v.1.asIdeal) h
  haveI : Finite {y : Spec (CommRingCat.of (𝓞 K)) // a ∈ y.asIdeal} :=
    Finite.of_injective embed hinj
  exact Set.finite_coe_iff.mp
    (inferInstance : Finite {y : Spec (CommRingCat.of (𝓞 K)) // a ∈ y.asIdeal})

/-- The ACTUAL morphism from the fibre-product intersection of two
DRR relative effective Cartier divisors to Spec(O_K). -/
noncomputable def originalCartierMeetingToBase
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f) :
    originalCartierIntersectionScheme C E F ⟶
      Spec (CommRingCat.of (𝓞 K)) :=
  originalCartierIntersectionImmersion C E F ≫ C.f

/-- The genuine Cartier meeting is FINITE over the original
arithmetic base. This is derived by composing the base-change of
a closed immersion with the ALREADY-EXISTING DRR finite divisor;
we do not supply a new `IsFinite` proof field. -/
theorem originalCartierMeetingToBase_isFinite
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f) :
    IsFinite (originalCartierMeetingToBase C E F) := by
  letI : IsFinite (pullback.fst E.ι F.ι) := inferInstance
  letI : IsFinite (E.ι ≫ C.f) := inferInstance
  haveI : IsFinite (pullback.fst E.ι F.ι ≫ (E.ι ≫ C.f)) :=
    inferInstance
  simpa only [originalCartierMeetingToBase,
    originalCartierIntersectionImmersion, Category.assoc] using
    (inferInstance :
      IsFinite (pullback.fst E.ι F.ι ≫ (E.ι ≫ C.f)))

/-- A nonzero scalar a which vanishes in every base residue field
lying under the ACTUAL Cartier intersection forces that intersection
to have FINITELY MANY geometric points.

Importantly, this theorem does NOT assume `Finite W`, an abstract
finite index Z, `topologicalKrullDim W ≤ 0`, or local intersection
lengths. It uses a concrete generic-disjointness certificate,
Dedekind prime factorization and genuine finite fibres. -/
theorem originalCartierMeeting_finite_of_badBaseScalar
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (a : 𝓞 K) (ha : a ≠ 0)
    (hBad : ∀ z : originalCartierIntersectionScheme C E F,
      a ∈ (originalCartierMeetingToBase C E F z).asIdeal) :
    Finite (originalCartierIntersectionScheme C E F) := by
  let g := originalCartierMeetingToBase C E F
  letI : IsFinite g := originalCartierMeetingToBase_isFinite C E F
  let bad : Set (Spec (CommRingCat.of (𝓞 K))) :=
    {y | a ∈ y.asIdeal}
  have hBadFinite : bad.Finite := numberField_badBasePrimes_finite a ha
  have hPreimage : (g ⁻¹' bad).Finite := g.finite_preimage hBadFinite
  have hUniv : (Set.univ : Set (originalCartierIntersectionScheme C E F)).Finite :=
    hPreimage.subset (by
      intro z hz
      exact hBad z)
  exact Set.finite_univ_iff.mp hUniv

/-- Finite subset of the ORIGINAL arithmetic surface obtained from
the actual DRR Cartier meeting and nonzero bad-base scalar. -/
theorem originalCartierMeeting_image_finite_of_badBaseScalar
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (a : 𝓞 K) (ha : a ≠ 0)
    (hBad : ∀ z : originalCartierIntersectionScheme C E F,
      a ∈ (originalCartierMeetingToBase C E F z).asIdeal) :
    (Set.range (originalCartierIntersectionImmersion C E F)).Finite := by
  letI : Finite (originalCartierIntersectionScheme C E F) :=
    originalCartierMeeting_finite_of_badBaseScalar C E F a ha hBad
  exact Set.finite_range _

/-- Exact FINSET of original surface points for this finite
Cartier intersection, with no arbitrary preselected point index. -/
noncomputable def originalCartierMeeting_support_of_badBaseScalar
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (a : 𝓞 K) (ha : a ≠ 0)
    (hBad : ∀ z : originalCartierIntersectionScheme C E F,
      a ∈ (originalCartierMeetingToBase C E F z).asIdeal) :
    Finset C.X :=
  (originalCartierMeeting_image_finite_of_badBaseScalar C E F a ha hBad).toFinset

theorem originalCartierMeeting_support_of_badBaseScalar_coe
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (a : 𝓞 K) (ha : a ≠ 0)
    (hBad : ∀ z : originalCartierIntersectionScheme C E F,
      a ∈ (originalCartierMeetingToBase C E F z).asIdeal) :
    (originalCartierMeeting_support_of_badBaseScalar C E F a ha hBad : Set C.X) =
      Set.range (originalCartierIntersectionImmersion C E F) := by
  exact Set.Finite.coe_toFinset
    (originalCartierMeeting_image_finite_of_badBaseScalar C E F a ha hBad)

end ArithCoh.Faltings.Calculus
