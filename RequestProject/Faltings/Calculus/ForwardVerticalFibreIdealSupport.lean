import RequestProject.Faltings.Calculus.ForwardHorizontalVerticalFibreSupport
import RequestProject.Faltings.Calculus.ForwardOriginalCartierIdealSupport
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Faltings 1984 §2: the ACTUAL vertical fibre ideal sheaf and H × V support

Horizontal/vertical arithmetic intersections must use the actual
vertical fibre X_v = X ×_{Spec(O_K)} Spec(kappa(v)), not another
fictional horizontal finite-flat Cartier divisor.

For a NONZERO prime v of O_K, the original base point is closed.
Mathlib already proves:
  - IsClosed {v} iff v.asIdeal.IsMaximal;
  - a closed base point gives a CLOSED IMMERSION
    Spec(kappa(v)) -> Spec(O_K);
  - closed immersions are stable under base change;
  - Scheme.Hom.ker is the true intrinsic global ideal-sheaf data;
  - support(ker ι) is the closed image of ι;
  - support(I_E + I_v) = support(I_E) ∩ support(I_v).

We instantiate each on the ORIGINAL source geometry:
  C.f : X -> Spec(O_K),
  E.ι : E.D -> X finite flat over Spec(O_K),
  j_v : X_v -> X the true base-changed closed immersion.

Therefore, from a geometric prime v, we CONSTRUCT I_v=j_v.ker
without supplying a stalk-ideal table, arbitrary finite crossing
points, numerical intersection, or a new artificial divisor type.

The earlier finite-fibre producer gives
  support(I_E + I_v) = range(E.ι) ∩ C.f^{-1}({v})
and FINITENESS of that support. Unlike the horizontal/horizontal
theorem, no generic-disjointness, Artinianity or zero-dimensionality
hypothesis appears.

It remains a separate §2 task to derive that the ideal j_v.ker is
an effective Cartier ideal from flat base change of the invertible
prime ideal v (Dedekind), to identify the individual vertical
irreducible components of X_v with their multiplicities, and to
evaluate local module-length intersections. No unproved source
isometry, adjunction or Riemann-Roch identity is assumed.

Narrow uncompiled Lean SOURCE draft, not a kernel-verification receipt.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- A genuine nonzero number-field base prime is a CLOSED point
of Spec(O_K), since O_K is Dedekind of Krull dimension one. -/
theorem originalFiniteBasePrime_isClosed
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    IsClosed ({originalFiniteBasePrime v} :
      Set (Spec (CommRingCat.of (𝓞 K)))) := by
  exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal
    (originalFiniteBasePrime v)).mpr v.isMaximal

/-- Its residue-field point immersion is CLOSED, not merely a map
of generic topological points. -/
theorem originalFiniteBasePrime_isClosedImmersion
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    IsClosedImmersion
      ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField
        (originalFiniteBasePrime v)) :=
  (IsClosedImmersion.isClosed_singleton_iff_isClosedImmersion).mp
    (originalFiniteBasePrime_isClosed v)

/-- The TRUE fibre inclusion X_v -> X is a closed immersion,
derived by stable base change of the already proved closed prime
of the base scheme. -/
theorem originalVerticalFibre_isClosedImmersion
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    IsClosedImmersion
      (C.f.fiberι (originalFiniteBasePrime v)) := by
  letI : IsClosedImmersion
      ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField
        (originalFiniteBasePrime v)) :=
    originalFiniteBasePrime_isClosedImmersion v
  change IsClosedImmersion
    (CategoryTheory.Limits.pullback.fst C.f
      ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField
        (originalFiniteBasePrime v)))
  infer_instance

/-- Intrinsic ORIGINAL vertical-fibre ideal sheaf, constructed from
the genuine closed immersion of the fibre, not supplied as a
numerical prime-component coefficient. -/
noncomputable def originalVerticalFibreIdealSheaf
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    C.X.IdealSheafData :=
  (C.f.fiberι (originalFiniteBasePrime v)).ker

/-- Support of the ACTUAL original vertical ideal is precisely
the arithmetic fibre over the base prime. -/
theorem originalVerticalFibreIdealSheaf_support
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    ((originalVerticalFibreIdealSheaf C v).support : Set C.X) =
      C.f ⁻¹' ({originalFiniteBasePrime v} :
        Set (Spec (CommRingCat.of (𝓞 K)))) := by
  letI : IsClosedImmersion
      (C.f.fiberι (originalFiniteBasePrime v)) :=
    originalVerticalFibre_isClosedImmersion C v
  change
    (((C.f.fiberι (originalFiniteBasePrime v)).ker.support : Set C.X)) =
      C.f ⁻¹' {originalFiniteBasePrime v}
  rw [Scheme.Hom.support_ker]
  rw [((C.f.fiberι (originalFiniteBasePrime v)).isClosedEmbedding.isClosed_range).closure_eq]
  exact Scheme.Hom.range_fiberι C.f (originalFiniteBasePrime v)

/-- The scheme-theoretic sum of the ORIGINAL horizontal and
vertical ideal sheaves has the EXACT finite geometric intersection
support previously derived from the true horizontal fibre. -/
theorem originalHorizontalVerticalIdealSum_support
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    (((originalRelativeCartierIdealSheaf C E) ⊔
      (originalVerticalFibreIdealSheaf C v)).support : Set C.X) =
      originalHorizontalVerticalMeetingSet C E
        (originalFiniteBasePrime v) := by
  rw [Scheme.IdealSheafData.support_sup]
  change
    ((originalRelativeCartierIdealSheaf C E).support : Set C.X) ∩
      ((originalVerticalFibreIdealSheaf C v).support : Set C.X) =
    originalHorizontalVerticalMeetingSet C E (originalFiniteBasePrime v)
  rw [originalRelativeCartierIdealSheaf_support C E,
    originalVerticalFibreIdealSheaf_support C v]
  rfl

/-- The original horizontal/vertical ideal sum's geometric
support is FINITE, with neither a chosen finite point index nor
an arbitrary finite intersection coefficient as input. -/
theorem originalHorizontalVerticalIdealSum_support_finite
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    (((originalRelativeCartierIdealSheaf C E) ⊔
      (originalVerticalFibreIdealSheaf C v)).support : Set C.X).Finite := by
  rw [originalHorizontalVerticalIdealSum_support]
  exact originalHorizontalVerticalMeeting_set_finite C E
    (originalFiniteBasePrime v)

/-- Canonical finite point support of the original H×V
arithmetic intersection, determined by the ACTUAL ideal sheaf
sum rather than by a freely chosen geometric point list. -/
noncomputable def originalHorizontalVerticalIdealSum_supportFinset
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) : Finset C.X :=
  (originalHorizontalVerticalIdealSum_support_finite C E v).toFinset

theorem originalHorizontalVerticalIdealSum_supportFinset_coe
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    (originalHorizontalVerticalIdealSum_supportFinset C E v : Set C.X) =
      ((originalRelativeCartierIdealSheaf C E ⊔
        originalVerticalFibreIdealSheaf C v).support : Set C.X) := by
  exact Set.Finite.coe_toFinset
    (originalHorizontalVerticalIdealSum_support_finite C E v)

end ArithCoh.Faltings.Calculus
