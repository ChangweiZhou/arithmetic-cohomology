module

public import RequestProject.Faltings.Calculus.OriginalHorizontalMeetingTensorInclusionCore
public import RequestProject.Faltings.Calculus.OriginalVerticalFibreKernelLineEulerCore
public import RequestProject.DRR.Divisor.PositiveTwistCommonFramesCore
public import RequestProject.PNCohomology.CohomologyIsoCore

/-! Positive horizontal insertion on the actual full vertical fibre.
The positive line is the existing common-frame inverse-ideal construction.
Its actual restriction kernel cancels to the original line, with the native
inclusion normalization. The existing weighted Euler identity is transported
through the base-linear cohomology equivalence in degrees zero and one. -/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.DRR.Divisor ArithCoh.RelativeCanonical
open ArithCoh.PNCoh
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- The positive twist made by the existing chosen common frames of the
original line and the actual meeting ideal. -/
def originalHorizontalVerticalMeeting_positiveTwist
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K)))
    (L : (C.f.fiber v).Modules) (hL : LocallyRankOne L) :
    (C.f.fiber v).Modules :=
  (commonFrames L
    (immersionIdealSheaf (originalHorizontalVerticalMeetingToVerticalFibre C E v))
    hL (originalHorizontalVerticalMeeting_ideal_locallyRankOne C E v)).invGF

/-- The constructed positive twist has actual local line frames. -/
theorem originalHorizontalVerticalMeeting_positiveTwist_locallyRankOne
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K)))
    (L : (C.f.fiber v).Modules) (hL : LocallyRankOne L) :
    LocallyRankOne
      (originalHorizontalVerticalMeeting_positiveTwist C E v L hL) :=
  (commonFrames L
    (immersionIdealSheaf (originalHorizontalVerticalMeetingToVerticalFibre C E v))
    hL (originalHorizontalVerticalMeeting_ideal_locallyRankOne C E v)).invGF_locallyRankOne

/-- Negative-after-positive cancellation for the literal adjunction-unit
kernel on the actual full fibre, using the existing tensor cancellation. -/
def originalHorizontalVerticalMeeting_positiveKernelIso
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K)))
    (L : (C.f.fiber v).Modules) (hL : LocallyRankOne L) :
    twistDown (originalHorizontalVerticalMeetingToVerticalFibre C E v)
      (originalHorizontalVerticalMeeting_positiveTwist C E v L hL) ≅ L := by
  let c := commonFrames L
    (immersionIdealSheaf (originalHorizontalVerticalMeetingToVerticalFibre C E v))
    hL (originalHorizontalVerticalMeeting_ideal_locallyRankOne C E v)
  exact (originalHorizontalVerticalMeeting_idealTensorIso C E v
    c.invGF c.invGF_locallyRankOne).symm ≪≫ c.tensorInvGFIso

/-- The canceled kernel inclusion retains its actual multiplication map.
This fixes the map, as well as the isomorphism class of the kernel. -/
theorem originalHorizontalVerticalMeeting_positiveKernelIso_inv_comp_inclusion
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K)))
    (L : (C.f.fiber v).Modules) (hL : LocallyRankOne L) :
    let c := commonFrames L
      (immersionIdealSheaf (originalHorizontalVerticalMeetingToVerticalFibre C E v))
      hL (originalHorizontalVerticalMeeting_ideal_locallyRankOne C E v)
    (originalHorizontalVerticalMeeting_positiveKernelIso C E v L hL).inv ≫
        (insertionSequence (originalHorizontalVerticalMeetingToVerticalFibre C E v)
          c.invGF).f =
      c.tensorInvGFIso.inv ≫
        originalHorizontalVerticalMeeting_idealAction C E v c.invGF := by
  let c := commonFrames L
    (immersionIdealSheaf (originalHorizontalVerticalMeetingToVerticalFibre C E v))
    hL (originalHorizontalVerticalMeeting_ideal_locallyRankOne C E v)
  change
    (c.tensorInvGFIso.inv ≫
      (originalHorizontalVerticalMeeting_idealTensorIso C E v
        c.invGF c.invGF_locallyRankOne).hom) ≫
        (insertionSequence (originalHorizontalVerticalMeetingToVerticalFibre C E v)
          c.invGF).f =
      c.tensorInvGFIso.inv ≫
        originalHorizontalVerticalMeeting_idealAction C E v c.invGF
  rw [Category.assoc,
    originalHorizontalVerticalMeeting_idealTensorIso_comp_inclusion]

/-- The actual positive-twist Euler increment is the full nonreduced
weighted intersection sum. Both H1 terms remain, and the cohomology
comparison is linear for the unchanged native residue-field action. -/
theorem originalVerticalFibre_positiveTwist_euler_eq_weightedIntersection
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (L : (C.f.fiber (originalFiniteBasePrime v)).Modules)
    (hL : LocallyRankOne L) :
    let vp := originalFiniteBasePrime v
    let k := kappaV v
    let W := originalHorizontalVerticalMeetingScheme C E vp
    let p := C.f.fiberToSpecResidueField vp
    let P := originalHorizontalVerticalMeeting_positiveTwist C E vp L hL
    letI : Finite W := by
      letI : IsFinite (originalHorizontalCartierToBase C E) :=
        originalHorizontalCartierToBase_isFinite C E
      letI : IsAffine W := inferInstance
      letI : Finite Γ(W, ⊤) := originalHorizontalVerticalMeeting_sections_finite C E v
      letI : IsArtinianRing Γ(W, ⊤) := isArtinian_of_finite
      letI : Finite (Spec Γ(W, ⊤)) :=
        inferInstanceAs (Finite (PrimeSpectrum Γ(W, ⊤)))
      exact Finite.of_equiv (Spec Γ(W, ⊤)) W.isoSpec.hom.homeomorph.toEquiv.symm
    letI : Fintype W := Fintype.ofFinite W
    ((Module.finrank k (HR (baseHom p) P 0) : ℤ) -
        (Module.finrank k (HR (baseHom p) P 1) : ℤ)) -
      ((Module.finrank k (HR (baseHom p) L 0) : ℤ) -
        (Module.finrank k (HR (baseHom p) L 1) : ℤ)) =
      ((∑ z : W,
        let x := originalHorizontalVerticalMeetingImmersion C E vp z
        letI := originalSurfaceResidueFieldAlgebra C x
        originalHorizontalVertical_localIntersectionLength C E vp z *
          (Module.finrank ((Spec (CommRingCat.of (𝓞 K))).residueField (C.f x))
            (C.X.residueField x) : ℕ∞)).toNat : ℤ) := by
  let vp := originalFiniteBasePrime v
  let k := kappaV v
  let a := originalHorizontalVerticalMeetingToVerticalFibre C E vp
  let p := C.f.fiberToSpecResidueField vp
  let P := originalHorizontalVerticalMeeting_positiveTwist C E vp L hL
  have hP : LocallyRankOne P :=
    originalHorizontalVerticalMeeting_positiveTwist_locallyRankOne C E vp L hL
  let e : twistDown a P ≅ L :=
    originalHorizontalVerticalMeeting_positiveKernelIso C E vp L hL
  have h0 : Module.finrank k (HR (baseHom p) (twistDown a P) 0) =
      Module.finrank k (HR (baseHom p) L 0) :=
    (HR_linearEquiv_of_iso (baseHom p) e 0).finrank_eq
  have h1 : Module.finrank k (HR (baseHom p) (twistDown a P) 1) =
      Module.finrank k (HR (baseHom p) L 1) :=
    (HR_linearEquiv_of_iso (baseHom p) e 1).finrank_eq
  change Module.finrank (kappaV v)
      (HR (baseHom (C.f.fiberToSpecResidueField (originalFiniteBasePrime v)))
        (twistDown (originalHorizontalVerticalMeetingToVerticalFibre C E
          (originalFiniteBasePrime v)) P) 0) =
    Module.finrank (kappaV v)
      (HR (baseHom (C.f.fiberToSpecResidueField (originalFiniteBasePrime v))) L 0) at h0
  change Module.finrank (kappaV v)
      (HR (baseHom (C.f.fiberToSpecResidueField (originalFiniteBasePrime v)))
        (twistDown (originalHorizontalVerticalMeetingToVerticalFibre C E
          (originalFiniteBasePrime v)) P) 1) =
    Module.finrank (kappaV v)
      (HR (baseHom (C.f.fiberToSpecResidueField (originalFiniteBasePrime v))) L 1) at h1
  have h := originalVerticalFibre_horizontalInsertion_euler_eq_weightedIntersection
    C E v P hP
  simpa only [h0, h1] using h

end ArithCoh.Faltings.Calculus
