module

public import RequestProject.Faltings.Calculus.OriginalVerticalFibreEulerWeightedCore
public import RequestProject.Faltings.Calculus.OriginalHorizontalMeetingLocalFramesCore
public import RequestProject.DRR.Divisor.TwistLocalFramesCore

/-! The actual full-fibre insertion kernel is a line sheaf, with its already
proved weighted Euler increment. The carrier, adjunction unit and both H1
terms are unchanged. This only adds the line property of the same kernel;
it makes no tensor identification or positive-twist cancellation claim. -/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- The literal horizontal restriction kernel on the full vertical fibre is
locally rank one and has the complete nonreduced weighted Euler increment. -/
theorem originalVerticalFibre_horizontalInsertion_line_euler_eq_weightedIntersection
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (L : (C.f.fiber (originalFiniteBasePrime v)).Modules)
    (hL : LocallyRankOne L) :
    let vp := originalFiniteBasePrime v
    let k := kappaV v
    let W := originalHorizontalVerticalMeetingScheme C E vp
    let a := originalHorizontalVerticalMeetingToVerticalFibre C E vp
    let p := C.f.fiberToSpecResidueField vp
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
    LocallyRankOne (twistDown a L) ∧
    ((Module.finrank k (HR (baseHom p) L 0) : ℤ) -
        (Module.finrank k (HR (baseHom p) L 1) : ℤ)) -
      ((Module.finrank k (HR (baseHom p) (twistDown a L) 0) : ℤ) -
        (Module.finrank k (HR (baseHom p) (twistDown a L) 1) : ℤ)) =
      ((∑ z : W,
        let x := originalHorizontalVerticalMeetingImmersion C E vp z
        letI := originalSurfaceResidueFieldAlgebra C x
        originalHorizontalVertical_localIntersectionLength C E vp z *
          (Module.finrank ((Spec (CommRingCat.of (𝓞 K))).residueField (C.f x))
            (C.X.residueField x) : ℕ∞)).toNat : ℤ) := by
  have hkernel : LocallyRankOne
      (twistDown
        (originalHorizontalVerticalMeetingToVerticalFibre C E (originalFiniteBasePrime v)) L) :=
    locallyRankOne_twistDown _ L
      (originalHorizontalVerticalMeeting_ideal_locallyRankOne C E (originalFiniteBasePrime v)) hL
  exact ⟨hkernel,
    originalVerticalFibre_horizontalInsertion_euler_eq_weightedIntersection C E v L hL⟩

end ArithCoh.Faltings.Calculus
