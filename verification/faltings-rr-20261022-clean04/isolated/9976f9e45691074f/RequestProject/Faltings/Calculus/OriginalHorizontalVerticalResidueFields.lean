module

public import RequestProject.Faltings.Calculus.OriginalFinitePlaceResidueFields
public import RequestProject.Faltings.Calculus.OriginalFinitePlaceResidueFieldsContinuation
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Finiteness.Cardinality

/-! Finiteness at the actual horizontal/vertical meeting point, followed by
the existing canonical residue-field degree formula. -/
@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry NumberField CategoryTheory CategoryTheory.Limits
open ArithCoh.Curves ArithCoh.DRR.Divisor
namespace ArithCoh.Faltings.Calculus
variable {K : Type} [Field K] [NumberField K]

/-- The actual finite fibre has a finite ring of global sections: its
original finite top-section map has finite source, canonically identified
with the residue field at the original number-field prime. -/
theorem originalHorizontalVerticalMeeting_sections_finite
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Finite Γ(originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v), ⊤) := by
  let e := originalHorizontalCartierToBase C E
  let k := (Spec (CommRingCat.of (𝓞 K))).residueField (originalFiniteBasePrime v)
  let W := e.fiber (originalFiniteBasePrime v)
  let π : W ⟶ Spec k := e.fiberToSpecResidueField (originalFiniteBasePrime v)
  letI : IsFinite e := originalHorizontalCartierToBase_isFinite C E
  letI : IsFinite π := MorphismProperty.pullback_snd _ _ inferInstance
  letI : Finite k := originalFinitePrime_schemeResidueFinite v
  letI : Finite Γ(Spec k, ⊤) := Finite.of_surjective
    (Scheme.ΓSpecIso k).commRingCatIsoToRingEquiv.symm
    (Scheme.ΓSpecIso k).commRingCatIsoToRingEquiv.symm.surjective
  letI : Algebra Γ(Spec k, ⊤) Γ(W, ⊤) := π.appTop.hom.toAlgebra
  letI : Module.Finite Γ(Spec k, ⊤) Γ(W, ⊤) :=
    ((HasAffineProperty.iff_of_isAffine (P := @IsFinite) (f := π)).mp
      (inferInstance : IsFinite π)).2
  exact Module.finite_of_finite Γ(Spec k, ⊤)

/-- This is the same Artinian localization-surjectivity argument as the
existing vertical affine-local donor, applied directly to the genuine
affine fibre and its native stalk. No separate affine model is chosen. -/
theorem originalHorizontalVerticalMeeting_stalk_finite
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E (originalFiniteBasePrime v)) :
    Finite ((originalHorizontalVerticalMeetingScheme C E
      (originalFiniteBasePrime v)).presheaf.stalk z) := by
  let W := originalHorizontalVerticalMeetingScheme C E (originalFiniteBasePrime v)
  letI : IsFinite (originalHorizontalCartierToBase C E) :=
    originalHorizontalCartierToBase_isFinite C E
  letI : IsAffine W := inferInstance
  let U : W.Opens := ⊤
  have hU : IsAffineOpen U := isAffineOpen_top W
  let zU : U := ⟨z, by trivial⟩
  letI : Finite Γ(W, U) := originalHorizontalVerticalMeeting_sections_finite C E v
  letI : IsArtinianRing Γ(W, U) := isArtinian_of_finite
  letI : Algebra Γ(W, U) (W.presheaf.stalk z) :=
    W.presheaf.algebra_section_stalk zU
  letI : IsLocalization.AtPrime (W.presheaf.stalk z)
      (hU.primeIdealOf zU).asIdeal := hU.isLocalization_stalk zU
  exact Finite.of_surjective (algebraMap Γ(W, U) (W.presheaf.stalk z))
    (IsArtinianRing.localization_surjective
      (hU.primeIdealOf zU).asIdeal.primeCompl (W.presheaf.stalk z))

/-- The surface residue field at the literal image of the meeting point
is finite. Its map into the actual fibre residue field is the original
immersion's residueFieldMap, and injectivity is field-hom injectivity. -/
theorem originalHorizontalVertical_surfaceResidue_finite
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E (originalFiniteBasePrime v)) :
    Finite (C.X.residueField
      (originalHorizontalVerticalMeetingImmersion C E (originalFiniteBasePrime v) z)) := by
  let W := originalHorizontalVerticalMeetingScheme C E (originalFiniteBasePrime v)
  letI : Finite (W.presheaf.stalk z) :=
    originalHorizontalVerticalMeeting_stalk_finite C E v z
  letI : Finite (W.residueField z) := Finite.of_surjective
    (IsLocalRing.residue (W.presheaf.stalk z)) IsLocalRing.residue_surjective
  exact Finite.of_injective
    ((originalHorizontalVerticalMeetingImmersion C E
      (originalFiniteBasePrime v)).residueFieldMap z).hom
    ((originalHorizontalVerticalMeetingImmersion C E
      (originalFiniteBasePrime v)).residueFieldMap z).hom.injective

/-- The residue factor at an actual meeting point retains the true
extension degree for the algebra induced by C.f. -/
theorem originalHorizontalVertical_surfaceResidue_card_pow_finrank
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : originalHorizontalVerticalMeetingScheme C E (originalFiniteBasePrime v)) :
    let x := originalHorizontalVerticalMeetingImmersion C E (originalFiniteBasePrime v) z
    letI := originalSurfaceResidueFieldAlgebra C x
    Nat.card (C.X.residueField x) = Nat.card (𝓞 K ⧸ v.asIdeal) ^
      Module.finrank ((Spec (CommRingCat.of (𝓞 K))).residueField (C.f x))
        (C.X.residueField x) := by
  let x := originalHorizontalVerticalMeetingImmersion C E (originalFiniteBasePrime v) z
  letI := originalSurfaceResidueFieldAlgebra C x
  have hx : C.f x = originalFiniteBasePrime v := by
    have hz : (originalHorizontalCartierToBase C E).fiberι
        (originalFiniteBasePrime v) z ∈
        Set.range ((originalHorizontalCartierToBase C E).fiberι
          (originalFiniteBasePrime v)) := ⟨z, rfl⟩
    rw [Scheme.Hom.range_fiberι] at hz
    exact hz
  have hcard : Nat.card ((Spec (CommRingCat.of (𝓞 K))).residueField (C.f x)) =
      Nat.card (𝓞 K ⧸ v.asIdeal) :=
    (congrArg (fun y => Nat.card ((Spec (CommRingCat.of (𝓞 K))).residueField y)) hx).trans
      (originalFinitePrime_schemeResidueCard v)
  calc
    Nat.card (C.X.residueField x) =
        Nat.card ((Spec (CommRingCat.of (𝓞 K))).residueField (C.f x)) ^
          Module.finrank ((Spec (CommRingCat.of (𝓞 K))).residueField (C.f x))
            (C.X.residueField x) :=
      originalSurfaceResidueField_card_pow_finrank C x
        (originalHorizontalVertical_surfaceResidue_finite C E v z)
    _ = _ := congrArg (fun n : ℕ => n ^
      Module.finrank ((Spec (CommRingCat.of (𝓞 K))).residueField (C.f x))
        (C.X.residueField x)) hcard

end ArithCoh.Faltings.Calculus
