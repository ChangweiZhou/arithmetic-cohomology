import FaltingsRROriginalPrimeMeetingStalk
import FaltingsRROriginalRestrictionFiniteRingCard
import FaltingsRRActualIntersection
import RequestProject.Faltings.Calculus.OriginalMeetingStalkWeightedLengthCore
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! SOURCE ONLY / UNCOMPILED. Full-localization cardinality of the SAME
scheme-theoretic original p×q meeting, read back to the exact I04 surface
ideals and support. Affineness and finiteness are the existing geometric
instances, not a replacement ring, reduced intersection, or coefficient field. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Faltings.Calculus
open scoped Classical BigOperators
local macro "meetingCard%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualDistinctPrimeMeeting
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "meetingCardLocal%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualDistinctPrimeLengthApplication
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "meetingCardTransport%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualDistinctPrimeTransport
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "intersectionCard%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualIntersection
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "quotientLengthCard%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.Calculus.OriginalMeetingStalkWeightedLengthCore
    `ArithCoh.Faltings.Calculus.quotient_length_eq_self_of_ringEquiv)
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- Existing quotient-length transport, twice at the zero ideal, is ordinary
ring-isomorphism invariance of self length. No new length theorem is assumed. -/
private theorem originalMeeting_selfLength_ringEquiv
    {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    Module.length R R = Module.length S S := by
  have h₁ := quotientLengthCard% (⊥ : Ideal R) ((RingEquiv.quotientBot R).trans e)
  have h₂ := quotientLengthCard% (⊥ : Ideal R) (RingEquiv.quotientBot R)
  exact h₂.symm.trans h₁

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)
local notation "Prime" => (meetingCard% actualRRPrime) C
variable (p q : Prime)
local notation "Z" => (meetingCard% actualRRPrimeMeeting) C p q
local notation "i" => (meetingCard% actualRRPrimeMeetingImmersion) C p q
local notation "ip" => (meetingCard% actualRRPrimeImmersion) C p
local notation "iq" => (meetingCard% actualRRPrimeImmersion) C q
local instance : IsClosedImmersion ip := (meetingCard% actualRRPrimeImmersion_isClosedImmersion) C p
local instance : IsClosedImmersion iq := (meetingCard% actualRRPrimeImmersion_isClosedImmersion) C q
local instance : IsClosedImmersion i := (meetingCard% actualRRPrimeMeeting_isClosedImmersion) C p q

/-- The two fixed I04 affine-chart ideals are exactly the original kernels
used by the surface-quotient map, including the second-point transport. -/
theorem actualRRPrimeMeeting_I04_stalkIdeals (z : Z) :
    (intersectionCard% actualRRPrimeIdealAt) C p (i z) =
      (meetingCardLocal% actualRRMeetingFirstStalkIdeal) C p q z ∧
    (intersectionCard% actualRRPrimeIdealAt) C q (i z) =
      (meetingCardTransport% actualRRMeetingSecondStalkIdeal) C p q z := by
  let U := (intersectionCard% actualRRStalkChart) C (i z)
  constructor
  · have h := closedImmersion_stalkKernel_germ_at_equal_point
      ip (pullback.fst ip iq z) (i z) rfl U.val.1 U.val.2 U.property
    rw [(meetingCard% actualRRPrimeImmersion_kernel) C p] at h
    exact h.symm
  · have h := closedImmersion_stalkKernel_germ_at_equal_point
      iq (pullback.snd ip iq z) (i z)
      ((meetingCardTransport% actualRRMeetingSecondPoint_eq) C p q z)
      U.val.1 U.val.2 U.property
    rw [(meetingCard% actualRRPrimeImmersion_kernel) C q] at h
    exact h.symm

/-- The literal quotient occurring in I04, not just a coordinate equation. -/
def actualRRPrimeMeeting_I04_quotientEquivStalk (z : Z) :
    (C.X.presheaf.stalk (i z) ⧸
      ((intersectionCard% actualRRPrimeIdealAt) C p (i z) ⊔
        (intersectionCard% actualRRPrimeIdealAt) C q (i z))) ≃+*
      Z.presheaf.stalk z :=
  (Ideal.quotEquivOfEq (congrArg₂ (· ⊔ ·)
    (actualRRPrimeMeeting_I04_stalkIdeals C p q z).1
    (actualRRPrimeMeeting_I04_stalkIdeals C p q z).2)).trans
      (actualRRPrimeMeeting_surfaceQuotientEquivStalk C p q z)

/-- Closed immersion identifies the ORIGINAL surface residue field with the
meeting's residue field. The map is the residue of its actual stalk map. -/
def actualRRPrimeMeeting_surfaceResidueEquiv (z : Z) :
    C.X.residueField (i z) ≃+* Z.residueField z := by
  refine RingEquiv.ofBijective (i.residueFieldMap z).hom ⟨RingHom.injective _, ?_⟩
  intro y
  obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨a, rfl⟩ := i.stalkMap_surjective z b
  exact ⟨IsLocalRing.residue _ a, rfl⟩

variable [IsAffine Z]

/-- Original affine-spectrum point, with no finite-set enumeration chosen. -/
def actualRRPrimeMeeting_spectrumEquiv : Z ≃ PrimeSpectrum Γ(Z, ⊤) :=
  Z.isoSpec.hom.homeomorph.toEquiv

/-- The FULL coordinate-ring localization is the original meeting stalk.
This uses only Spec.stalkIso and the original affine scheme isomorphism. -/
def actualRRPrimeMeeting_localizationEquivStalk (z : Z) :
    Localization.AtPrime ((actualRRPrimeMeeting_spectrumEquiv C p q z).asIdeal) ≃+*
      Z.presheaf.stalk z :=
  (Scheme.Spec.stalkIso Γ(Z, ⊤) (Z.isoSpec.hom z)).symm.commRingCatIsoToRingEquiv.trans
    (asIso (Z.isoSpec.hom.stalkMap z)).commRingCatIsoToRingEquiv

variable [Finite Γ(Z, ⊤)]

/-- Genuine finite stalks follow from full Artinian localization. In particular
no `toNat` or logarithm of zero is used to hide an infinite local module. -/
theorem actualRRPrimeMeeting_stalk_finite (z : Z) : Finite (Z.presheaf.stalk z) := by
  letI := originalRestrictionFiniteRingLocalization_finite Γ(Z, ⊤)
    (actualRRPrimeMeeting_spectrumEquiv C p q z)
  exact Finite.of_surjective (actualRRPrimeMeeting_localizationEquivStalk C p q z)
    (actualRRPrimeMeeting_localizationEquivStalk C p q z).surjective

theorem actualRRPrimeMeeting_surfaceResidue_finite (z : Z) :
    Finite (C.X.residueField (i z)) := by
  letI := actualRRPrimeMeeting_stalk_finite C p q z
  letI : Finite (Z.residueField z) := inferInstance
  exact Finite.of_surjective (actualRRPrimeMeeting_surfaceResidueEquiv C p q z).symm
    (actualRRPrimeMeeting_surfaceResidueEquiv C p q z).symm.surjective

theorem actualRRPrimeMeeting_I04_length_ne_top (z : Z) :
    Module.length (C.X.presheaf.stalk (i z))
      ((C.X.presheaf.stalk (i z)) ⧸
        ((intersectionCard% actualRRPrimeIdealAt) C p (i z) ⊔
          (intersectionCard% actualRRPrimeIdealAt) C q (i z))) ≠ ⊤ := by
  rw [quotientLengthCard% _ (actualRRPrimeMeeting_I04_quotientEquivStalk C p q z)]
  letI := actualRRPrimeMeeting_stalk_finite C p q z
  letI : IsArtinianRing (Z.presheaf.stalk z) := isArtinian_of_finite _ _
  exact Module.length_ne_top

/-- Local summands of the original full-localization formula, in exactly
I04's surface length and original surface residue-cardinality normalization. -/
theorem actualRRPrimeMeeting_localization_summand (z : Z) :
    let P := (actualRRPrimeMeeting_spectrumEquiv C p q z).asIdeal
    ((Module.length (Localization.AtPrime P) (Localization.AtPrime P)).toNat : ℝ) *
        Real.log (Nat.card (IsLocalRing.ResidueField (Localization.AtPrime P)) : ℝ) =
      ((Module.length (C.X.presheaf.stalk (i z))
        ((C.X.presheaf.stalk (i z)) ⧸
          ((intersectionCard% actualRRPrimeIdealAt) C p (i z) ⊔
            (intersectionCard% actualRRPrimeIdealAt) C q (i z)))).toNat : ℝ) *
        Real.log (surfacePointResidueCard C.X (i z) : ℝ) := by
  let e := actualRRPrimeMeeting_localizationEquivStalk C p q z
  have hlen := originalMeeting_selfLength_ringEquiv e
  have hquot := quotientLengthCard% _ (actualRRPrimeMeeting_I04_quotientEquivStalk C p q z)
  have hcard : Nat.card (IsLocalRing.ResidueField
      (Localization.AtPrime (actualRRPrimeMeeting_spectrumEquiv C p q z).asIdeal)) =
      surfacePointResidueCard C.X (i z) := by
    exact Nat.card_congr ((IsLocalRing.ResidueField.mapEquiv e).trans
      (actualRRPrimeMeeting_surfaceResidueEquiv C p q z).symm).toEquiv
  dsimp only
  rw [hlen, hcard, hquot]

/-- The complete original global finite term. This is the SAME scheme with
all thickening retained and the SAME I04 finite support, not a reduced-point
sum or a vector-space dimension over a fictitious common residue field. -/
theorem actualRRPrimeMeeting_log_card_eq_finiteIntersection
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2) (hpq : p ≠ q) :
    Real.log (Nat.card Γ(Z, ⊤) : ℝ) =
      actualRRDistinctPrimeFiniteIntersection C hdim p q hpq := by
  letI : Finite Z := (meetingCard% actualRRDistinctPrimeMeeting_finite) C hdim p q hpq
  letI : Fintype Z := Fintype.ofFinite _
  letI : IsArtinianRing Γ(Z, ⊤) := isArtinian_of_finite _ _
  letI : Fintype (PrimeSpectrum Γ(Z, ⊤)) := Fintype.ofFinite _
  let w : C.X → ℝ := fun x =>
    ((Module.length (C.X.presheaf.stalk x)
      ((C.X.presheaf.stalk x) ⧸
        ((intersectionCard% actualRRPrimeIdealAt) C p x ⊔
          (intersectionCard% actualRRPrimeIdealAt) C q x))).toNat : ℝ) *
      Real.log (surfacePointResidueCard C.X x : ℝ)
  have hΣ : (∑ z : Z, w (i z)) =
      ∑ P : PrimeSpectrum Γ(Z, ⊤),
        ((Module.length (Localization.AtPrime P.asIdeal) (Localization.AtPrime P.asIdeal)).toNat : ℝ) *
          Real.log (Nat.card (IsLocalRing.ResidueField (Localization.AtPrime P.asIdeal)) : ℝ) :=
    Fintype.sum_equiv (actualRRPrimeMeeting_spectrumEquiv C p q) _ _
      (fun z => (actualRRPrimeMeeting_localization_summand C p q z).symm)
  have hs : (meetingCard% actualRRDistinctPrimeMeeting_support) C hdim p q hpq =
      Finset.univ.image i := by
    apply Finset.coe_injective
    rw [(meetingCard% actualRRDistinctPrimeMeeting_support_coe), Finset.coe_image,
      Finset.coe_univ, Set.image_univ]
  calc
    Real.log (Nat.card Γ(Z, ⊤) : ℝ) = ∑ z : Z, w (i z) :=
      (originalRestrictionFiniteRing_log_card Γ(Z, ⊤)).trans hΣ.symm
    _ = actualRRDistinctPrimeFiniteIntersection C hdim p q hpq := by
      unfold actualRRDistinctPrimeFiniteIntersection
      rw [hs, Finset.sum_image (fun x _ y _ h => i.isClosedEmbedding.injective h)]
      rfl

end ArithCoh.Faltings.RiemannRochConstruction
