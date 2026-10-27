import FaltingsRROriginalPrimeMeetingStalk
import FaltingsRROriginalRestrictionFiniteRingCard
import FaltingsRRActualIntersection
import RequestProject.Faltings.Calculus.OriginalMeetingStalkWeightedLengthCore
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! Full-localization cardinality of the SAME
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
local macro "meetingCardReadback%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualDistinctPrimeReadback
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

/-- The stalk kernel of a closed immersion, read at a composite point. The
composite is kept abstract so that no point equality is reduced. -/
private theorem meetingCard_stalkKernel_comp_germ {X P M : Scheme} (ip : P ⟶ X)
    [IsClosedImmersion ip] (j : M ⟶ P) (z : M) (U : X.Opens) (hU : IsAffineOpen U)
    (hx : (j ≫ ip) z ∈ U) :
    (show Ideal (X.presheaf.stalk ((j ≫ ip) z)) from RingHom.ker (ip.stalkMap (j z)).hom) =
      (ip.ker.ideal ⟨U, hU⟩).map (X.presheaf.germ U ((j ≫ ip) z) hx).hom :=
  closedImmersion_stalkKernel_germ_at_equal_point ip (j z) ((j ≫ ip) z) rfl U hU hx

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)
variable (p q : ((meetingCard% actualRRPrime) C))
local instance meetingCard_primeImmersion_isClosedImmersion (a : (meetingCard% actualRRPrime) C) :
    IsClosedImmersion ((meetingCard% actualRRPrimeImmersion) C a) :=
  (meetingCard% actualRRPrimeImmersion_isClosedImmersion) C a
local instance meetingCard_meetingImmersion_isClosedImmersion
    (a b : (meetingCard% actualRRPrime) C) :
    IsClosedImmersion ((meetingCard% actualRRPrimeMeetingImmersion) C a b) :=
  (meetingCard% actualRRPrimeMeeting_isClosedImmersion) C a b

/-- The two fixed I04 affine-chart ideals are exactly the original kernels
used by the surface-quotient map, including the second-point transport. -/
theorem actualRRPrimeMeeting_I04_stalkIdeals (z : ((meetingCard% actualRRPrimeMeeting) C p q)) :
    (intersectionCard% actualRRPrimeIdealAt) C p (((meetingCard% actualRRPrimeMeetingImmersion) C p q) z) =
      (meetingCardLocal% actualRRMeetingFirstStalkIdeal) C p q z ∧
    (intersectionCard% actualRRPrimeIdealAt) C q (((meetingCard% actualRRPrimeMeetingImmersion) C p q) z) =
      (meetingCardTransport% actualRRMeetingSecondStalkIdeal) C p q z := by
  let U := (intersectionCard% actualRRStalkChart) C (((meetingCard% actualRRPrimeMeetingImmersion) C p q) z)
  constructor
  · rw [(meetingCardLocal% actualRRMeetingFirstStalkIdeal.eq_1),
      (meetingCardReadback% actualRRPrimeStalkIdeal_readback)]
    have h := meetingCard_stalkKernel_comp_germ ((meetingCard% actualRRPrimeImmersion) C p)
      (pullback.fst ((meetingCard% actualRRPrimeImmersion) C p)
        ((meetingCard% actualRRPrimeImmersion) C q)) z U.val.1 U.val.2 U.property
    rw [(meetingCard% actualRRPrimeImmersion_kernel) C p] at h
    exact h.symm
  · rw [(meetingCardReadback% actualRRMeetingSecondStalkIdeal_named_readback) C p q z,
      (meetingCardReadback% actualRRStalkIdealTransport_readback),
      (meetingCardReadback% actualRRPrimeStalkIdeal_readback) C q]
    have h := closedImmersion_stalkKernel_germ_at_equal_point
      ((meetingCard% actualRRPrimeImmersion) C q) _ _
      ((meetingCardTransport% actualRRMeetingSecondPoint_eq) C p q z)
      U.val.1 U.val.2 U.property
    rw [(meetingCard% actualRRPrimeImmersion_kernel) C q] at h
    exact h.symm

/-- The literal quotient occurring in I04, not just a coordinate equation. -/
def actualRRPrimeMeeting_I04_quotientEquivStalk (z : ((meetingCard% actualRRPrimeMeeting) C p q)) :
    (C.X.presheaf.stalk (((meetingCard% actualRRPrimeMeetingImmersion) C p q) z) ⧸
      ((intersectionCard% actualRRPrimeIdealAt) C p (((meetingCard% actualRRPrimeMeetingImmersion) C p q) z) ⊔
        (intersectionCard% actualRRPrimeIdealAt) C q (((meetingCard% actualRRPrimeMeetingImmersion) C p q) z))) ≃+*
      ((meetingCard% actualRRPrimeMeeting) C p q).presheaf.stalk z :=
  (Ideal.quotEquivOfEq (congrArg₂ (· ⊔ ·)
    (actualRRPrimeMeeting_I04_stalkIdeals C p q z).1
    (actualRRPrimeMeeting_I04_stalkIdeals C p q z).2)).trans
      (actualRRPrimeMeeting_surfaceQuotientEquivStalk C p q z)

/-- Closed immersion identifies the ORIGINAL surface residue field with the
meeting's residue field. The map is the residue of its actual stalk map. -/
def actualRRPrimeMeeting_surfaceResidueEquiv (z : ((meetingCard% actualRRPrimeMeeting) C p q)) :
    C.X.residueField (((meetingCard% actualRRPrimeMeetingImmersion) C p q) z) ≃+* ((meetingCard% actualRRPrimeMeeting) C p q).residueField z := by
  refine RingEquiv.ofBijective (((meetingCard% actualRRPrimeMeetingImmersion) C p q).residueFieldMap z).hom ⟨RingHom.injective _, ?_⟩
  intro y
  obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨a, rfl⟩ := ((meetingCard% actualRRPrimeMeetingImmersion) C p q).stalkMap_surjective z b
  exact ⟨IsLocalRing.residue _ a, rfl⟩

variable [IsAffine ((meetingCard% actualRRPrimeMeeting) C p q)]

/-- Original affine-spectrum point, with no finite-set enumeration chosen. -/
def actualRRPrimeMeeting_spectrumEquiv : ((meetingCard% actualRRPrimeMeeting) C p q) ≃ PrimeSpectrum Γ(((meetingCard% actualRRPrimeMeeting) C p q), ⊤) :=
  ((meetingCard% actualRRPrimeMeeting) C p q).isoSpec.hom.homeomorph.toEquiv

/-- The FULL coordinate-ring localization is the original meeting stalk.
This uses only Spec.stalkIso and the original affine scheme isomorphism. -/
def actualRRPrimeMeeting_localizationEquivStalk (z : ((meetingCard% actualRRPrimeMeeting) C p q)) :
    Localization.AtPrime ((actualRRPrimeMeeting_spectrumEquiv C p q z).asIdeal) ≃+*
      ((meetingCard% actualRRPrimeMeeting) C p q).presheaf.stalk z :=
  (Spec.stalkIso Γ(((meetingCard% actualRRPrimeMeeting) C p q), ⊤) (((meetingCard% actualRRPrimeMeeting) C p q).isoSpec.hom z)).symm.commRingCatIsoToRingEquiv.trans
    (asIso (((meetingCard% actualRRPrimeMeeting) C p q).isoSpec.hom.stalkMap z)).commRingCatIsoToRingEquiv

variable [Finite Γ(((meetingCard% actualRRPrimeMeeting) C p q), ⊤)]

/-- Genuine finite stalks follow from full Artinian localization. In particular
no `toNat` or logarithm of zero is used to hide an infinite local module. -/
theorem actualRRPrimeMeeting_stalk_finite (z : ((meetingCard% actualRRPrimeMeeting) C p q)) : Finite (((meetingCard% actualRRPrimeMeeting) C p q).presheaf.stalk z) := by
  letI := originalRestrictionFiniteRingLocalization_finite Γ(((meetingCard% actualRRPrimeMeeting) C p q), ⊤)
    (actualRRPrimeMeeting_spectrumEquiv C p q z)
  exact Finite.of_surjective (actualRRPrimeMeeting_localizationEquivStalk C p q z)
    (actualRRPrimeMeeting_localizationEquivStalk C p q z).surjective

theorem actualRRPrimeMeeting_surfaceResidue_finite (z : ((meetingCard% actualRRPrimeMeeting) C p q)) :
    Finite (C.X.residueField (((meetingCard% actualRRPrimeMeetingImmersion) C p q) z)) := by
  letI := actualRRPrimeMeeting_stalk_finite C p q z
  letI : Finite (((meetingCard% actualRRPrimeMeeting) C p q).residueField z) :=
    Finite.of_surjective (IsLocalRing.residue
      (((meetingCard% actualRRPrimeMeeting) C p q).presheaf.stalk z))
      IsLocalRing.residue_surjective
  exact Finite.of_surjective (actualRRPrimeMeeting_surfaceResidueEquiv C p q z).symm
    (actualRRPrimeMeeting_surfaceResidueEquiv C p q z).symm.surjective

theorem actualRRPrimeMeeting_I04_length_ne_top (z : ((meetingCard% actualRRPrimeMeeting) C p q)) :
    Module.length (C.X.presheaf.stalk (((meetingCard% actualRRPrimeMeetingImmersion) C p q) z))
      ((C.X.presheaf.stalk (((meetingCard% actualRRPrimeMeetingImmersion) C p q) z)) ⧸
        ((intersectionCard% actualRRPrimeIdealAt) C p (((meetingCard% actualRRPrimeMeetingImmersion) C p q) z) ⊔
          (intersectionCard% actualRRPrimeIdealAt) C q (((meetingCard% actualRRPrimeMeetingImmersion) C p q) z))) ≠ ⊤ := by
  rw [quotientLengthCard% _ (actualRRPrimeMeeting_I04_quotientEquivStalk C p q z)]
  letI := actualRRPrimeMeeting_stalk_finite C p q z
  letI : IsArtinianRing (((meetingCard% actualRRPrimeMeeting) C p q).presheaf.stalk z) := isArtinian_of_finite
  exact Module.length_ne_top

/-- Local summands of the original full-localization formula, in exactly
I04's surface length and original surface residue-cardinality normalization. -/
theorem actualRRPrimeMeeting_localization_summand (z : ((meetingCard% actualRRPrimeMeeting) C p q)) :
    let P := (actualRRPrimeMeeting_spectrumEquiv C p q z).asIdeal
    ((Module.length (Localization.AtPrime P) (Localization.AtPrime P)).toNat : ℝ) *
        Real.log (Nat.card (IsLocalRing.ResidueField (Localization.AtPrime P)) : ℝ) =
      ((Module.length (C.X.presheaf.stalk (((meetingCard% actualRRPrimeMeetingImmersion) C p q) z))
        ((C.X.presheaf.stalk (((meetingCard% actualRRPrimeMeetingImmersion) C p q) z)) ⧸
          ((intersectionCard% actualRRPrimeIdealAt) C p (((meetingCard% actualRRPrimeMeetingImmersion) C p q) z) ⊔
            (intersectionCard% actualRRPrimeIdealAt) C q (((meetingCard% actualRRPrimeMeetingImmersion) C p q) z)))).toNat : ℝ) *
        Real.log (surfacePointResidueCard C.X (((meetingCard% actualRRPrimeMeetingImmersion) C p q) z) : ℝ) := by
  let e := actualRRPrimeMeeting_localizationEquivStalk C p q z
  have hlen := originalMeeting_selfLength_ringEquiv e
  have hquot := quotientLengthCard% _ (actualRRPrimeMeeting_I04_quotientEquivStalk C p q z)
  have hcard : Nat.card (IsLocalRing.ResidueField
      (Localization.AtPrime (actualRRPrimeMeeting_spectrumEquiv C p q z).asIdeal)) =
      surfacePointResidueCard C.X (((meetingCard% actualRRPrimeMeetingImmersion) C p q) z) := by
    exact Nat.card_congr ((IsLocalRing.ResidueField.mapEquiv e).trans
      (actualRRPrimeMeeting_surfaceResidueEquiv C p q z).symm).toEquiv
  dsimp only
  rw [hlen, hcard, hquot]

/-- The complete original global finite term. This is the SAME scheme with
all thickening retained and the SAME I04 finite support, not a reduced-point
sum or a vector-space dimension over a fictitious common residue field. -/
theorem actualRRPrimeMeeting_log_card_eq_finiteIntersection
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2) (hpq : p ≠ q) :
    Real.log (Nat.card Γ(((meetingCard% actualRRPrimeMeeting) C p q), ⊤) : ℝ) =
      actualRRDistinctPrimeFiniteIntersection C hdim p q hpq := by
  letI : Finite ((meetingCard% actualRRPrimeMeeting) C p q) := (meetingCard% actualRRDistinctPrimeMeeting_finite) C hdim p q hpq
  letI : Fintype ((meetingCard% actualRRPrimeMeeting) C p q) := Fintype.ofFinite _
  letI : IsArtinianRing Γ(((meetingCard% actualRRPrimeMeeting) C p q), ⊤) := isArtinian_of_finite
  letI : Fintype (PrimeSpectrum Γ(((meetingCard% actualRRPrimeMeeting) C p q), ⊤)) := Fintype.ofFinite _
  let w : C.X → ℝ := fun x =>
    ((Module.length (C.X.presheaf.stalk x)
      ((C.X.presheaf.stalk x) ⧸
        ((intersectionCard% actualRRPrimeIdealAt) C p x ⊔
          (intersectionCard% actualRRPrimeIdealAt) C q x))).toNat : ℝ) *
      Real.log (surfacePointResidueCard C.X x : ℝ)
  have hsum : (∑ z : ((meetingCard% actualRRPrimeMeeting) C p q), w (((meetingCard% actualRRPrimeMeetingImmersion) C p q) z)) =
      ∑ P : PrimeSpectrum Γ(((meetingCard% actualRRPrimeMeeting) C p q), ⊤),
        ((Module.length (Localization.AtPrime P.asIdeal) (Localization.AtPrime P.asIdeal)).toNat : ℝ) *
          Real.log (Nat.card (IsLocalRing.ResidueField (Localization.AtPrime P.asIdeal)) : ℝ) :=
    Fintype.sum_equiv (actualRRPrimeMeeting_spectrumEquiv C p q) _ _
      (fun z => (actualRRPrimeMeeting_localization_summand C p q z).symm)
  have hs : (meetingCard% actualRRDistinctPrimeMeeting_support) C hdim p q hpq =
      Finset.univ.image ((meetingCard% actualRRPrimeMeetingImmersion) C p q) := by
    apply Finset.coe_injective
    rw [(meetingCard% actualRRDistinctPrimeMeeting_support_coe), Finset.coe_image,
      Finset.coe_univ, Set.image_univ]
  calc
    Real.log (Nat.card Γ(((meetingCard% actualRRPrimeMeeting) C p q), ⊤) : ℝ) = ∑ z : ((meetingCard% actualRRPrimeMeeting) C p q), w (((meetingCard% actualRRPrimeMeetingImmersion) C p q) z) :=
      (originalRestrictionFiniteRing_log_card Γ(((meetingCard% actualRRPrimeMeeting) C p q), ⊤)).trans hsum.symm
    _ = actualRRDistinctPrimeFiniteIntersection C hdim p q hpq := by
      unfold actualRRDistinctPrimeFiniteIntersection
      rw [hs, Finset.sum_image (fun x _ y _ h => ((meetingCard% actualRRPrimeMeetingImmersion) C p q).isClosedEmbedding.injective h)]

end ArithCoh.Faltings.RiemannRochConstruction
