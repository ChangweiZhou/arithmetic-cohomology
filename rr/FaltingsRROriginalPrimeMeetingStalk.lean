import FaltingsRRActualDistinctPrimeLengthApplication
import FaltingsRRActualMeetingQuotientDonorPrefix

/-! The already used original horizontal quotient/stalk proof,
with only its affine-neighborhood receiver corrected. It now applies to the
SAME scheme-theoretic meeting of any two original primes, including vertical
primes. No new support, ideal, Cartier equation or compatibility is supplied. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Faltings.Calculus ArithCoh.RelativeCanonical
open scoped Classical
local macro "meeting%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualDistinctPrimeMeeting
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "meetingLocal%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualDistinctPrimeLengthApplication
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "meetingReadback%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualDistinctPrimeReadback
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "meetingTransport%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualDistinctPrimeTransport
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)
local notation "Prime" => (meeting% actualRRPrime) C
local notation "Z[" p "," q "]" => (meeting% actualRRPrimeMeeting) C p q
local notation "ι[" p "]" => (meeting% actualRRPrimeImmersion) C p
local notation "i[" p "," q "]" => (meeting% actualRRPrimeMeetingImmersion) C p q

/-- Only the actual target affine neighborhood is used. In contrast to the
old top-open receiver, this does not require the whole first prime affine. -/
theorem actualRRPrimeMeeting_firstStalkKernel (p q : Prime) (z : Z[p,q]) :
    RingHom.ker ((pullback.fst ι[p] ι[q]).stalkMap z).hom =
      ((meetingTransport% actualRRMeetingSecondStalkIdeal) C p q z).map
        (ι[p].stalkMap (pullback.fst ι[p] ι[q] z)).hom := by
  let ip := ι[p]
  let iq := ι[q]
  let j := pullback.fst ip iq
  let x := j z
  let zq := pullback.snd ip iq z
  letI : IsClosedImmersion ip := (meeting% actualRRPrimeImmersion_isClosedImmersion) C p
  letI : IsClosedImmersion iq := (meeting% actualRRPrimeImmersion_isClosedImmersion) C q
  have hzq : iq zq = ip x := (meetingTransport% actualRRMeetingSecondPoint_eq) C p q z
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (show ip x ∈ (⊤ : C.X.Opens) from trivial)
  let V := ip ⁻¹ᵁ U
  have hj := closedImmersion_stalkMap_kernel_idealOn_affineOpen
    j V (hU.preimage ip) z hx
  rw [Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    idealSheaf_comap_ideal_on_affinePreimage ip iq.ker U hU] at hj
  have hnat : (((meeting% actualRRPrimeClosure) C p).presheaf.germ V x hx).hom.comp
      (ip.app U).hom =
      (ip.stalkMap x).hom.comp (C.X.presheaf.germ U (ip x) hx).hom := by
    ext a
    exact (Scheme.Hom.germ_stalkMap_apply ip U x hx a).symm
  calc
    RingHom.ker (j.stalkMap z).hom =
        ((iq.ker.ideal ⟨U, hU⟩).map (ip.app U).hom).map
          (((meeting% actualRRPrimeClosure) C p).presheaf.germ V x hx).hom := hj
    _ = ((iq.ker.ideal ⟨U, hU⟩).map
          (C.X.presheaf.germ U (ip x) hx).hom).map (ip.stalkMap x).hom := by
      rw [Ideal.map_map, Ideal.map_map, hnat]
    _ = ((meetingTransport% actualRRMeetingSecondStalkIdeal) C p q z).map
        (ip.stalkMap x).hom := by
      rw [(meetingReadback% actualRRMeetingSecondStalkIdeal_named_readback) C p q z,
        (meetingReadback% actualRRStalkIdealTransport_readback),
        (meetingReadback% actualRRPrimeStalkIdeal_readback) C q,
        closedImmersion_stalkKernel_germ_at_equal_point iq _ _
          ((meetingTransport% actualRRMeetingSecondPoint_eq) C p q z) U hU hx]
      rfl

/-- The literal surface quotient by BOTH original immersion kernels is the
stalk of their original scheme-theoretic meeting. Nilpotents are retained. -/
def actualRRPrimeMeeting_surfaceQuotientEquivStalk (p q : Prime) (z : Z[p,q]) :
    (C.X.presheaf.stalk (i[p,q] z) ⧸
      ((meetingLocal% actualRRMeetingFirstStalkIdeal) C p q z ⊔
        (meetingTransport% actualRRMeetingSecondStalkIdeal) C p q z)) ≃+*
      (Z[p,q]).presheaf.stalk z := by
  let ip := ι[p]
  let iq := ι[q]
  let j := pullback.fst ip iq
  letI : IsClosedImmersion ip := (meeting% actualRRPrimeImmersion_isClosedImmersion) C p
  letI : IsClosedImmersion iq := (meeting% actualRRPrimeImmersion_isClosedImmersion) C q
  let f := (ip.stalkMap (j z)).hom
  let J := (meetingTransport% actualRRMeetingSecondStalkIdeal) C p q z
  have hf : Function.Surjective f := ip.stalkMap_surjective (j z)
  have hj : Function.Surjective (j.stalkMap z).hom := j.stalkMap_surjective z
  have hker : RingHom.ker (j.stalkMap z).hom = J.map f :=
    actualRRPrimeMeeting_firstStalkKernel C p q z
  exact (quotientKerSupEquivQuotientMap f hf J).trans
    ((Ideal.quotEquivOfEq hker.symm).trans
      (RingHom.quotientKerEquivOfSurjective hj))
end ArithCoh.Faltings.RiemannRochConstruction
