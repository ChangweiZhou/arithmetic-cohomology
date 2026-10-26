import FaltingsRRActualDistinctPrimeMeeting
import FaltingsRRActualIntersectionDonorPrefix

/- Private actual application using the exact once-built checked geometry.
No redefinition of the prime carrier, closure, or original immersion. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Faltings.Calculus ArithCoh.RelativeCanonical
open scoped Classical
local macro "actualMeeting%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRActualDistinctPrimeMeeting
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K)


/- PRIVATE SOURCE-ONLY literal actual-prime quotient/length application.
Append before the final namespace end of checked meeting02. Required owners:
  RequestProject.Faltings.Calculus.ForwardCartierIdealAtlas
  RequestProject.Faltings.Calculus.ForwardGeometricCartierPairing
No diagonal number, metric, pairing, local equations, ideal table, or local
principality certificate is supplied as an extra geometric premise.
-/

open scoped BigOperators

/-- Exactly the original prime immersion stalk kernel, named once before any transport. -/
private def actualRRPrimeStalkIdeal (p : (actualMeeting% actualRRPrime) C)
    (z : (actualMeeting% actualRRPrimeClosure) C p) :
    Ideal (C.X.presheaf.stalk ((actualMeeting% actualRRPrimeImmersion) C p z)) :=
  RingHom.ker (((actualMeeting% actualRRPrimeImmersion) C p).stalkMap z).hom

private theorem actualRRPrimeStalkIdeal_isPrincipal [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (p : (actualMeeting% actualRRPrime) C) (z : (actualMeeting% actualRRPrimeClosure) C p) :
    (actualRRPrimeStalkIdeal C p z).IsPrincipal := by
  letI : IsLocallyNoetherian C.X := originalProjectiveCurve_isLocallyNoetherian C
  obtain ⟨hprime, hheight⟩ := (actualMeeting% actualRRPrime_stalkKernel_prime_height) C p z
  letI := hprime
  obtain ⟨t, ht, _, _⟩ :=
    local_heightOne_regularGenerator_of_regular_dim_le_two
      (hregular ((actualMeeting% actualRRPrimeImmersion) C p z))
      (hdim ((actualMeeting% actualRRPrimeImmersion) C p z))
      (RingHom.ker (((actualMeeting% actualRRPrimeImmersion) C p).stalkMap z).hom) hheight
  change (RingHom.ker (((actualMeeting% actualRRPrimeImmersion) C p).stalkMap z).hom).IsPrincipal
  rw [ht]
  infer_instance

#print axioms actualRRPrimeStalkIdeal_isPrincipal

/-- Exactly the second projection point of the checked literal meeting. -/
private def actualRRMeetingSecondSourcePoint (p q : (actualMeeting% actualRRPrime) C)
    (z : (actualMeeting% actualRRPrimeMeeting) C p q) :
    (actualMeeting% actualRRPrimeClosure) C q :=
  pullback.snd ((actualMeeting% actualRRPrimeImmersion) C p)
    ((actualMeeting% actualRRPrimeImmersion) C q) z

private theorem actualRRMeetingSecondPoint_eq (p q : (actualMeeting% actualRRPrime) C)
    (z : (actualMeeting% actualRRPrimeMeeting) C p q) :
    (actualMeeting% actualRRPrimeImmersion) C q (actualRRMeetingSecondSourcePoint C p q z) =
      (actualMeeting% actualRRPrimeMeetingImmersion) C p q z := by
  exact congrArg (fun f : (actualMeeting% actualRRPrimeMeeting) C p q ⟶ C.X => f z)
    (pullback.condition (f := (actualMeeting% actualRRPrimeImmersion) C p)
      (g := (actualMeeting% actualRRPrimeImmersion) C q)).symm

/-- This is the original point-equality transport, with independent typed arguments. -/
private def actualRRStalkIdealTransport {X : Scheme} {x y : X}
    (e : x = y) (I : Ideal (X.presheaf.stalk x)) : Ideal (X.presheaf.stalk y) := e ▸ I

private theorem actualRRStalkIdealTransport_isPrincipal {X : Scheme} {x y : X}
    (e : x = y) (I : Ideal (X.presheaf.stalk x)) (hI : I.IsPrincipal) :
    (actualRRStalkIdealTransport e I).IsPrincipal := by
  cases e
  exact hI

#print axioms actualRRStalkIdealTransport_isPrincipal

/-- Same original kernel, same projection point and same equality cast.
The reducible wrappers prevent a second elaboration of the kernel's proof arguments. -/
private def actualRRMeetingSecondStalkIdeal (p q : (actualMeeting% actualRRPrime) C)
    (z : (actualMeeting% actualRRPrimeMeeting) C p q) :
    Ideal (C.X.presheaf.stalk ((actualMeeting% actualRRPrimeMeetingImmersion) C p q z)) :=
  actualRRStalkIdealTransport (actualRRMeetingSecondPoint_eq C p q z)
    (actualRRPrimeStalkIdeal C q (actualRRMeetingSecondSourcePoint C p q z))

private theorem actualRRMeetingSecondStalkIdeal_isPrincipal [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (p q : (actualMeeting% actualRRPrime) C)
    (z : (actualMeeting% actualRRPrimeMeeting) C p q) :
    (actualRRMeetingSecondStalkIdeal C p q z).IsPrincipal :=
  actualRRStalkIdealTransport_isPrincipal (actualRRMeetingSecondPoint_eq C p q z)
    (actualRRPrimeStalkIdeal C q (actualRRMeetingSecondSourcePoint C p q z))
    (actualRRPrimeStalkIdeal_isPrincipal C hregular hdim q
      (actualRRMeetingSecondSourcePoint C p q z))

#print axioms actualRRMeetingSecondStalkIdeal_isPrincipal
end ArithCoh.Faltings.RiemannRochConstruction
