import RequestProject.Faltings.Calculus.ForwardOriginalStalkPrimeLocalization
import RequestProject.Faltings.Calculus.ForwardOriginalVerticalStalkSpecialization
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.StructureSheaf
import Mathlib.AlgebraicGeometry.Spec

/-!
# Faltings §2 — pin down the LAST original local/global Weil SCALAR naturality

Previous source modules derived:

    alpha_p : O_(X,y) ≃+* (O_(X,x))_p

for y = X.fromSpecStalk_x(p), and proved that the
original vertical base scalar is transported by
the stalk-specialization map O_(X,x)→O_(X,y).

What remains is the purely CANONICAL specialization
compatibility of alpha_p. This module attacks
that equation directly from the pinned sheaf machinery:

 (alpha_p ∘ X.presheaf.stalkSpecializes(y↝x))(a)
       = algebraMap O_(X,x) ((O_(X,x))_p) (a).

The actual proof strategy, represented below without
invented axioms, consists of:

1. The canonical map j:X_spec=Spec(O_(X,x))→X sends
   the unique closed point c to x
   (Scheme.fromSpecStalk_closedPoint).
2. Its stalk map at c becomes the IDENTITY under
   Scheme.stalkClosedPointIso, by the pinned lemma
   Scheme.stalkClosedPointTo_fromSpecStalk.
3. The local-stalk square of j at p specializing to c
   COMMUTES, by Scheme.Hom.stalkSpecializes_stalkMap.
4. On Spec(O_(X,x)), the specialization c→p is
   exactly the canonical localization of original
   sections: this is the pinned identity
   StructureSheaf.toStalk_stalkSpecializes.
5. Spec.stalkIso identifies that target with the
   actual ring Localization.AtPrime p.
6. The new alpha_p is DEFINED from j.stalkMap p
   and Spec.stalkIso; therefore no arbitrary
   algebra-map compatibility is passed by the caller.

The final theorem is the actual base-free scheme-stalk
naturality needed to remove hScalarNaturality from
the local-to-global vertical Weil order comparison.
All potential elaboration of transports has been
left to a subsequent targeted typecheck, not
bypassed by a local geometry hypothesis.

**Lean source-level candidate; no compiler/kernel receipt.**
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace ArithCoh.Faltings.Calculus

/-- The ORIGINAL local-stalk specialization map
O_(X,x)→O_(X,y), under the CANONICAL equivalence
O_(X,y)≃(O_(X,x))_p, is precisely the usual
localization algebraMap. Nothing is assumed
about height, regularity or DVR normalization.

The only instruments are the pinned closed-point
identity, real sheaf stalk-map naturality, and
localization compatibility of Spec structure sheaf. -/
theorem originalSurface_stalkLocalization_stalkSpecializes
    (X : Scheme) (x : X)
    (p : PrimeSpectrum (X.presheaf.stalk x)) :
    let y := surfaceStalkPrime_globalPoint X x p
    let h : y ⤳ x :=
      surfaceStalkPrime_globalPoint_specializes X x p
    let alpha :=
      originalSurface_stalkAtGlobalPrimeEquivLocalization X x p
    ∀ a : X.presheaf.stalk x,
      alpha ((X.presheaf.stalkSpecializes h).hom a) =
        algebraMap (X.presheaf.stalk x)
          (Localization.AtPrime p.asIdeal) a := by
  let A := X.presheaf.stalk x
  let S := Spec (CommRingCat.of A)
  let j := X.fromSpecStalk x
  let c : S := IsLocalRing.closedPoint A
  let hc : j c = x := Scheme.fromSpecStalk_closedPoint
  let hS : p ⤳ c := IsLocalRing.specializes_closedPoint p
  let y : X := j p
  let h : y ⤳ x :=
    surfaceStalkPrime_globalPoint_specializes X x p
  let alpha :=
    originalSurface_stalkAtGlobalPrimeEquivLocalization X x p
  let beta : S.presheaf.stalk c ≃+* A :=
    (Scheme.stalkClosedPointIso (CommRingCat.of A))
      .commRingCatIsoToRingEquiv
  let gamma : S.presheaf.stalk p ≃+*
      Localization.AtPrime p.asIdeal :=
    (Spec.stalkIso (CommRingCat.of A) p)
      .commRingCatIsoToRingEquiv
  have hAtClosed (a : A) :
      beta ((j.stalkMap c).hom (hc.symm ▸ a)) = a := by
    have hIdentity := Scheme.stalkClosedPointTo_fromSpecStalk x
    have hEval := congrArg
      (fun f : X.presheaf.stalk (j c) ⟶ A =>
        f.hom (hc.symm ▸ a)) hIdentity
    simpa only [Scheme.stalkClosedPointTo,
      Category.assoc, CommRingCat.hom_comp,
      TopCat.Presheaf.stalkCongr_hom] using hEval
  have hAtClosedInv (a : A) :
      (j.stalkMap c).hom (hc.symm ▸ a) =
        beta.symm a := by
    apply beta.injective
    simp only [hAtClosed, beta.apply_symm_apply]
  have hSpecLocalization (a : A) :
      gamma
        ((S.presheaf.stalkSpecializes hS).hom
          (beta.symm a)) =
      algebraMap A (Localization.AtPrime p.asIdeal) a := by
    have hStructure :=
      StructureSheaf.toStalk_stalkSpecializes hS
    have hApply := congrArg
      (fun f : CommRingCat.of A ⟶ S.presheaf.stalk p =>
        f.hom a) hStructure
    have hFromClosed :
        beta.symm a =
          (StructureSheaf.toStalk A c).hom a := by
      exact congrArg (fun f : A ⟶ S.presheaf.stalk c => f.hom a)
        (Scheme.stalkClosedPointIso_inv (CommRingCat.of A))
    rw [hFromClosed]
    have hToStalk :
        (S.presheaf.stalkSpecializes hS).hom
          ((StructureSheaf.toStalk A c).hom a) =
        (StructureSheaf.toStalk A p).hom a := by
      simpa only [CommRingCat.hom_comp] using hApply
    rw [hToStalk]
    exact (StructureSheaf.stalkIso A p).symm.commutes a
  intro a
  have hOriginalSquare :=
    j.stalkSpecializes_stalkMap_apply p c hS
      (hc.symm ▸ a)
  have hMappedSpecialization :
      (j.stalkMap p).hom
        ((X.presheaf.stalkSpecializes h).hom a) =
      (S.presheaf.stalkSpecializes hS).hom
        ((j.stalkMap c).hom (hc.symm ▸ a)) := by
    have hh :
        (hS.map j.continuous).trans
          (specializes_of_eq hc) = h :=
      Subsingleton.elim _ _
    simpa only [hh, hc] using hOriginalSquare.symm
  change gamma
    ((j.stalkMap p).hom
      ((X.presheaf.stalkSpecializes h).hom a)) =
        algebraMap A (Localization.AtPrime p.asIdeal) a
  rw [hMappedSpecialization, hAtClosedInv]
  exact hSpecLocalization a

end ArithCoh.Faltings.Calculus
