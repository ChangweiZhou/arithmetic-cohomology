import RequestProject.Parshin.IterationThirtySix.NodalDiagonal
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! The diagonal ideal remains nonprincipal at the actual node-origin local ring. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationThirtySix
variable {k : Type*} [Field k]

def originResidue : NodeRing k →+* k :=
  (TrivSqZeroExt.fstHom k k (k × k)).toRingHom.comp nodeFirstJet

def originIdeal : Ideal (NodeRing k) := RingHom.ker originResidue

theorem originResidue_coordinates (i : Fin 4) :
    originResidue (nodeCoordinate (k := k) i) = 0 := by
  fin_cases i <;>
    simp [originResidue, nodeCoordinate, nodeFirstJet, polynomialFirstJet]

theorem originResidue_constants (a : k) :
    originResidue (Ideal.Quotient.mk _ (MvPolynomial.C a) : NodeRing k) = a := by
  simp [originResidue, nodeFirstJet, polynomialFirstJet]

theorem originResidue_surjective : Function.Surjective (originResidue (k := k)) := by
  intro a
  exact ⟨Ideal.Quotient.mk _ (MvPolynomial.C a), originResidue_constants a⟩

instance originIdeal_isMaximal : (originIdeal (k := k)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (originResidue (k := k)) originResidue_surjective

instance originIdeal_isPrime : (originIdeal (k := k)).IsPrime :=
  RingHom.ker_isPrime (originResidue (k := k))

abbrev NodeLocalRing (k : Type*) [Field k] := Localization.AtPrime (originIdeal (k := k))

theorem nodeFirstJet_denominators (y : (originIdeal (k := k)).primeCompl) :
    IsUnit (nodeFirstJet (y : NodeRing k)) := by
  apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
  apply isUnit_iff_ne_zero.mpr
  have hy := y.property
  change (nodeFirstJet (y : NodeRing k)).fst ≠ 0 at hy
  exact hy

def localizedFirstJet : NodeLocalRing k →+* FirstJet k :=
  IsLocalization.lift (M := (originIdeal (k := k)).primeCompl) nodeFirstJet_denominators

def localizedDiagonalIdeal : Ideal (NodeLocalRing k) :=
  Ideal.map (algebraMap (NodeRing k) (NodeLocalRing k)) diagonalIdeal

theorem localizedDiagonalIdeal_not_principal :
    ¬ (localizedDiagonalIdeal (k := k)).IsPrincipal := by
  have h := firstJet_pair_not_principal (localizedFirstJet (k := k))
    (algebraMap (NodeRing k) (NodeLocalRing k) (nodeCoordinate 0 - nodeCoordinate 2))
    (algebraMap (NodeRing k) (NodeLocalRing k) (nodeCoordinate 1 - nodeCoordinate 3))
    (by
      rw [localizedFirstJet, IsLocalization.lift_eq]
      simp [nodeFirstJet, nodeCoordinate, polynomialFirstJet, MvPolynomial.eval₂Hom_X'])
    (by
      rw [localizedFirstJet, IsLocalization.lift_eq]
      simp [nodeFirstJet, nodeCoordinate, polynomialFirstJet, MvPolynomial.eval₂Hom_X'])
  change ¬ (Ideal.map (algebraMap (NodeRing k) (NodeLocalRing k))
    (Ideal.span ({nodeCoordinate 0 - nodeCoordinate 2,
      nodeCoordinate 1 - nodeCoordinate 3} : Set (NodeRing k)))).IsPrincipal
  rw [Ideal.map_span]
  simpa only [Set.image_insert_eq, Set.image_singleton] using h

end ArithCoh.Parshin.IterationThirtySix
