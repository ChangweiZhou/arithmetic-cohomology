import GateANodePolynomialForward
import FormalSchemes.TateOverlapInversionIso
import FormalSchemes.TateOverlapDisjoint
noncomputable section
open AlgebraicGeometry FormalSpectrum RestrictedLaurentSeries
universe u
namespace Iut.SourceFaithful.GateANodePolynomialBackward
variable (R : Type u) [CommRing R] (I : Ideal R) (q : R) (hI : I.FG)

/-- Pullback from the neighboring node through the ORIGINAL inversion. -/
def backwardMap : annulusAlgebra R I q →+* RestrictedLaurentSeries R I :=
  (overlapEquiv R I q hI).toRingHom.comp
    ((annulusOverlapInversion R I q hI).symm.toRingHom.comp
      (algebraMap (annulusAlgebra R I q) (annulusOverlapY R I q)))

theorem backwardMap_algebraMap (r : R) :
    backwardMap R I q hI (algebraMap R (annulusAlgebra R I q) r) =
      algebraMap R (RestrictedLaurentSeries R I) r := by
  simp only [backwardMap, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe]
  rw [← IsScalarTower.algebraMap_apply R (annulusAlgebra R I q) (annulusOverlapY R I q)]
  have h := RingHom.congr_fun (annulusOverlapInversion_symm_comp_algebraMap R I q hI) r
  change (annulusOverlapInversion R I q hI).symm
    (algebraMap R (annulusOverlapY R I q) r) =
      algebraMap R (annulusOverlap R I q) r at h
  exact (congrArg (fun a => overlapEquiv R I q hI a) h).trans
    ((overlapHomAlg R I q hI).commutes r)

theorem backwardMap_y : backwardMap R I q hI (overlapY R I q) = X R I (-1) :=
  overlapEquiv_annulusOverlapInversion_symm_overlapY R I q hI

theorem backwardMap_x : backwardMap R I q hI (overlapX R I q) =
    algebraMap R (RestrictedLaurentSeries R I) q * X R I 1 := by
  have hxy := congrArg (backwardMap R I q hI) (overlapX_mul_overlapY R I q)
  rw [map_mul, backwardMap_y, backwardMap_algebraMap] at hxy
  have hu : X R I (-1) * X R I 1 = 1 := by
    rw [mul_comm, X_one_mul_X_neg_one]
  calc
    backwardMap R I q hI (overlapX R I q) =
        backwardMap R I q hI (overlapX R I q) * (X R I (-1) * X R I 1) := by rw [hu, mul_one]
    _ = _ := by rw [← mul_assoc, hxy]

def backward : MvPolynomial (Fin 2) R →+* LaurentPolynomial R :=
  MvPolynomial.eval₂Hom LaurentPolynomial.C (fun i =>
    if i=0 then LaurentPolynomial.C q * LaurentPolynomial.T 1
    else LaurentPolynomial.T (-1))

/-- Every polynomial retains the original backward/inversion coordinates. -/
theorem nodePolynomial_backward :
    (backwardMap R I q hI).comp (GateANodePolynomialForward.nodePolynomialMap R I q) =
    (algebraMap (LaurentPolynomial R) (RestrictedLaurentSeries R I)).comp
      (backward R q) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, GateANodePolynomialForward.nodePolynomialMap,
      backward, MvPolynomial.eval₂Hom_C]
    rw [backwardMap_algebraMap]
    exact (IsScalarTower.algebraMap_apply R (LaurentPolynomial R)
      (RestrictedLaurentSeries R I) r).symm
  · intro i
    by_cases hi : i=0
    · simp only [RingHom.comp_apply, GateANodePolynomialForward.nodePolynomialMap,
        backward, MvPolynomial.eval₂Hom_X', if_pos hi, map_mul]
      change backwardMap R I q hI (overlapX R I q) = _
      rw [backwardMap_x]
      rfl
    · simp only [RingHom.comp_apply, GateANodePolynomialForward.nodePolynomialMap,
        backward, MvPolynomial.eval₂Hom_X', if_neg hi]
      change backwardMap R I q hI (overlapY R I q) = _
      rw [backwardMap_y]
      rfl
end Iut.SourceFaithful.GateANodePolynomialBackward
#print axioms Iut.SourceFaithful.GateANodePolynomialBackward.nodePolynomial_backward
