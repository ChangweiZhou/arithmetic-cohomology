import GateAFormalDivisorChartMaps
noncomputable section
set_option backward.isDefEq.respectTransparency false
open AlgebraicGeometry FormalSpectrum
universe u
namespace Iut.SourceFaithful.GateANodePolynomialForward
variable (R : Type u) [CommRing R] (I : Ideal R) (q : R) (hI : I.FG)

def nodePolynomialMap : MvPolynomial (Fin 2) R →+* annulusAlgebra R I q :=
  MvPolynomial.eval₂Hom (algebraMap R _) (fun i =>
    annulusMk R I q (if i=0 then annulusX R I else annulusY R I))

def forward : MvPolynomial (Fin 2) R →+* LaurentPolynomial R :=
  MvPolynomial.eval₂Hom LaurentPolynomial.C (fun i =>
    if i=0 then LaurentPolynomial.T 1 else
      LaurentPolynomial.C q * LaurentPolynomial.T (-1))

/-- The actual completed-node polynomial map is the literal original forward
Laurent map after passage through the original completed localization. -/
theorem nodePolynomial_forward :
    (overlapQuotHom R I q
      hI).comp (nodePolynomialMap R I q) =
    (algebraMap (LaurentPolynomial R)
      (RestrictedLaurentSeries R I)).comp
      (forward R q) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, nodePolynomialMap, forward, MvPolynomial.eval₂Hom_C]
    rw [overlapQuotHom_algebraMap]
    exact (IsScalarTower.algebraMap_apply R
      (LaurentPolynomial R)
      (RestrictedLaurentSeries R I) r).symm
  · intro i
    by_cases hi : i = 0
    · simp only [RingHom.comp_apply, nodePolynomialMap, forward,
        MvPolynomial.eval₂Hom_X', if_pos hi]
      rw [show annulusMk R I q
        (annulusX R I) =
        overlapX R I q from rfl]
      rw [overlapQuotHom_overlapX, RestrictedLaurentSeries.X,
        AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    · simp only [RingHom.comp_apply, nodePolynomialMap, forward,
        MvPolynomial.eval₂Hom_X', if_neg hi, map_mul]
      rw [overlapQuotHom_mk, overlapPolyHom_annulusY]
      congr 1
end Iut.SourceFaithful.GateANodePolynomialForward
#print axioms Iut.SourceFaithful.GateANodePolynomialForward.nodePolynomial_forward
