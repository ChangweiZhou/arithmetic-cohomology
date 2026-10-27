import GateASourceNodeThickening
import GateALevelCoherence

/-! SOURCE ONLY. Identify the checked generic thickening power map with
ORIGINAL nodeLevelMap by the accepted coefficient/X/Y extensionality theorem.
Matching symbols alone is not used as the identification theorem. -/
noncomputable section
open AlgebraicGeometry FormalSpectrum
universe u
namespace Iut.SourceFaithful.GateASourceNodeThickeningPower
open GateASourceNodeThickening GateANodePolynomialForward
variable (R : Type u) [CommRing R] [IsNoetherianRing R] (I : Ideal R) (q : R)

private theorem polynomialToAnnulus_eq :
    (annulusMk R I q).toRingHom.comp
      (algebraMap (MvPolynomial (Fin 2) R) (annulusRing R I)) = nodePolynomialMap R I q := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, nodePolynomialMap, MvPolynomial.eval₂Hom_C]
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply R
      (MvPolynomial (Fin 2) R) (annulusRing R I)]
    exact (annulusMk R I q).commutes a
  · intro i
    fin_cases i <;> simp [nodePolynomialMap, annulusX, annulusY,
      AdicCompletion.algebraMap_apply]

private theorem nodeAnnulusEquiv_polynomial (p : MvPolynomial (Fin 2) R) :
    nodeAnnulusEquiv R I q (Ideal.Quotient.mk _
      (algebraMap (MvPolynomial (Fin 2) R) (GateAKernels.FiniteThickening.SHat I) p)) =
      nodePolynomialMap R I q p := by
  change (annulusMk R I q) ((algebraMap (MvPolynomial (Fin 2) R) (annulusRing R I)) p) = _
  exact congrArg (fun f : MvPolynomial (Fin 2) R →+* annulusAlgebra R I q => f p)
    (polynomialToAnnulus_eq R I q)

variable (S : Type u) [CommRing S] [IsNoetherianRing S] (J : Ideal S)
  (φ : R →+* S) (hφ : I.map φ ≤ J) (k : ℕ) (q' : S) (hq : φ q = q'^k)

/-- The generic checked map transported to the literal original annuli. -/
def originalPowerMap : annulusAlgebra R I q →+* annulusAlgebra S J q' :=
  (nodeAnnulusEquiv S J q').toRingHom.comp
    ((GateAKernels.FiniteThickening.cMap I J q φ hφ k q' hq).comp
      (nodeAnnulusEquiv R I q).symm.toRingHom)

private theorem originalPowerMap_polynomial (p : MvPolynomial (Fin 2) R) :
    originalPowerMap R I q S J φ hφ k q' hq (nodePolynomialMap R I q p) =
      nodePolynomialMap S J q' (GateAKernels.FiniteThickening.powMap φ k p) := by
  have hi : (nodeAnnulusEquiv R I q).symm (nodePolynomialMap R I q p) =
      Ideal.Quotient.mk _ (algebraMap (MvPolynomial (Fin 2) R)
        (GateAKernels.FiniteThickening.SHat I) p) := by
    apply (nodeAnnulusEquiv R I q).injective
    rw [AlgEquiv.apply_symm_apply, nodeAnnulusEquiv_polynomial]
  simp only [originalPowerMap, RingHom.comp_apply, hi,
    GateAKernels.FiniteThickening.cMap, Ideal.Quotient.lift_mk,
    GateAKernels.FiniteThickening.hatMap_algebraMap]
  exact nodeAnnulusEquiv_polynomial S J q' _

/-- Exact ORIGINAL power-map identification, derived by the checked
node extensionality theorem, including its original coefficient-ideal input. -/
theorem originalPowerMap_eq_nodeLevelMap :
    originalPowerMap R I q S J φ hφ k q' hq =
      GateALevelNodeMap.nodeLevelMap I J φ hφ q q' k hq := by
  apply GateALevelRootCover.node_hom_ext_node I J φ hφ q q'
  · intro a
    have he := originalPowerMap_polynomial R I q S J φ hφ k q' hq (MvPolynomial.C a)
    simpa [nodePolynomialMap] using he
  · intro a
    exact GateALevelNodeMap.nodeLevelMap_algebraMap I J φ hφ q q' k hq a
  · rw [GateALevelNodeMap.nodeLevelMap_x]
    have he := originalPowerMap_polynomial R I q S J φ hφ k q' hq (MvPolynomial.X 0)
    simpa [nodePolynomialMap, GateAKernels.FiniteThickening.powMap_X] using he
  · rw [GateALevelNodeMap.nodeLevelMap_y]
    have he := originalPowerMap_polynomial R I q S J φ hφ k q' hq (MvPolynomial.X 1)
    simpa [nodePolynomialMap, GateAKernels.FiniteThickening.powMap_X] using he
end Iut.SourceFaithful.GateASourceNodeThickeningPower
#print axioms Iut.SourceFaithful.GateASourceNodeThickeningPower.originalPowerMap
#print axioms Iut.SourceFaithful.GateASourceNodeThickeningPower.originalPowerMap_eq_nodeLevelMap
