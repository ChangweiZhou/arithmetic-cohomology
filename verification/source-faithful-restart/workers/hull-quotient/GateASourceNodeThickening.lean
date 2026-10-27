import GateANodePolynomialForward
import Iut.SourceFaithful.Algebra.FiniteThickening

/-! SOURCE ONLY. Actual source-annulus consumption of the checked finite
thickening theorem. The completed node relation and ideal of definition
are identified explicitly; no formal Pic or marking theorem is inferred. -/
noncomputable section
open AlgebraicGeometry FormalSpectrum
universe u
namespace Iut.SourceFaithful.GateASourceNodeThickening
variable (R : Type u) [CommRing R] [IsNoetherianRing R] (I : Ideal R) (q : R)

private theorem fHat_eq_annulusRel : GateAKernels.FiniteThickening.fHat I q = annulusRel R I q := by
  unfold GateAKernels.FiniteThickening.fHat GateAKernels.FiniteThickening.nodePoly
  simp only [map_sub, map_mul, annulusRel, annulusX, annulusY]
  congr 1
  have hc := IsScalarTower.algebraMap_apply R (MvPolynomial (Fin 2) R)
    (annulusRing R I) q
  simpa only [MvPolynomial.algebraMap_eq, AdicCompletion.algebraMap_apply] using hc.symm

/-- Exact identification of the generic checked completed node with the
literal original restricted-series annulus. -/
def nodeAnnulusEquiv : GateAKernels.FiniteThickening.CNode I q ≃ₐ[R] annulusAlgebra R I q := by
  refine Ideal.quotientEquivAlg _ _ (AlgEquiv.refl : GateAKernels.FiniteThickening.SHat I ≃ₐ[R] annulusRing R I) ?_
  rw [Ideal.map_id]
  change Ideal.span {annulusRel R I q} = Ideal.span {GateAKernels.FiniteThickening.fHat I q}
  rw [fHat_eq_annulusRel]

/-- The compared ideal is the ORIGINAL source annulus ideal of definition. -/
theorem nodeAnnulusEquiv_ideal :
    (GateAKernels.FiniteThickening.K I q).map (nodeAnnulusEquiv R I q).toRingHom = annulusIdealOfDefinition R I q := by
  rw [GateAKernels.FiniteThickening.K, Ideal.map_map]
  have hc : (nodeAnnulusEquiv R I q).toRingHom.comp
      (algebraMap R (GateAKernels.FiniteThickening.CNode I q)) = algebraMap R (annulusAlgebra R I q) := by
    ext a
    exact (nodeAnnulusEquiv R I q).commutes a
  rw [hc]
  exact annulus_map_eq R I q

/-- Finite thickenings of the SAME source annulus are its literal polynomial
node thickenings. No uniformizer replacement or completion-quotient assumption. -/
def actualThickEquiv (r : ℕ) :
    (annulusAlgebra R I q ⧸ (annulusIdealOfDefinition R I q)^r) ≃ₐ[R]
      GateAKernels.FiniteThickening.PolyThick I q r :=
  (Ideal.quotientEquivAlg ((GateAKernels.FiniteThickening.K I q)^r) ((annulusIdealOfDefinition R I q)^r)
    (nodeAnnulusEquiv R I q) (by rw [Ideal.map_pow, nodeAnnulusEquiv_ideal])).symm.trans
      (GateAKernels.FiniteThickening.thickEquiv I q r)

end Iut.SourceFaithful.GateASourceNodeThickening
#print axioms Iut.SourceFaithful.GateASourceNodeThickening.nodeAnnulusEquiv
#print axioms Iut.SourceFaithful.GateASourceNodeThickening.nodeAnnulusEquiv_ideal
#print axioms Iut.SourceFaithful.GateASourceNodeThickening.actualThickEquiv
