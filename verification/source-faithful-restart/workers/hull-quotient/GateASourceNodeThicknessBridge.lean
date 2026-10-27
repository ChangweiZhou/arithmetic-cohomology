import GateANodePolynomialForward
import Iut.SourceFaithful.Algebra.NodeChartFlatness

/-! SOURCE ONLY: polynomial-node comparison with the literal original completed
annulus. This map is not claimed to be an isomorphism, and algebraic flatness is
not transferred to the completion by assumption. -/
noncomputable section
open AlgebraicGeometry FormalSpectrum
universe u
namespace Iut.SourceFaithful.GateASourceNodeThicknessBridge
variable (R : Type u) [CommRing R] (I : Ideal R) (q : R)

private theorem relation_in_kernel :
    GateAKernels.NodeThickness.nodeIdeal q ≤
      RingHom.ker (GateANodePolynomialForward.nodePolynomialMap R I q) := by
  apply Ideal.span_le.mpr
  intro p hp
  rcases Set.mem_singleton_iff.mp hp with rfl
  change GateANodePolynomialForward.nodePolynomialMap R I q
    (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C q) = 0
  simpa only [GateANodePolynomialForward.nodePolynomialMap, map_sub, map_mul,
    MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, if_pos rfl,
    if_neg (show (1 : Fin 2) ≠ 0 by decide), ite_true] using
    (sub_eq_zero.mpr (annulus_coord_mul R I q))


/-- The original polynomial node maps to its literal completed annulus.
No equivalence with a completion has yet been asserted. -/
def nodeToOriginalAnnulus : GateAKernels.NodeThickness.NodeChart q →+*
    annulusAlgebra R I q :=
  Ideal.Quotient.lift _ (GateANodePolynomialForward.nodePolynomialMap R I q)
    (relation_in_kernel R I q)

/-- The map is induced by the already checked original polynomial map. -/
theorem nodeToOriginalAnnulus_mk (p : MvPolynomial (Fin 2) R) :
    nodeToOriginalAnnulus R I q (Ideal.Quotient.mk _ p) =
      GateANodePolynomialForward.nodePolynomialMap R I q p := rfl

end Iut.SourceFaithful.GateASourceNodeThicknessBridge
#print axioms Iut.SourceFaithful.GateASourceNodeThicknessBridge.nodeToOriginalAnnulus
#print axioms Iut.SourceFaithful.GateASourceNodeThicknessBridge.nodeToOriginalAnnulus_mk
