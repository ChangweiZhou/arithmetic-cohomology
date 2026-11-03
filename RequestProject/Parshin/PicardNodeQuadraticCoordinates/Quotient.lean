import RequestProject.Parshin.PicardNodeQuadraticCoordinates.LinearChange
import Mathlib.RingTheory.Ideal.Quotient.Operations
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardNodeQuadraticCoordinates
open MvPowerSeries PicardToricIntegration
variable {R : Type*} [CommRing R]
def quadraticEquation (s : R) : BivariateSeries R := X 1^2-X 0*X 1+C s
abbrev QuadraticFormalNode (s : R) := BivariateSeries R ⧸ Ideal.span {quadraticEquation s}
lemma node_ideal_transported (s : R) :
    Ideal.span {quadraticEquation s} =
      (Ideal.span {seriesNodeEquation s}).map (linearChange.symm.toRingEquiv.toRingHom) := by
  rw [Ideal.map_span,Set.image_singleton]
  change Ideal.span {quadraticEquation s} = Ideal.span {minusMap (seriesNodeEquation s)}
  rw [quadratic_equation]
  exact (Ideal.span_singleton_neg _).symm
/-- Actual completed-node quotient equivalence with the formal monic quadratic
presentation. Completeness/Weierstrass comparison with the polynomial root
algebra remains a separate theorem. -/
def node_quadratic_equiv (s : R) : SeriesNode s ≃ₐ[R] QuadraticFormalNode s :=
  Ideal.quotientEquivAlg _ _ linearChange.symm (node_ideal_transported s)
lemma node_quadratic_U (s : R) :
    node_quadratic_equiv s (seriesU s) =
      Ideal.Quotient.mk _ (X 0-X 1 : BivariateSeries R) := by
  change Ideal.Quotient.mk _ (minusMap (X 0 : BivariateSeries R)) = _
  rw [minusMap_X]
  rfl
lemma node_quadratic_V (s : R) :
    node_quadratic_equiv s (seriesV s) = Ideal.Quotient.mk _ (X 1 : BivariateSeries R) := by
  change Ideal.Quotient.mk _ (minusMap (X 1 : BivariateSeries R)) = _
  rw [minusMap_X]
  rfl
end ArithCoh.Parshin.PicardNodeQuadraticCoordinates
