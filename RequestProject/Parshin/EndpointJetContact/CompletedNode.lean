import RequestProject.Parshin.PicardToricIntegration.CompletedChart
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.EndpointJetContact
open MvPowerSeries PicardToricIntegration
variable {R : Type*} [CommRing R]
/-- Actual completed-node homomorphism underlying the quotient-coordinate
calculation. No assertion of the full invariant subring or global quotient. -/
def completedSquareMap (s : R) : SeriesNode (s^2) →+* SeriesNode s :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (expand 2 (by decide)).toRingHom) (by
    intro p hp
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton'.mp hp
    rw [map_mul]
    suffices ((Ideal.Quotient.mk (Ideal.span {seriesNodeEquation s})).comp
        (expand 2 (by decide)).toRingHom) (seriesNodeEquation (s^2))=0 by rw [this,mul_zero]
    simp only [RingHom.comp_apply,seriesNodeEquation,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,map_sub,map_mul,expand_X,expand_C,map_pow]
    change seriesU s^2*seriesV s^2-(algebraMap R (SeriesNode s) s)^2=0
    rw [←mul_pow,series_node_relation,sub_self])

lemma completedSquareMap_mk (s : R) (p : BivariateSeries R) :
    completedSquareMap s (Ideal.Quotient.mk _ p)=Ideal.Quotient.mk _ (expand 2 (by decide) p) := by
  simp [completedSquareMap]
lemma completedSquareMap_U (s : R) : completedSquareMap s (seriesU (s^2))=seriesU s^2 := by
  rw [seriesU,completedSquareMap_mk,expand_X,map_pow];rfl
lemma completedSquareMap_V (s : R) : completedSquareMap s (seriesV (s^2))=seriesV s^2 := by
  rw [seriesV,completedSquareMap_mk,expand_X,map_pow];rfl


end ArithCoh.Parshin.EndpointJetContact
