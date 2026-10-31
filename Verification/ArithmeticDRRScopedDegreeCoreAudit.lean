import RequestProject.DRR.ArithmeticDRRScopedDegreeCore

/-!
Focused consumer audit for the scoped degree interface. The two fully
qualified Noether commands below are copied exactly from the existing
ArithmeticDRRNormalizationAudit. This file checks only the changed API;
it does not rebuild that audit's unrelated assembly imports.
-/

#check @ArithCoh.DRR.Isometry.noether_shape_of_isometry
#print axioms ArithCoh.DRR.Isometry.noether_shape_of_isometry

set_option autoImplicit false

open ArithCoh.Archimedean ArithCoh.DRR.Isometry

namespace ArithCoh.DRR.Isometry.DegreeBridgeAudit

/-- An actual consumer must supply the degree bridge for this exact input. -/
theorem scoped_degree_consumer {g : ℕ} (I : MetrizedDRRInput g)
    (B : IsometryDegreeBridge I) (hF W Dthick : ℝ)
    (hLam : B.lamDegree = 12 * hF)
    (hRhs : B.rhsDegree = W + Dthick - 4 * (g : ℝ) * Real.log (2 * Real.pi)) :
    12 * hF = W + Dthick + m5DeltaF I.lamL2 I.rhsArakelov I.mu
      - 4 * (g : ℝ) * Real.log (2 * Real.pi) :=
  noether_shape_of_isometry I B hF W Dthick hLam hRhs

#print axioms scoped_degree_consumer

end ArithCoh.DRR.Isometry.DegreeBridgeAudit
