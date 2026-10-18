import RequestProject.Parshin.DoubleConicSections.KaehlerTangentLift

/-!
# Generator images of the genuine tangent algebra homomorphism

No arbitrary map is assumed. Each image is evaluated in the actual
two-step AdjoinRoot lift constructed in KaehlerTangentLift.
-/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.DoubleConicSections
open Polynomial
variable {R : Type*} [CommRing R]

theorem tangentChartHom_y (a : R) :
    tangentChartHom a (chartY a) = dualY a := by
  simp [tangentChartHom, chartY, y, liftCoordinates]

theorem tangentChartHom_u (a : R) :
    tangentChartHom a (chartU a) = dualU a := by
  simp [tangentChartHom, chartU, u, liftCoordinates]

theorem tangentChartHom_z (a : R) :
    tangentChartHom a (chartZ a) = dualZ a := by
  have hZ : chartZ a =
      chartY a ^ 2 + algebraMap R (Chart R a) a * chartU a := by
    rw [chart_y_relation]
    ring
  rw [hZ, map_add, map_pow, map_mul, AlgHom.commutes,
    tangentChartHom_y, tangentChartHom_u]
  change dualY a ^ 2 +
    TrivSqZeroExt.inl (algebraMap R (Chart R a) a) * dualU a = dualZ a
  rw [dual_y_relation]
  ring

end ArithCoh.Parshin.DoubleConicSections
