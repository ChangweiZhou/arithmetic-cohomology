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
  simp [tangentChartHom, chartZ, tangentBaseMap, liftCoordinates,
    AdjoinRoot.lift_of, IsScalarTower.algebraMap_apply]

end ArithCoh.Parshin.DoubleConicSections
