import RequestProject.Parshin.DoubleConicSections.Tower
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.Stability

noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.DoubleConicSections
open Polynomial CategoryTheory AlgebraicGeometry
variable (R : Type*) [CommRing R]
/-- The actual `X = 1` affine coordinate ring, with coefficient variable `z`. -/
abbrev Chart (a : R) := CoordinateRing (C a) (1 : R[X]) X
instance innerChartModule : Module R (URing (1 : R[X]) X) := Algebra.toModule
instance innerChartDistribSMul : DistribSMul R (URing (1 : R[X]) X) where
  smul_zero := (innerChartModule R).toDistribMulAction.smul_zero
  smul_add := (innerChartModule R).toDistribMulAction.smul_add
instance chart_flat (a : R) : Module.Flat R (Chart R a) :=
  Module.Flat.trans R R[X] (Chart R a)
def chartProjection (a : R) :
    Spec (CommRingCat.of (Chart R a)) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Chart R a)))
instance chartProjection_flat (a : R) : Flat (chartProjection R a) := by
  rw [chartProjection, HasRingHomProperty.Spec_iff (P := @Flat)]
  exact RingHom.flat_algebraMap_iff.mpr inferInstance
variable {R}
def chartZ (a : R) : Chart R a := algebraMap R[X] (Chart R a) X
def chartU (a : R) : Chart R a := u (C a) (1 : R[X]) X
def chartY (a : R) : Chart R a := y (C a) (1 : R[X]) X
lemma chart_u_relation (a : R) : chartU a ^ 2 = 1 + chartZ a ^ 4 := by
  simpa [chartU, chartZ] using u_relation (C a) (1 : R[X]) X
lemma chart_y_relation (a : R) :
    chartY a ^ 2 = chartZ a - algebraMap R (Chart R a) a * chartU a := by
  simpa [chartY, chartZ, chartU, IsScalarTower.algebraMap_apply R R[X] (Chart R a)]
    using y_relation (C a) (1 : R[X]) X
lemma chart_elimination (a : R) :
    chartU a ^ 2 - 1 -
      (chartY a ^ 2 + algebraMap R (Chart R a) a * chartU a)^4 = 0 := by
  rw [chart_y_relation, chart_u_relation]
  ring
end ArithCoh.Parshin.DoubleConicSections
