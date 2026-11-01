module

public import RequestProject.ProjectiveTwists.FiniteChartGluing

/-! Exact product of genuine chart transition cocycles. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace ArithCoh.RelativeCanonical
open ArithCoh.Geom
variable {X : Scheme.{0}} {ι : Type} {U : ι → X.Opens}

def productChartCocycle (g h : ChartCocycle U) : ChartCocycle U where
  transition i j := g.transition i j * h.transition i j
  identity i W hi := by rw [map_mul, g.identity i W hi, h.identity i W hi, mul_one]
  composition i j k W hi hj hk := by
    simp only [map_mul]
    calc
      _ = (resO (le_inf hi hj) (g.transition i j) * resO (le_inf hj hk) (g.transition j k)) *
          (resO (le_inf hi hj) (h.transition i j) * resO (le_inf hj hk) (h.transition j k)) := by ring
      _ = _ := by rw [g.composition i j k W hi hj hk, h.composition i j k W hi hj hk]

end ArithCoh.RelativeCanonical
