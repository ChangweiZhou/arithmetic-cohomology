module

public import RequestProject.ProjectiveTwists.FiniteChartGluing

/-! UNCOMPILED exact-body chart gauge linear map prerequisite. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory
open ArithCoh.Geom
namespace ArithCoh.Mumford.OriginalFrameSquare

section GaugeLinearMaps

variable {Y : Scheme.{0}} {ι : Type}
  {V : ι → Y.Opens}
  (g h : ChartCocycle V)
  (v : ∀ i, Γ(Y, V i))
  (hv : ∀ i j,
    h.transition i j * resO inf_le_right (v j) =
      resO inf_le_left (v i) * g.transition i j)

/-- Multiply the i-th coordinate of a TRUE section of the g-chart
module by the actual local coefficient v_i. The defining cocycle
condition is used to PROVE that the new tuple is a true h-section. -/
def chartGaugeLinearMap (W : Y.Opens) :
    ChartSec V g W →ₗ[Γ(Y, W)] ChartSec V h W where
  toFun s := ⟨fun i => resO inf_le_right (v i) * s.1 i, by
    intro i j
    change
      resO (twoChart_le₁ (V i) (V j) W)
        (resO inf_le_right (v i) * s.1 i) =
      resO (twoChart_le₃ (V i) (V j) W) (h.transition i j) *
        resO (twoChart_le₂ (V i) (V j) W)
          (resO inf_le_right (v j) * s.1 j)
    have hvW := congrArg
      (resO (twoChart_le₃ (V i) (V j) W)) (hv i j)
    simp only [map_mul, resO_resO] at hvW
    simp only [map_mul, resO_resO]
    rw [s.compat i j]
    calc
      _ = (resO _ (v i) * resO _ (g.transition i j)) *
            resO _ (s.1 j) := by ring
      _ = (resO _ (h.transition i j) * resO _ (v j)) *
            resO _ (s.1 j) := by rw [← hvW]
      _ = _ := by ring⟩
  map_add' s t := by
    apply ChartSec.ext'
    intro i
    change
      resO inf_le_right (v i) * (s.1 i + t.1 i) =
      resO inf_le_right (v i) * s.1 i +
        resO inf_le_right (v i) * t.1 i
    ring
  map_smul' r s := by
    apply ChartSec.ext'
    intro i
    change
      resO inf_le_right (v i) *
        (resO inf_le_left r * s.1 i) =
      resO inf_le_left r *
        (resO inf_le_right (v i) * s.1 i)
    ring

/-- The new section map has precisely its declared ORIGINAL local
coordinate multiplier. It does not introduce a quotient determinant
scalar or rely on a Picard equality. -/
@[simp] theorem chartGaugeLinearMap_component (W : Y.Opens)
    (s : ChartSec V g W) (i : ι) :
    (chartGaugeLinearMap g h v hv W s).1 i =
      resO inf_le_right (v i) * s.1 i := rfl

end GaugeLinearMaps

end ArithCoh.Mumford.OriginalFrameSquare
