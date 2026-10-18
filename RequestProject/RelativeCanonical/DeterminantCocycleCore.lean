module
public import RequestProject.RelativeCanonical.RankFrameTransitionsCore
public import RequestProject.ProjectiveTwists.FiniteChartGluing

/-! Genuine determinant and inverse-determinant transition cocycles of a finite
locally free module sheaf. The cocycle equations follow from actual frame changes. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace ArithCoh.RelativeCanonical
open ArithCoh.Geom
variable {X : Scheme.{0}} {F : X.Modules} {n : ℕ} {ι : Type}
  (U : ι → X.Opens) (A : ∀ i, ModuleRankFrameOn F (U i) n)

lemma frameTransitionDet_res (i j : ι) (W W' : X.Opens)
    (hi : W ≤ U i) (hj : W ≤ U j) (h : W' ≤ W) :
    resO h (frameTransitionMatrix U A i j W hi hj).det =
      (frameTransitionMatrix U A i j W' (h.trans hi) (h.trans hj)).det := by
  rw [RingHom.map_det]
  congr 1
  exact frameTransitionMatrix_res U A i j W W' hi hj h

/-- The determinant transition functions of the actual module-sheaf frames. -/
def determinantCocycle : ChartCocycle U where
  transition i j := (frameTransitionMatrix U A i j (U i ⊓ U j) inf_le_left inf_le_right).det
  identity i W h := by
    rw [frameTransitionDet_res, frameTransitionMatrix_id, Matrix.det_one]
  composition i j k W hi hj hk := by
    rw [frameTransitionDet_res, frameTransitionDet_res, frameTransitionDet_res,
      ← Matrix.det_mul, frameTransitionMatrix_comp]

/-- The dual determinant has the inverse transition, not the original transition. -/
def normalDeterminantCocycle : ChartCocycle U where
  transition i j := (frameTransitionMatrix U A j i (U i ⊓ U j) inf_le_right inf_le_left).det
  identity i W h := by
    rw [frameTransitionDet_res, frameTransitionMatrix_id, Matrix.det_one]
  composition i j k W hi hj hk := by
    rw [frameTransitionDet_res, frameTransitionDet_res, frameTransitionDet_res,
      mul_comm, ← Matrix.det_mul, frameTransitionMatrix_comp]

/-- The determinant and normal determinant transitions are mutual inverses. -/
theorem determinant_normal_transition (i j : ι) :
    (determinantCocycle U A).transition i j *
      (normalDeterminantCocycle U A).transition i j = 1 := by
  change (frameTransitionMatrix U A i j (U i ⊓ U j) _ _).det *
    (frameTransitionMatrix U A j i (U i ⊓ U j) _ _).det = 1
  rw [← Matrix.det_mul, frameTransitionMatrix_comp, frameTransitionMatrix_id, Matrix.det_one]

/-- Actual global determinant line assembled from actual determinant transitions. -/
def determinantLine : X.Modules := chartModule U (determinantCocycle U A)

/-- Actual inverse-determinant line with the dual transition convention. -/
def normalDeterminantLine : X.Modules := chartModule U (normalDeterminantCocycle U A)

end ArithCoh.RelativeCanonical
