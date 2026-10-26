module
public import RequestProject.RelativeCanonical.ModuleRankFrames
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import RequestProject.RelativeCanonical.RankFrameTransitionsCore

/-! Actual transition matrices and determinant transition functions of local
finite-free sheaf frames. Every restriction law is derived from the given sheaf
frames; no matrix cocycle is postulated. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace ArithCoh.RelativeCanonical
open ArithCoh.Geom
variable {X : Scheme.{0}} {F : X.Modules} {n : ℕ}

variable {ι : Type} (U : ι → X.Opens) (A : ∀ i, ModuleRankFrameOn F (U i) n)

@[simp] theorem frameTransitionMatrix_apply (i j : ι) (W : X.Opens)
    (hi : W ≤ U i) (hj : W ≤ U j) (a b : Fin n) :
    frameTransitionMatrix U A i j W hi hj a b =
      (A i).e W hi (((A j).e W hj).symm (Pi.single b 1)) a :=
  LinearMap.toMatrix'_apply _ _ _

end ArithCoh.RelativeCanonical
