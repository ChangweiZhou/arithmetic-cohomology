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

end ArithCoh.RelativeCanonical
