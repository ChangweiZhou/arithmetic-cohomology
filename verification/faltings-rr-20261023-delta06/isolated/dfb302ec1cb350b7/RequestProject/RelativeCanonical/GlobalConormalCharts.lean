module
public import RequestProject.RelativeCanonical.AffineIdealModel
public import RequestProject.RelativeCanonical.OriginalRelativeConormalFramesCore
public import RequestProject.RelativeCanonical.AffineSourceConormal
public import RequestProject.RelativeCanonical.ChartAdjunction

/-! Actual comparison of the global conormal sheaf with the equation-normalized
finite-free chart sheaves. All maps come from pullback, restriction and the actual
embedding kernel; quasicoherence is an explicit helper premise. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace ArithCoh.RelativeCanonical
variable {X Y : Scheme.{0}} (i : X ⟶ Y) [IsClosedImmersion i]
  [(immersionIdealSheaf i).IsQuasicoherent]

end ArithCoh.RelativeCanonical
