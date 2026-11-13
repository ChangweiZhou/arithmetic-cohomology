module
public import RequestProject.RelativeCanonical.IdealSections
public import RequestProject.RelativeCanonical.OriginalRelativeConormalFramesCore
public import RequestProject.ClosedImmersion.SectionModuleComparison
public import RequestProject.TwistGeneration.AffineDenominators

/-! The actual global ideal sheaf has the actual embedding kernel as its affine
tilde model. Quasicoherence is an explicit helper premise, discharged separately
for the arithmetic-surface embedding. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace ArithCoh.RelativeCanonical
universe u
variable {X Y : Scheme.{u}} (i : X ⟶ Y)
  [(immersionIdealSheaf i).IsQuasicoherent]

end ArithCoh.RelativeCanonical
