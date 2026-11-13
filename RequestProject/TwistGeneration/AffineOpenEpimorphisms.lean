module
public import RequestProject.TwistGeneration.SectionEpimorphisms
public import RequestProject.TwistGeneration.AffineDenominators
public import RequestProject.TwistGeneration.AffineOpenEpimorphismsCore

/-! Genuine affine-open section criteria for module-sheaf epimorphisms. -/
@[expose] public section
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
namespace ArithCoh.TwistGeneration

variable {X : Scheme.{u}} {M N : X.Modules}

end ArithCoh.TwistGeneration
