module

public import RequestProject.ClosedImmersion.FinitePresentation
public import RequestProject.ClosedImmersion.OpenRestriction
public import RequestProject.Curves.FiniteAffineCover
public import RequestProject.ClosedImmersion.LineBundleCoherenceCore

/-! Finite-presentation and quasicoherence from actual local frames.
No affine-section or cohomology-finiteness conclusion is assumed. -/

@[expose] public section
set_option synthInstance.maxHeartbeats 5000
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace

local instance (X : Scheme.{u}) :
    HasWeakSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

local instance (X : Scheme.{u}) (V : X.Opens) :
    HasWeakSheafify ((_root_.Opens.grothendieckTopology X).over V) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

local instance (X : Scheme.{u}) (V : X.Opens) :
    ((_root_.Opens.grothendieckTopology X).over V).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  inferInstance


namespace ArithCoh.Curves.ModuleTrivialOn
variable {X : Scheme.{u}} {L : X.Modules} {U : X.Opens}

end ArithCoh.Curves.ModuleTrivialOn

namespace ArithCoh.Curves.FiniteAffineCover
variable {X : Scheme.{u}}

variable [X.IsSeparated]

end ArithCoh.Curves.FiniteAffineCover

namespace ArithCoh.ClosedImmersion
open ArithCoh.Curves
variable {X : Scheme.{u}} {L : X.Modules} {𝔘 : FiniteAffineCover X}

instance (A : LineBundleAtlas L 𝔘) : (lineBundleQuasicoherentData A).IsFinitePresentation where
  isFinite_presentation i := by
    dsimp [lineBundleQuasicoherentData]
    infer_instance

end ArithCoh.ClosedImmersion
