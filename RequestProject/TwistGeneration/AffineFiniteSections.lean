module

public import RequestProject.TwistGeneration.LocalFinitePresentation
public import RequestProject.ClosedImmersion.AffineOpenSectionsCore
public import Mathlib.RingTheory.Localization.Finiteness
public import RequestProject.ClosedImmersion.SectionModuleComparison
public import RequestProject.TwistGeneration.AffineFiniteSectionsCore

/-! Finite actual affine section modules from Mathlib's sheaf finite-presentation predicate. -/
@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000
set_option maxHeartbeats 400000
universe u
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace PrimeSpectrum

local instance (X : Scheme.{u}) :
    HasWeakSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

namespace ArithCoh.TwistGeneration

variable {R : CommRingCat.{u}}

end ArithCoh.TwistGeneration
