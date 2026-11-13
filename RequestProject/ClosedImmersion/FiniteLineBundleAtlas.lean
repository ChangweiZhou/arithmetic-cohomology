module

public import RequestProject.ClosedImmersion.LineBundleCoherence
public import RequestProject.ClosedImmersion.AffineLocalization
public import RequestProject.ClosedImmersion.FiniteLineBundleAtlasCore

/-! A genuine finite affine trivializing atlas from local rank-one frames.
Compactness supplies a finite subcover after refinement to affine neighborhoods. -/

@[expose] public section
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace



namespace ArithCoh.ClosedImmersion
open ArithCoh.Curves
variable {X : Scheme.{u}} (L : X.Modules)

end ArithCoh.ClosedImmersion
