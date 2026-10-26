module

public import RequestProject.ClosedImmersion.AffineLineBundle
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import RequestProject.ClosedImmersion.LineChartModulesCore

/-! Actual affine chart modules for the direct image of an invertible sheaf.
The module is formed from the canonical Spec chart of the affine inverse image,
then restricted along the actual map on structure-sheaf sections. -/

@[expose] public section
set_option synthInstance.maxHeartbeats 5000
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace ArithCoh.ClosedImmersion
open ArithCoh.Curves
variable {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
  (L : X.Modules) (U : Y.Opens) (hU : IsAffineOpen U)

variable [X.IsSeparated] {𝔘 : FiniteAffineCover X}

end ArithCoh.ClosedImmersion
