module
public import RequestProject.RelativeCanonical.ConormalSheaf
public import RequestProject.RelativeCanonical.OriginalRelativeConormalFramesCore
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits

/-! The sections of the actual kernel ideal sheaf are the kernel ideal of the
actual structure-sheaf map. The comparison is induced by preservation of kernels. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace ArithCoh.RelativeCanonical
universe u
variable {X Y : Scheme.{u}} (i : X ⟶ Y)

end ArithCoh.RelativeCanonical
