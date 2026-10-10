module
public import RequestProject.RelativeCanonical.HypersurfaceConormal
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.Algebra.Module.FinitePresentation

/-! Actual exterior determinant and dual determinant of a regular hypersurface's
conormal module. The distinguished generator is the class of the actual equation.
This fixes the dual convention locally without assuming a global adjunction line. -/
@[expose] public section
noncomputable section
namespace ArithCoh.RelativeCanonical
variable {B : Type*} [CommRing B] (f : B)
  (hf : ∀ a b : B, a * f = b * f → a = b)

/-- The determinant of the rank-one conormal module is its first exterior power. -/
abbrev hypersurfaceConormalDet :=
  ⋀[B ⧸ hypersurfaceIdeal f]^1 (hypersurfaceIdeal f).Cotangent

def hypersurfaceConormalDetEquiv :
    hypersurfaceConormalDet f ≃ₗ[B ⧸ hypersurfaceIdeal f] (B ⧸ hypersurfaceIdeal f) :=
  (exteriorPower.oneEquiv _ _).trans (hypersurfaceConormalEquiv f hf).symm

/-- The dual determinant is normalized by evaluation on the equation generator. -/
def hypersurfaceNormalDetEquiv :
    Module.Dual (B ⧸ hypersurfaceIdeal f) (hypersurfaceConormalDet f)
      ≃ₗ[B ⧸ hypersurfaceIdeal f] (B ⧸ hypersurfaceIdeal f) :=
  (hypersurfaceConormalDetEquiv f hf).symm.dualMap.trans
    (LinearMap.ringLmapEquivSelf _ _ _)

include hf in
theorem hypersurfaceConormal_free :
    Module.Free (B ⧸ hypersurfaceIdeal f) (hypersurfaceIdeal f).Cotangent :=
  Module.Free.of_equiv (hypersurfaceConormalEquiv f hf)

include hf in
theorem hypersurfaceConormal_finite :
    Module.Finite (B ⧸ hypersurfaceIdeal f) (hypersurfaceIdeal f).Cotangent :=
  Module.Finite.of_surjective (hypersurfaceConormalEquiv f hf).toLinearMap
    (hypersurfaceConormalEquiv f hf).surjective

end ArithCoh.RelativeCanonical
