module
public import RequestProject.RelativeCanonical.HypersurfaceDeterminant
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Actual affine adjunction sheaves for a regular hypersurface

The local formula uses the dual of the conormal determinant, tensor the
restricted ambient canonical module. It is sheafified by the genuine tilde
functor. The equation-normalized isomorphism is explicit, not a rank comparison.
-/
@[expose] public section
noncomputable section
open scoped TensorProduct
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.RelativeCanonical
variable {B : Type} [CommRing B] (f : B)
  (hf : ∀ a b : B, a * f = b * f → a = b)

/-- The actual local adjunction module: det(I/I²)^∨ tensor the ambient line. -/
def hypersurfaceAdjunctionModule (W : ModuleCat (B ⧸ hypersurfaceIdeal f)) :
    ModuleCat (B ⧸ hypersurfaceIdeal f) :=
  ModuleCat.of _ (Module.Dual (B ⧸ hypersurfaceIdeal f) (hypersurfaceConormalDet f)
    ⊗[B ⧸ hypersurfaceIdeal f] W)

/-- Equation-normalized comparison, using evaluation on the conormal equation class. -/
def hypersurfaceAdjunctionEquiv (W : ModuleCat (B ⧸ hypersurfaceIdeal f)) :
    hypersurfaceAdjunctionModule f W ≃ₗ[B ⧸ hypersurfaceIdeal f] W :=
  (TensorProduct.congr (hypersurfaceNormalDetEquiv f hf) (LinearEquiv.refl _ _)).trans
    (TensorProduct.lid _ _)

/-- The adjunction candidate is an actual module sheaf on the affine hypersurface. -/
def hypersurfaceAdjunctionSheaf (W : ModuleCat (B ⧸ hypersurfaceIdeal f)) :
    (Spec (CommRingCat.of (B ⧸ hypersurfaceIdeal f))).Modules :=
  AlgebraicGeometry.tilde (hypersurfaceAdjunctionModule f W)

/-- Actual sheaf isomorphism induced by the checked local determinant calculation. -/
def hypersurfaceAdjunctionIso (W : ModuleCat (B ⧸ hypersurfaceIdeal f)) :
    hypersurfaceAdjunctionSheaf f W ≅ AlgebraicGeometry.tilde W :=
  (AlgebraicGeometry.tilde.functor _).mapIso (hypersurfaceAdjunctionEquiv f hf W).toModuleIso

end ArithCoh.RelativeCanonical
