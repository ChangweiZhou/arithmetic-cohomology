module

public import RequestProject.Mumford.OriginalS6CanonicalTensorFraction
public import RequestProject.Mumford.FiniteNormPositiveCoordinateConjugacy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Whole-map K-coordinate normal form for a genuine positive finite norm

This theorem is an ORIGINAL-IDEAL-ready local theorem, not a
replacement Mumford determinant dictionary. Its inputs are literal
R-submodules I_T,I_P,I_B of the SAME field K, ACTUAL free rank-one
R-frames eT,eP,eB of those submodules, and a genuine R-linear
equivalence F : I_T tensor Dual(I_P) ~= I_P tensor Dual(I_B).

Only the GEOMETRIC normalized generator identity is required:
  F (positiveFrameTensor eT eP) = positiveFrameTensor eP eB.
For EVERY element z of the entire original source, it proves
  eval_target (F z) = (deltaP^2/(deltaT*deltaB)) * eval_source z,
where deltaT/P/B are the images in K of the original integral
frame generators. This uses the genuine free-cyclic tensor-dual
generator extensionality, NOT a supplied full norm comparison.

The original Cartier instantiation must now prove that its
originalS6HeightOnePositiveNormOnQuotients sends the REAL
original fixed-ideal frame generator to the target generator,
using its existing G1.8 principal conjugacy theorem. That
remains an explicit separate comparison, not an assumption
that is silently called a Mumford theorem.

SOURCE CANDIDATE ONLY; no Lean/Lake/Actions/axiom check.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct
open ArithCoh.Mumford.FiniteNormSquare

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {R : Type*} [CommRing R]
  {K : Type*} [Field K] [Algebra R K]

/-- Multiplication by a specified K-scalar, with the ACTUAL
R-algebra module structure on the unchanged generic field K. -/
noncomputable def originalKScalarMul (c : K) : K →ₗ[R] K where
  toFun := fun x => c * x
  map_add' := by intro x y; ring
  map_smul' := by
    intro r x
    change c * (r • x) = r • (c * x)
    simp only [Algebra.smul_def]
    ring

/-- The canonical tensor/dual-coordinate of the TRUE normalized
free rank-one frame tensor is the ratio of the two frame vectors'
literal embedded K-values. The dual factor is contravariant. -/
theorem originalTensorDualFraction_positiveFrameTensor
    (I J : Submodule R K)
    (eI : I ≃ₗ[R] R) (eJ : J ≃ₗ[R] R) :
    originalTensorDualFraction I J (eJ.symm 1)
      (positiveFrameTensor eI eJ) =
        (eI.symm 1 : K) / (eJ.symm 1 : K) := by
  have hdual : (eJ.dualMap (LinearMap.id : Module.Dual R R))
      (eJ.symm 1) = 1 := by
    simp only [LinearEquiv.dualMap_apply, LinearMap.id_apply,
      LinearEquiv.apply_symm_apply]
  change originalTensorDualFraction I J (eJ.symm 1)
      ((eI.symm 1) ⊗ₜ[R]
        (eJ.dualMap (LinearMap.id : Module.Dual R R))) =
      (eI.symm 1 : K) / (eJ.symm 1 : K)
  exact originalTensorDualFraction_normalized_tmul
    I J (eJ.symm 1) (eI.symm 1)
    (eJ.dualMap (LinearMap.id : Module.Dual R R)) hdual

/-- A genuine map F satisfying the actual geometric normalized
positive-norm generator identity has the EXACT K-coordinate
ratio on ALL pure and non-pure original integral tensors.
No conclusion-shaped full-map naturality hypothesis occurs.

This is the local comparison square required before using the
already proved rho_v(a)=rho_v(b) to identify original S6 norms. -/
theorem originalPositiveNorm_whole_KCoordinate_of_generator
    (IT IP IB : Submodule R K)
    (eT : IT ≃ₗ[R] R) (eP : IP ≃ₗ[R] R)
    (eB : IB ≃ₗ[R] R)
    (hT : (eT.symm 1 : K) ≠ 0)
    (hP : (eP.symm 1 : K) ≠ 0)
    (hB : (eB.symm 1 : K) ≠ 0)
    (F : (IT ⊗[R] Module.Dual R IP) ≃ₗ[R]
      (IP ⊗[R] Module.Dual R IB))
    (hgen : F (positiveFrameTensor eT eP) =
      positiveFrameTensor eP eB)
    (z : IT ⊗[R] Module.Dual R IP) :
    originalTensorDualFraction IP IB (eB.symm 1) (F z) =
      ((eP.symm 1 : K)^2 /
        ((eT.symm 1 : K) * (eB.symm 1 : K))) *
          originalTensorDualFraction IT IP (eP.symm 1) z := by
  let rho : K := (eP.symm 1 : K)^2 /
    ((eT.symm 1 : K) * (eB.symm 1 : K))
  let src := positiveSourceCoordinates eT eP
  let tgt := positiveTargetCoordinates eP eB
  let funLeft : (R ⊗[R] Module.Dual R R) →ₗ[R] K :=
    ((originalTensorDualFraction IP IB (eB.symm 1)).comp F.toLinearMap).comp
      src.symm.toLinearMap
  let funRight : (R ⊗[R] Module.Dual R R) →ₗ[R] K :=
    (originalKScalarMul (R := R) rho).comp
      ((originalTensorDualFraction IT IP (eP.symm 1)).comp
        src.symm.toLinearMap)
  have hratio :
      rho * ((eT.symm 1 : K) / (eP.symm 1 : K)) =
        (eP.symm 1 : K) / (eB.symm 1 : K) := by
    dsimp [rho]
    field_simp [hT, hP, hB]
    ring
  have hsource := originalTensorDualFraction_positiveFrameTensor
    IT IP eT eP
  have htarget := originalTensorDualFraction_positiveFrameTensor
    IP IB eP eB
  have hpre :
      src.symm ((1 : R) ⊗ₜ[R]
        (LinearMap.id : Module.Dual R R)) =
          positiveFrameTensor eT eP := by
    apply src.injective
    have hs := positiveSourceCoordinates_frame eT eP
    simpa only [LinearEquiv.apply_symm_apply] using hs.symm
  have hmain :
      funLeft ((1 : R) ⊗ₜ[R]
        (LinearMap.id : Module.Dual R R)) =
        funRight ((1 : R) ⊗ₜ[R]
          (LinearMap.id : Module.Dual R R)) := by
    change originalTensorDualFraction IP IB (eB.symm 1)
        (F (src.symm ((1 : R) ⊗ₜ[R]
          (LinearMap.id : Module.Dual R R)))) =
      rho * originalTensorDualFraction IT IP (eP.symm 1)
        (src.symm ((1 : R) ⊗ₜ[R]
          (LinearMap.id : Module.Dual R R)))
    rw [hpre, hgen, htarget, hsource]
    exact hratio.symm
  have hwhole := tensorDualSelf_linearMap_ext funLeft funRight hmain
  have h := LinearMap.congr_fun hwhole (src z)
  change originalTensorDualFraction IP IB (eB.symm 1)
    (F (src.symm (src z))) =
      rho * originalTensorDualFraction IT IP (eP.symm 1)
        (src.symm (src z)) at h
  simpa only [LinearEquiv.symm_apply_apply, rho] using h

end ArithCoh.Mumford.OriginalS6Divisor
