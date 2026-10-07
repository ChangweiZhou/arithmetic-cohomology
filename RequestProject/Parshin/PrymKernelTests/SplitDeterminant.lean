import RequestProject.Parshin.PrymG3Iteration.Projectivity
import RequestProject.RelativeCanonical.ExteriorFrameTransition
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Associator

set_option autoImplicit false
noncomputable section
open scoped TensorProduct

namespace ArithCoh.Parshin.PrymKernelTests

/-!
An actual map splits over its projective image. For each section we construct
the kernel--image decomposition, and calculate the change of section as an
upper unitriangular shear. On finite free local frames this produces genuine
top-exterior coordinates independent of the lifts of the image frame.
No global basis or Hermitian/arithmetic determinant comparison is assumed.
-/

variable {R E F : Type*} [CommRing R]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
  (M : E →ₗ[R] F)

theorem section_image (s : LinearMap.range M →ₗ[R] E)
    (hs : M.rangeRestrict.comp s = LinearMap.id) (i : LinearMap.range M) :
    M (s i) = i.val :=
  congrArg Subtype.val (LinearMap.congr_fun hs i)

/-- Difference of two actual lifts, valued in the actual kernel. -/
def sectionDifference (s u : LinearMap.range M →ₗ[R] E)
    (hs : M.rangeRestrict.comp s = LinearMap.id)
    (hu : M.rangeRestrict.comp u = LinearMap.id) :
    LinearMap.range M →ₗ[R] LinearMap.ker M where
  toFun i := ⟨s i - u i, by
    rw [LinearMap.mem_ker, map_sub, section_image M s hs,
      section_image M u hu, sub_self]⟩
  map_add' i j := by apply Subtype.ext; simp; abel
  map_smul' r i := by apply Subtype.ext; simp [smul_sub]

/-- The actual split exact sequence gives a linear equivalence; the image
is the unsaturated range of M rather than the full target. -/
def kernelImageEquiv (s : LinearMap.range M →ₗ[R] E)
    (hs : M.rangeRestrict.comp s = LinearMap.id) :
    (LinearMap.ker M × LinearMap.range M) ≃ₗ[R] E where
  toFun p := p.1.val + s p.2
  invFun e := (⟨e - s (M.rangeRestrict e), by
    rw [LinearMap.mem_ker, map_sub, section_image M s hs]
    exact sub_self (M e)⟩, M.rangeRestrict e)
  left_inv p := by
    have hi : M.rangeRestrict (p.1.val + s p.2) = p.2 := by
      apply Subtype.ext
      change M (p.1.val + s p.2) = p.2.val
      rw [map_add, section_image M s hs, p.1.property, zero_add]
    apply Prod.ext
    · apply Subtype.ext
      simp only [hi]
      abel
    · exact hi
  right_inv e := by simp only [sub_add_cancel]
  map_add' p q := by simp; abel
  map_smul' r p := by simp [smul_add]

@[simp] theorem kernelImageEquiv_apply (s : LinearMap.range M →ₗ[R] E)
    (hs : M.rangeRestrict.comp s = LinearMap.id)
    (p : LinearMap.ker M × LinearMap.range M) :
    kernelImageEquiv M s hs p = p.1.val + s p.2 := rfl

@[simp] theorem kernelImageEquiv_symm_snd (s : LinearMap.range M →ₗ[R] E)
    (hs : M.rangeRestrict.comp s = LinearMap.id) (e : E) :
    ((kernelImageEquiv M s hs).symm e).2 = M.rangeRestrict e := rfl

/-- A section is obtained from projectivity, rather than assumed. -/
theorem exists_kernelImageEquiv [IsDedekindDomain R] [Module.Finite R E]
    [Module.IsTorsionFree R E] [Module.IsTorsionFree R F] :
    Nonempty ((LinearMap.ker M × LinearMap.range M) ≃ₗ[R] E) := by
  obtain ⟨s, hs⟩ := PrymG3Iteration.image_surjection_splits M
  exact ⟨kernelImageEquiv M s hs⟩

/-- Change of lift is a shear, with the actual kernel-valued difference. -/
def sectionShear (s u : LinearMap.range M →ₗ[R] E)
    (hs : M.rangeRestrict.comp s = LinearMap.id)
    (hu : M.rangeRestrict.comp u = LinearMap.id) :
    (LinearMap.ker M × LinearMap.range M) ≃ₗ[R]
      (LinearMap.ker M × LinearMap.range M) where
  toFun p := (p.1 + sectionDifference M s u hs hu p.2, p.2)
  invFun p := (p.1 - sectionDifference M s u hs hu p.2, p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := by simp; abel
  map_smul' r p := by simp [smul_add]

theorem kernelImageEquiv_change_section
    (s u : LinearMap.range M →ₗ[R] E)
    (hs : M.rangeRestrict.comp s = LinearMap.id)
    (hu : M.rangeRestrict.comp u = LinearMap.id) :
    (kernelImageEquiv M s hs).trans (kernelImageEquiv M u hu).symm =
      sectionShear M s u hs hu := by
  apply LinearEquiv.ext
  intro p
  apply Prod.ext
  · apply Subtype.ext
    change p.1.val + s p.2 - u (M.rangeRestrict (p.1.val + s p.2)) = _
    have hi : M.rangeRestrict (p.1.val + s p.2) = p.2 := by
      apply Subtype.ext
      change M (p.1.val + s p.2) = p.2.val
      rw [map_add, p.1.property, section_image M s hs, zero_add]
    rw [hi]
    change p.1.val + s p.2 - u p.2 = p.1.val + (s p.2 - u p.2)
    abel
  · apply Subtype.ext
    change M (p.1.val + s p.2) = p.2.val
    rw [map_add, p.1.property, section_image M s hs, zero_add]

section Frames
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (bK : Module.Basis ι R (LinearMap.ker M))
  (bI : Module.Basis κ R (LinearMap.range M))

/-- The matrix calculation uses the genuine product basis and the genuine
kernel-valued section difference. -/
theorem sectionShear_toMatrix
    (s u : LinearMap.range M →ₗ[R] E)
    (hs : M.rangeRestrict.comp s = LinearMap.id)
    (hu : M.rangeRestrict.comp u = LinearMap.id) :
    LinearMap.toMatrix (bK.prod bI) (bK.prod bI)
      (sectionShear M s u hs hu).toLinearMap =
      Matrix.fromBlocks 1 (LinearMap.toMatrix bI bK (sectionDifference M s u hs hu)) 0 1 := by
  ext i j
  cases i <;> cases j <;>
    simp [LinearMap.toMatrix_apply, sectionShear, Module.Basis.prod_apply,
      Matrix.one_apply, Finsupp.single_apply, eq_comm]

/-- Lift changes have determinant one over any commutative ring. -/
theorem sectionShear_determinant
    (s u : LinearMap.range M →ₗ[R] E)
    (hs : M.rangeRestrict.comp s = LinearMap.id)
    (hu : M.rangeRestrict.comp u = LinearMap.id) :
    (LinearMap.toMatrix (bK.prod bI) (bK.prod bI)
      (sectionShear M s u hs hu).toLinearMap).det = 1 := by
  rw [sectionShear_toMatrix]
  simp

end Frames

section Exterior
variable {k r : ℕ}
  (bK : Module.Basis (Fin k) R (LinearMap.ker M))
  (bI : Module.Basis (Fin r) R (LinearMap.range M))

/-- Kernel vectors precede image vectors in the actual product frame. -/
def kernelImageProductFrame :
    Module.Basis (Fin (k+r)) R (LinearMap.ker M × LinearMap.range M) :=
  (bK.prod bI).reindex finSumFinEquiv

theorem sectionShear_framed_toMatrix
    (s u : LinearMap.range M →ₗ[R] E)
    (hs : M.rangeRestrict.comp s = LinearMap.id)
    (hu : M.rangeRestrict.comp u = LinearMap.id) :
    LinearMap.toMatrix (kernelImageProductFrame M bK bI)
      (kernelImageProductFrame M bK bI) (sectionShear M s u hs hu).toLinearMap =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (LinearMap.toMatrix (bK.prod bI) (bK.prod bI)
          (sectionShear M s u hs hu).toLinearMap) := by
  ext i j
  simp only [LinearMap.toMatrix_apply, kernelImageProductFrame,
    Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, LinearMap.toMatrix_apply]

theorem sectionShear_framed_determinant
    (s u : LinearMap.range M →ₗ[R] E)
    (hs : M.rangeRestrict.comp s = LinearMap.id)
    (hu : M.rangeRestrict.comp u = LinearMap.id) :
    (LinearMap.toMatrix (kernelImageProductFrame M bK bI)
      (kernelImageProductFrame M bK bI) (sectionShear M s u hs hu).toLinearMap).det = 1 := by
  rw [sectionShear_framed_toMatrix, Matrix.det_reindex_self]
  exact sectionShear_determinant M bK bI s u hs hu

include bK bI in
/-- The shear acts as the identity on the genuine top exterior power. -/
theorem sectionShear_topExterior_identity
    (s u : LinearMap.range M →ₗ[R] E)
    (hs : M.rangeRestrict.comp s = LinearMap.id)
    (hu : M.rangeRestrict.comp u = LinearMap.id) :
    exteriorPower.map (k+r) (sectionShear M s u hs hu).toLinearMap = LinearMap.id := by
  apply LinearMap.ext
  intro v
  apply (ArithCoh.RelativeCanonical.determinantFrame
    (kernelImageProductFrame M bK bI)).injective
  rw [ArithCoh.RelativeCanonical.determinantFrame_map,
    sectionShear_framed_determinant M bK bI, one_mul]
  rfl

include bK bI in
/-- The actual maps on top exterior powers are independent of the section.
This is an equality of maps on all exterior vectors, not merely one chosen
determinant generator. -/
theorem kernelImage_topExterior_independent
    (s u : LinearMap.range M →ₗ[R] E)
    (hs : M.rangeRestrict.comp s = LinearMap.id)
    (hu : M.rangeRestrict.comp u = LinearMap.id) :
    exteriorPower.map (k+r) (kernelImageEquiv M s hs).toLinearMap =
      exteriorPower.map (k+r) (kernelImageEquiv M u hu).toLinearMap := by
  have hsplit : (kernelImageEquiv M u hu).toLinearMap.comp
      (sectionShear M s u hs hu).toLinearMap =
        (kernelImageEquiv M s hs).toLinearMap := by
    apply LinearMap.ext
    intro p
    change (p.1.val + (s p.2 - u p.2)) + u p.2 = p.1.val + s p.2
    abel
  rw [← hsplit, exteriorPower.map_comp,
    sectionShear_topExterior_identity M bK bI, LinearMap.comp_id]

end Exterior

section DeterminantComparison
open ArithCoh.RelativeCanonical
variable {k r : ℕ}
  (bK : Module.Basis (Fin k) R (LinearMap.ker M))
  (bI : Module.Basis (Fin r) R (LinearMap.range M))

/-- A genuine source basis constructed from a kernel basis and actual lifts
of an image basis. Global projectivity is not replaced by global freeness. -/
def kernelImageSplitFrame (s : LinearMap.range M →ₗ[R] E)
    (hs : M.rangeRestrict.comp s = LinearMap.id) : Module.Basis (Fin (k+r)) R E :=
  (kernelImageProductFrame M bK bI).map (kernelImageEquiv M s hs)

theorem kernelImageSplitFrame_section_matrix
    (s u : LinearMap.range M →ₗ[R] E)
    (hs : M.rangeRestrict.comp s = LinearMap.id)
    (hu : M.rangeRestrict.comp u = LinearMap.id) :
    (kernelImageSplitFrame M bK bI s hs).toMatrix
        (kernelImageSplitFrame M bK bI u hu) =
      LinearMap.toMatrix (kernelImageProductFrame M bK bI)
        (kernelImageProductFrame M bK bI) (sectionShear M u s hu hs).toLinearMap := by
  ext i j
  rw [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply]
  change (kernelImageProductFrame M bK bI).repr
      ((kernelImageEquiv M s hs).symm
        (kernelImageEquiv M u hu (kernelImageProductFrame M bK bI j))) i = _
  exact congrArg (fun p => (kernelImageProductFrame M bK bI).repr p i)
    (DFunLike.congr_fun (kernelImageEquiv_change_section M u s hu hs)
      (kernelImageProductFrame M bK bI j))

/-- Source determinant coordinates do not depend on the lifts. -/
theorem kernelImageSplitFrame_independent
    (s u : LinearMap.range M →ₗ[R] E)
    (hs : M.rangeRestrict.comp s = LinearMap.id)
    (hu : M.rangeRestrict.comp u = LinearMap.id) (v : ⋀[R]^(k+r) E) :
    determinantFrame (kernelImageSplitFrame M bK bI s hs) v =
      determinantFrame (kernelImageSplitFrame M bK bI u hu) v := by
  rw [determinantFrame_change_basis, kernelImageSplitFrame_section_matrix,
    sectionShear_framed_determinant M bK bI, one_mul]

theorem kernelImageProductFrame_transition_matrix
    (cK : Module.Basis (Fin k) R (LinearMap.ker M))
    (cI : Module.Basis (Fin r) R (LinearMap.range M)) :
    (kernelImageProductFrame M bK bI).toMatrix (kernelImageProductFrame M cK cI) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (bK.toMatrix cK) 0 0 (bI.toMatrix cI)) := by
  have hprod : (bK.prod bI).toMatrix (cK.prod cI) =
      Matrix.fromBlocks (bK.toMatrix cK) 0 0 (bI.toMatrix cI) := by
    ext i j
    cases i <;> cases j <;>
      simp [Module.Basis.toMatrix_apply, Module.Basis.prod_apply]
  rw [← hprod]
  ext i j
  simp only [Module.Basis.toMatrix_apply, kernelImageProductFrame,
    Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply]

theorem kernelImageProductFrame_transition_determinant
    (cK : Module.Basis (Fin k) R (LinearMap.ker M))
    (cI : Module.Basis (Fin r) R (LinearMap.range M)) :
    ((kernelImageProductFrame M bK bI).toMatrix
      (kernelImageProductFrame M cK cI)).det =
        (bK.toMatrix cK).det * (bI.toMatrix cI).det := by
  rw [kernelImageProductFrame_transition_matrix, Matrix.det_reindex_self,
    Matrix.det_fromBlocks_zero₂₁]

/-- All source-frame transition factors are the product of the kernel and
image factors; lift choices do not contribute a factor. -/
theorem kernelImageSplitFrame_transition_determinant
    (cK : Module.Basis (Fin k) R (LinearMap.ker M))
    (cI : Module.Basis (Fin r) R (LinearMap.range M))
    (s u : LinearMap.range M →ₗ[R] E)
    (hs : M.rangeRestrict.comp s = LinearMap.id)
    (hu : M.rangeRestrict.comp u = LinearMap.id) :
    ((kernelImageSplitFrame M bK bI s hs).toMatrix
      (kernelImageSplitFrame M cK cI u hu)).det =
        (bK.toMatrix cK).det * (bI.toMatrix cI).det := by
  have hsame : (kernelImageSplitFrame M bK bI u hu).toMatrix
      (kernelImageSplitFrame M cK cI u hu) =
        (kernelImageProductFrame M bK bI).toMatrix
          (kernelImageProductFrame M cK cI) := by
    ext i j
    change (kernelImageProductFrame M bK bI).repr
      ((kernelImageEquiv M u hu).symm
        (kernelImageEquiv M u hu (kernelImageProductFrame M cK cI j))) i = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  rw [← Module.Basis.toMatrix_mul_toMatrix
      (kernelImageSplitFrame M bK bI s hs)
      (kernelImageSplitFrame M bK bI u hu)
      (kernelImageSplitFrame M cK cI u hu), Matrix.det_mul,
    kernelImageSplitFrame_section_matrix, sectionShear_framed_determinant M bK bI,
    hsame, one_mul, kernelImageProductFrame_transition_determinant]

theorem kernelImageSplitFrame_transition
    (cK : Module.Basis (Fin k) R (LinearMap.ker M))
    (cI : Module.Basis (Fin r) R (LinearMap.range M))
    (s u : LinearMap.range M →ₗ[R] E)
    (hs : M.rangeRestrict.comp s = LinearMap.id)
    (hu : M.rangeRestrict.comp u = LinearMap.id) (v : ⋀[R]^(k+r) E) :
    determinantFrame (kernelImageSplitFrame M bK bI s hs) v =
      ((bK.toMatrix cK).det * (bI.toMatrix cI).det) *
        determinantFrame (kernelImageSplitFrame M cK cI u hu) v := by
  rw [determinantFrame_change_basis, kernelImageSplitFrame_transition_determinant]

/-- Actual top exterior lines, not assigned determinant fields. This local
comparison sends the kernel determinant tensor the image determinant to the
source determinant, in kernel-first orientation. -/
def splitDeterminantEquiv (s : LinearMap.range M →ₗ[R] E)
    (hs : M.rangeRestrict.comp s = LinearMap.id) :
    ((⋀[R]^k (LinearMap.ker M)) ⊗[R] (⋀[R]^r (LinearMap.range M))) ≃ₗ[R]
      (⋀[R]^(k+r) E) :=
  ((TensorProduct.congr (determinantFrame bK) (determinantFrame bI)).trans
    (TensorProduct.lid R R)).trans
      (determinantFrame (kernelImageSplitFrame M bK bI s hs)).symm

/-- Exact coordinates of the genuine tensor comparison on pure tensors. -/
theorem splitDeterminantEquiv_coordinates
    (s : LinearMap.range M →ₗ[R] E)
    (hs : M.rangeRestrict.comp s = LinearMap.id)
    (v : ⋀[R]^k (LinearMap.ker M)) (w : ⋀[R]^r (LinearMap.range M)) :
    determinantFrame (kernelImageSplitFrame M bK bI s hs)
      (splitDeterminantEquiv M bK bI s hs (v ⊗ₜ[R] w)) =
        determinantFrame bK v * determinantFrame bI w := by
  simp [splitDeterminantEquiv, smul_eq_mul]

/-- The comparison maps themselves agree after arbitrary changes of local
kernel frame, image frame, and section. This is the compatibility needed
for gluing the determinant comparison. -/
theorem splitDeterminantEquiv_independent
    (cK : Module.Basis (Fin k) R (LinearMap.ker M))
    (cI : Module.Basis (Fin r) R (LinearMap.range M))
    (s u : LinearMap.range M →ₗ[R] E)
    (hs : M.rangeRestrict.comp s = LinearMap.id)
    (hu : M.rangeRestrict.comp u = LinearMap.id) :
    splitDeterminantEquiv M bK bI s hs = splitDeterminantEquiv M cK cI u hu := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext'
  intro v w
  apply (determinantFrame (kernelImageSplitFrame M bK bI s hs)).injective
  change determinantFrame (kernelImageSplitFrame M bK bI s hs)
      (splitDeterminantEquiv M bK bI s hs (v ⊗ₜ[R] w)) =
    determinantFrame (kernelImageSplitFrame M bK bI s hs)
      (splitDeterminantEquiv M cK cI u hu (v ⊗ₜ[R] w))
  rw [splitDeterminantEquiv_coordinates,
    kernelImageSplitFrame_transition M bK bI cK cI s u hs hu,
    splitDeterminantEquiv_coordinates,
    determinantFrame_change_basis bK cK v, determinantFrame_change_basis bI cI w]
  ring

/-- Kernel basis wedge followed by lifted image basis wedge is exactly the
image of the tensor generator in the actual exterior modules. -/
theorem splitDeterminantEquiv_generator
    (s : LinearMap.range M →ₗ[R] E)
    (hs : M.rangeRestrict.comp s = LinearMap.id) :
    splitDeterminantEquiv M bK bI s hs
      (exteriorPower.ιMulti R k bK ⊗ₜ[R] exteriorPower.ιMulti R r bI) =
        exteriorPower.ιMulti R (k+r) (kernelImageSplitFrame M bK bI s hs) := by
  apply (determinantFrame (kernelImageSplitFrame M bK bI s hs)).injective
  rw [splitDeterminantEquiv_coordinates, determinantFrame_ιMulti_self,
    determinantFrame_ιMulti_self, determinantFrame_ιMulti_self, one_mul]

end DeterminantComparison

end ArithCoh.Parshin.PrymKernelTests
