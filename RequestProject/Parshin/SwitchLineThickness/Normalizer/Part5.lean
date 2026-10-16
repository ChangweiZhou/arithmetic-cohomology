import RequestProject.Parshin.SwitchLineThickness.NormalizerData
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.SwitchLineThickness.Model
theorem point_intertwine_35 : ∀ g x, normalPoints 35 (rotationPoints g x)=rotationPoints (conjugate 35 g) (normalPoints 35 x) := by decide +kernel
theorem kernel_intertwine_35 : ∀ g x, normalKernels 35 (rotationKernels g x)=rotationKernels (conjugate 35 g) (normalKernels 35 x) := by decide +kernel
theorem point_conjugacy_35 : ∀ g, pointNormalizer 35*pointRotation g*(pointNormalizer 35)⁻¹=pointRotation (conjugate 35 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 35 (rotationPoints g (normalInversePoints 35 x))=rotationPoints (conjugate 35 g) x
  simpa only [normal_point_right] using point_intertwine_35 g (normalInversePoints 35 x)
theorem kernel_conjugacy_35 : ∀ g, kernelNormalizer 35*kernelRotation g*(kernelNormalizer 35)⁻¹=kernelRotation (conjugate 35 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 35 (rotationKernels g (normalInverseKernels 35 x))=rotationKernels (conjugate 35 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_35 g (normalInverseKernels 35 x)
theorem split_conjugacy_35 : ∀ g j, split g j=split (conjugate 35 g) (normalKernels 35 j) := by decide +kernel
theorem infinity_intertwine_35 : ∀ x, normalPoints 35 (infinityPoints x)=infinityPoints (normalPoints 35 x) := by decide +kernel
theorem infinity_conjugacy_35 : pointNormalizer 35*infinity*(pointNormalizer 35)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 35 (infinityPoints (normalInversePoints 35 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_35 (normalInversePoints 35 x)
theorem point_intertwine_36 : ∀ g x, normalPoints 36 (rotationPoints g x)=rotationPoints (conjugate 36 g) (normalPoints 36 x) := by decide +kernel
theorem kernel_intertwine_36 : ∀ g x, normalKernels 36 (rotationKernels g x)=rotationKernels (conjugate 36 g) (normalKernels 36 x) := by decide +kernel
theorem point_conjugacy_36 : ∀ g, pointNormalizer 36*pointRotation g*(pointNormalizer 36)⁻¹=pointRotation (conjugate 36 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 36 (rotationPoints g (normalInversePoints 36 x))=rotationPoints (conjugate 36 g) x
  simpa only [normal_point_right] using point_intertwine_36 g (normalInversePoints 36 x)
theorem kernel_conjugacy_36 : ∀ g, kernelNormalizer 36*kernelRotation g*(kernelNormalizer 36)⁻¹=kernelRotation (conjugate 36 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 36 (rotationKernels g (normalInverseKernels 36 x))=rotationKernels (conjugate 36 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_36 g (normalInverseKernels 36 x)
theorem split_conjugacy_36 : ∀ g j, split g j=split (conjugate 36 g) (normalKernels 36 j) := by decide +kernel
theorem infinity_intertwine_36 : ∀ x, normalPoints 36 (infinityPoints x)=infinityPoints (normalPoints 36 x) := by decide +kernel
theorem infinity_conjugacy_36 : pointNormalizer 36*infinity*(pointNormalizer 36)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 36 (infinityPoints (normalInversePoints 36 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_36 (normalInversePoints 36 x)
theorem point_intertwine_37 : ∀ g x, normalPoints 37 (rotationPoints g x)=rotationPoints (conjugate 37 g) (normalPoints 37 x) := by decide +kernel
theorem kernel_intertwine_37 : ∀ g x, normalKernels 37 (rotationKernels g x)=rotationKernels (conjugate 37 g) (normalKernels 37 x) := by decide +kernel
theorem point_conjugacy_37 : ∀ g, pointNormalizer 37*pointRotation g*(pointNormalizer 37)⁻¹=pointRotation (conjugate 37 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 37 (rotationPoints g (normalInversePoints 37 x))=rotationPoints (conjugate 37 g) x
  simpa only [normal_point_right] using point_intertwine_37 g (normalInversePoints 37 x)
theorem kernel_conjugacy_37 : ∀ g, kernelNormalizer 37*kernelRotation g*(kernelNormalizer 37)⁻¹=kernelRotation (conjugate 37 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 37 (rotationKernels g (normalInverseKernels 37 x))=rotationKernels (conjugate 37 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_37 g (normalInverseKernels 37 x)
theorem split_conjugacy_37 : ∀ g j, split g j=split (conjugate 37 g) (normalKernels 37 j) := by decide +kernel
theorem infinity_intertwine_37 : ∀ x, normalPoints 37 (infinityPoints x)=infinityPoints (normalPoints 37 x) := by decide +kernel
theorem infinity_conjugacy_37 : pointNormalizer 37*infinity*(pointNormalizer 37)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 37 (infinityPoints (normalInversePoints 37 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_37 (normalInversePoints 37 x)
theorem point_intertwine_38 : ∀ g x, normalPoints 38 (rotationPoints g x)=rotationPoints (conjugate 38 g) (normalPoints 38 x) := by decide +kernel
theorem kernel_intertwine_38 : ∀ g x, normalKernels 38 (rotationKernels g x)=rotationKernels (conjugate 38 g) (normalKernels 38 x) := by decide +kernel
theorem point_conjugacy_38 : ∀ g, pointNormalizer 38*pointRotation g*(pointNormalizer 38)⁻¹=pointRotation (conjugate 38 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 38 (rotationPoints g (normalInversePoints 38 x))=rotationPoints (conjugate 38 g) x
  simpa only [normal_point_right] using point_intertwine_38 g (normalInversePoints 38 x)
theorem kernel_conjugacy_38 : ∀ g, kernelNormalizer 38*kernelRotation g*(kernelNormalizer 38)⁻¹=kernelRotation (conjugate 38 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 38 (rotationKernels g (normalInverseKernels 38 x))=rotationKernels (conjugate 38 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_38 g (normalInverseKernels 38 x)
theorem split_conjugacy_38 : ∀ g j, split g j=split (conjugate 38 g) (normalKernels 38 j) := by decide +kernel
theorem infinity_intertwine_38 : ∀ x, normalPoints 38 (infinityPoints x)=infinityPoints (normalPoints 38 x) := by decide +kernel
theorem infinity_conjugacy_38 : pointNormalizer 38*infinity*(pointNormalizer 38)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 38 (infinityPoints (normalInversePoints 38 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_38 (normalInversePoints 38 x)
theorem point_intertwine_39 : ∀ g x, normalPoints 39 (rotationPoints g x)=rotationPoints (conjugate 39 g) (normalPoints 39 x) := by decide +kernel
theorem kernel_intertwine_39 : ∀ g x, normalKernels 39 (rotationKernels g x)=rotationKernels (conjugate 39 g) (normalKernels 39 x) := by decide +kernel
theorem point_conjugacy_39 : ∀ g, pointNormalizer 39*pointRotation g*(pointNormalizer 39)⁻¹=pointRotation (conjugate 39 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 39 (rotationPoints g (normalInversePoints 39 x))=rotationPoints (conjugate 39 g) x
  simpa only [normal_point_right] using point_intertwine_39 g (normalInversePoints 39 x)
theorem kernel_conjugacy_39 : ∀ g, kernelNormalizer 39*kernelRotation g*(kernelNormalizer 39)⁻¹=kernelRotation (conjugate 39 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 39 (rotationKernels g (normalInverseKernels 39 x))=rotationKernels (conjugate 39 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_39 g (normalInverseKernels 39 x)
theorem split_conjugacy_39 : ∀ g j, split g j=split (conjugate 39 g) (normalKernels 39 j) := by decide +kernel
theorem infinity_intertwine_39 : ∀ x, normalPoints 39 (infinityPoints x)=infinityPoints (normalPoints 39 x) := by decide +kernel
theorem infinity_conjugacy_39 : pointNormalizer 39*infinity*(pointNormalizer 39)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 39 (infinityPoints (normalInversePoints 39 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_39 (normalInversePoints 39 x)
theorem point_intertwine_40 : ∀ g x, normalPoints 40 (rotationPoints g x)=rotationPoints (conjugate 40 g) (normalPoints 40 x) := by decide +kernel
theorem kernel_intertwine_40 : ∀ g x, normalKernels 40 (rotationKernels g x)=rotationKernels (conjugate 40 g) (normalKernels 40 x) := by decide +kernel
theorem point_conjugacy_40 : ∀ g, pointNormalizer 40*pointRotation g*(pointNormalizer 40)⁻¹=pointRotation (conjugate 40 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 40 (rotationPoints g (normalInversePoints 40 x))=rotationPoints (conjugate 40 g) x
  simpa only [normal_point_right] using point_intertwine_40 g (normalInversePoints 40 x)
theorem kernel_conjugacy_40 : ∀ g, kernelNormalizer 40*kernelRotation g*(kernelNormalizer 40)⁻¹=kernelRotation (conjugate 40 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 40 (rotationKernels g (normalInverseKernels 40 x))=rotationKernels (conjugate 40 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_40 g (normalInverseKernels 40 x)
theorem split_conjugacy_40 : ∀ g j, split g j=split (conjugate 40 g) (normalKernels 40 j) := by decide +kernel
theorem infinity_intertwine_40 : ∀ x, normalPoints 40 (infinityPoints x)=infinityPoints (normalPoints 40 x) := by decide +kernel
theorem infinity_conjugacy_40 : pointNormalizer 40*infinity*(pointNormalizer 40)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 40 (infinityPoints (normalInversePoints 40 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_40 (normalInversePoints 40 x)
theorem point_intertwine_41 : ∀ g x, normalPoints 41 (rotationPoints g x)=rotationPoints (conjugate 41 g) (normalPoints 41 x) := by decide +kernel
theorem kernel_intertwine_41 : ∀ g x, normalKernels 41 (rotationKernels g x)=rotationKernels (conjugate 41 g) (normalKernels 41 x) := by decide +kernel
theorem point_conjugacy_41 : ∀ g, pointNormalizer 41*pointRotation g*(pointNormalizer 41)⁻¹=pointRotation (conjugate 41 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 41 (rotationPoints g (normalInversePoints 41 x))=rotationPoints (conjugate 41 g) x
  simpa only [normal_point_right] using point_intertwine_41 g (normalInversePoints 41 x)
theorem kernel_conjugacy_41 : ∀ g, kernelNormalizer 41*kernelRotation g*(kernelNormalizer 41)⁻¹=kernelRotation (conjugate 41 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 41 (rotationKernels g (normalInverseKernels 41 x))=rotationKernels (conjugate 41 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_41 g (normalInverseKernels 41 x)
theorem split_conjugacy_41 : ∀ g j, split g j=split (conjugate 41 g) (normalKernels 41 j) := by decide +kernel
theorem infinity_intertwine_41 : ∀ x, normalPoints 41 (infinityPoints x)=infinityPoints (normalPoints 41 x) := by decide +kernel
theorem infinity_conjugacy_41 : pointNormalizer 41*infinity*(pointNormalizer 41)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 41 (infinityPoints (normalInversePoints 41 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_41 (normalInversePoints 41 x)
end ArithCoh.Parshin.SwitchLineThickness.Model
