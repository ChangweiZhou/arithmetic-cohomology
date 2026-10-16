import RequestProject.Parshin.SwitchLineThickness.NormalizerData
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.SwitchLineThickness.Model
theorem point_intertwine_7 : ∀ g x, normalPoints 7 (rotationPoints g x)=rotationPoints (conjugate 7 g) (normalPoints 7 x) := by decide +kernel
theorem kernel_intertwine_7 : ∀ g x, normalKernels 7 (rotationKernels g x)=rotationKernels (conjugate 7 g) (normalKernels 7 x) := by decide +kernel
theorem point_conjugacy_7 : ∀ g, pointNormalizer 7*pointRotation g*(pointNormalizer 7)⁻¹=pointRotation (conjugate 7 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 7 (rotationPoints g (normalInversePoints 7 x))=rotationPoints (conjugate 7 g) x
  simpa only [normal_point_right] using point_intertwine_7 g (normalInversePoints 7 x)
theorem kernel_conjugacy_7 : ∀ g, kernelNormalizer 7*kernelRotation g*(kernelNormalizer 7)⁻¹=kernelRotation (conjugate 7 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 7 (rotationKernels g (normalInverseKernels 7 x))=rotationKernels (conjugate 7 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_7 g (normalInverseKernels 7 x)
theorem split_conjugacy_7 : ∀ g j, split g j=split (conjugate 7 g) (normalKernels 7 j) := by decide +kernel
theorem infinity_intertwine_7 : ∀ x, normalPoints 7 (infinityPoints x)=infinityPoints (normalPoints 7 x) := by decide +kernel
theorem infinity_conjugacy_7 : pointNormalizer 7*infinity*(pointNormalizer 7)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 7 (infinityPoints (normalInversePoints 7 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_7 (normalInversePoints 7 x)
theorem point_intertwine_8 : ∀ g x, normalPoints 8 (rotationPoints g x)=rotationPoints (conjugate 8 g) (normalPoints 8 x) := by decide +kernel
theorem kernel_intertwine_8 : ∀ g x, normalKernels 8 (rotationKernels g x)=rotationKernels (conjugate 8 g) (normalKernels 8 x) := by decide +kernel
theorem point_conjugacy_8 : ∀ g, pointNormalizer 8*pointRotation g*(pointNormalizer 8)⁻¹=pointRotation (conjugate 8 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 8 (rotationPoints g (normalInversePoints 8 x))=rotationPoints (conjugate 8 g) x
  simpa only [normal_point_right] using point_intertwine_8 g (normalInversePoints 8 x)
theorem kernel_conjugacy_8 : ∀ g, kernelNormalizer 8*kernelRotation g*(kernelNormalizer 8)⁻¹=kernelRotation (conjugate 8 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 8 (rotationKernels g (normalInverseKernels 8 x))=rotationKernels (conjugate 8 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_8 g (normalInverseKernels 8 x)
theorem split_conjugacy_8 : ∀ g j, split g j=split (conjugate 8 g) (normalKernels 8 j) := by decide +kernel
theorem infinity_intertwine_8 : ∀ x, normalPoints 8 (infinityPoints x)=infinityPoints (normalPoints 8 x) := by decide +kernel
theorem infinity_conjugacy_8 : pointNormalizer 8*infinity*(pointNormalizer 8)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 8 (infinityPoints (normalInversePoints 8 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_8 (normalInversePoints 8 x)
theorem point_intertwine_9 : ∀ g x, normalPoints 9 (rotationPoints g x)=rotationPoints (conjugate 9 g) (normalPoints 9 x) := by decide +kernel
theorem kernel_intertwine_9 : ∀ g x, normalKernels 9 (rotationKernels g x)=rotationKernels (conjugate 9 g) (normalKernels 9 x) := by decide +kernel
theorem point_conjugacy_9 : ∀ g, pointNormalizer 9*pointRotation g*(pointNormalizer 9)⁻¹=pointRotation (conjugate 9 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 9 (rotationPoints g (normalInversePoints 9 x))=rotationPoints (conjugate 9 g) x
  simpa only [normal_point_right] using point_intertwine_9 g (normalInversePoints 9 x)
theorem kernel_conjugacy_9 : ∀ g, kernelNormalizer 9*kernelRotation g*(kernelNormalizer 9)⁻¹=kernelRotation (conjugate 9 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 9 (rotationKernels g (normalInverseKernels 9 x))=rotationKernels (conjugate 9 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_9 g (normalInverseKernels 9 x)
theorem split_conjugacy_9 : ∀ g j, split g j=split (conjugate 9 g) (normalKernels 9 j) := by decide +kernel
theorem infinity_intertwine_9 : ∀ x, normalPoints 9 (infinityPoints x)=infinityPoints (normalPoints 9 x) := by decide +kernel
theorem infinity_conjugacy_9 : pointNormalizer 9*infinity*(pointNormalizer 9)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 9 (infinityPoints (normalInversePoints 9 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_9 (normalInversePoints 9 x)
theorem point_intertwine_10 : ∀ g x, normalPoints 10 (rotationPoints g x)=rotationPoints (conjugate 10 g) (normalPoints 10 x) := by decide +kernel
theorem kernel_intertwine_10 : ∀ g x, normalKernels 10 (rotationKernels g x)=rotationKernels (conjugate 10 g) (normalKernels 10 x) := by decide +kernel
theorem point_conjugacy_10 : ∀ g, pointNormalizer 10*pointRotation g*(pointNormalizer 10)⁻¹=pointRotation (conjugate 10 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 10 (rotationPoints g (normalInversePoints 10 x))=rotationPoints (conjugate 10 g) x
  simpa only [normal_point_right] using point_intertwine_10 g (normalInversePoints 10 x)
theorem kernel_conjugacy_10 : ∀ g, kernelNormalizer 10*kernelRotation g*(kernelNormalizer 10)⁻¹=kernelRotation (conjugate 10 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 10 (rotationKernels g (normalInverseKernels 10 x))=rotationKernels (conjugate 10 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_10 g (normalInverseKernels 10 x)
theorem split_conjugacy_10 : ∀ g j, split g j=split (conjugate 10 g) (normalKernels 10 j) := by decide +kernel
theorem infinity_intertwine_10 : ∀ x, normalPoints 10 (infinityPoints x)=infinityPoints (normalPoints 10 x) := by decide +kernel
theorem infinity_conjugacy_10 : pointNormalizer 10*infinity*(pointNormalizer 10)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 10 (infinityPoints (normalInversePoints 10 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_10 (normalInversePoints 10 x)
theorem point_intertwine_11 : ∀ g x, normalPoints 11 (rotationPoints g x)=rotationPoints (conjugate 11 g) (normalPoints 11 x) := by decide +kernel
theorem kernel_intertwine_11 : ∀ g x, normalKernels 11 (rotationKernels g x)=rotationKernels (conjugate 11 g) (normalKernels 11 x) := by decide +kernel
theorem point_conjugacy_11 : ∀ g, pointNormalizer 11*pointRotation g*(pointNormalizer 11)⁻¹=pointRotation (conjugate 11 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 11 (rotationPoints g (normalInversePoints 11 x))=rotationPoints (conjugate 11 g) x
  simpa only [normal_point_right] using point_intertwine_11 g (normalInversePoints 11 x)
theorem kernel_conjugacy_11 : ∀ g, kernelNormalizer 11*kernelRotation g*(kernelNormalizer 11)⁻¹=kernelRotation (conjugate 11 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 11 (rotationKernels g (normalInverseKernels 11 x))=rotationKernels (conjugate 11 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_11 g (normalInverseKernels 11 x)
theorem split_conjugacy_11 : ∀ g j, split g j=split (conjugate 11 g) (normalKernels 11 j) := by decide +kernel
theorem infinity_intertwine_11 : ∀ x, normalPoints 11 (infinityPoints x)=infinityPoints (normalPoints 11 x) := by decide +kernel
theorem infinity_conjugacy_11 : pointNormalizer 11*infinity*(pointNormalizer 11)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 11 (infinityPoints (normalInversePoints 11 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_11 (normalInversePoints 11 x)
theorem point_intertwine_12 : ∀ g x, normalPoints 12 (rotationPoints g x)=rotationPoints (conjugate 12 g) (normalPoints 12 x) := by decide +kernel
theorem kernel_intertwine_12 : ∀ g x, normalKernels 12 (rotationKernels g x)=rotationKernels (conjugate 12 g) (normalKernels 12 x) := by decide +kernel
theorem point_conjugacy_12 : ∀ g, pointNormalizer 12*pointRotation g*(pointNormalizer 12)⁻¹=pointRotation (conjugate 12 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 12 (rotationPoints g (normalInversePoints 12 x))=rotationPoints (conjugate 12 g) x
  simpa only [normal_point_right] using point_intertwine_12 g (normalInversePoints 12 x)
theorem kernel_conjugacy_12 : ∀ g, kernelNormalizer 12*kernelRotation g*(kernelNormalizer 12)⁻¹=kernelRotation (conjugate 12 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 12 (rotationKernels g (normalInverseKernels 12 x))=rotationKernels (conjugate 12 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_12 g (normalInverseKernels 12 x)
theorem split_conjugacy_12 : ∀ g j, split g j=split (conjugate 12 g) (normalKernels 12 j) := by decide +kernel
theorem infinity_intertwine_12 : ∀ x, normalPoints 12 (infinityPoints x)=infinityPoints (normalPoints 12 x) := by decide +kernel
theorem infinity_conjugacy_12 : pointNormalizer 12*infinity*(pointNormalizer 12)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 12 (infinityPoints (normalInversePoints 12 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_12 (normalInversePoints 12 x)
theorem point_intertwine_13 : ∀ g x, normalPoints 13 (rotationPoints g x)=rotationPoints (conjugate 13 g) (normalPoints 13 x) := by decide +kernel
theorem kernel_intertwine_13 : ∀ g x, normalKernels 13 (rotationKernels g x)=rotationKernels (conjugate 13 g) (normalKernels 13 x) := by decide +kernel
theorem point_conjugacy_13 : ∀ g, pointNormalizer 13*pointRotation g*(pointNormalizer 13)⁻¹=pointRotation (conjugate 13 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 13 (rotationPoints g (normalInversePoints 13 x))=rotationPoints (conjugate 13 g) x
  simpa only [normal_point_right] using point_intertwine_13 g (normalInversePoints 13 x)
theorem kernel_conjugacy_13 : ∀ g, kernelNormalizer 13*kernelRotation g*(kernelNormalizer 13)⁻¹=kernelRotation (conjugate 13 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 13 (rotationKernels g (normalInverseKernels 13 x))=rotationKernels (conjugate 13 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_13 g (normalInverseKernels 13 x)
theorem split_conjugacy_13 : ∀ g j, split g j=split (conjugate 13 g) (normalKernels 13 j) := by decide +kernel
theorem infinity_intertwine_13 : ∀ x, normalPoints 13 (infinityPoints x)=infinityPoints (normalPoints 13 x) := by decide +kernel
theorem infinity_conjugacy_13 : pointNormalizer 13*infinity*(pointNormalizer 13)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 13 (infinityPoints (normalInversePoints 13 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_13 (normalInversePoints 13 x)
end ArithCoh.Parshin.SwitchLineThickness.Model
