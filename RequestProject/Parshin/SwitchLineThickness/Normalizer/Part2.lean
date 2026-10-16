import RequestProject.Parshin.SwitchLineThickness.NormalizerData
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.SwitchLineThickness.Model
theorem point_intertwine_14 : ∀ g x, normalPoints 14 (rotationPoints g x)=rotationPoints (conjugate 14 g) (normalPoints 14 x) := by decide +kernel
theorem kernel_intertwine_14 : ∀ g x, normalKernels 14 (rotationKernels g x)=rotationKernels (conjugate 14 g) (normalKernels 14 x) := by decide +kernel
theorem point_conjugacy_14 : ∀ g, pointNormalizer 14*pointRotation g*(pointNormalizer 14)⁻¹=pointRotation (conjugate 14 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 14 (rotationPoints g (normalInversePoints 14 x))=rotationPoints (conjugate 14 g) x
  simpa only [normal_point_right] using point_intertwine_14 g (normalInversePoints 14 x)
theorem kernel_conjugacy_14 : ∀ g, kernelNormalizer 14*kernelRotation g*(kernelNormalizer 14)⁻¹=kernelRotation (conjugate 14 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 14 (rotationKernels g (normalInverseKernels 14 x))=rotationKernels (conjugate 14 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_14 g (normalInverseKernels 14 x)
theorem split_conjugacy_14 : ∀ g j, split g j=split (conjugate 14 g) (normalKernels 14 j) := by decide +kernel
theorem infinity_intertwine_14 : ∀ x, normalPoints 14 (infinityPoints x)=infinityPoints (normalPoints 14 x) := by decide +kernel
theorem infinity_conjugacy_14 : pointNormalizer 14*infinity*(pointNormalizer 14)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 14 (infinityPoints (normalInversePoints 14 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_14 (normalInversePoints 14 x)
theorem point_intertwine_15 : ∀ g x, normalPoints 15 (rotationPoints g x)=rotationPoints (conjugate 15 g) (normalPoints 15 x) := by decide +kernel
theorem kernel_intertwine_15 : ∀ g x, normalKernels 15 (rotationKernels g x)=rotationKernels (conjugate 15 g) (normalKernels 15 x) := by decide +kernel
theorem point_conjugacy_15 : ∀ g, pointNormalizer 15*pointRotation g*(pointNormalizer 15)⁻¹=pointRotation (conjugate 15 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 15 (rotationPoints g (normalInversePoints 15 x))=rotationPoints (conjugate 15 g) x
  simpa only [normal_point_right] using point_intertwine_15 g (normalInversePoints 15 x)
theorem kernel_conjugacy_15 : ∀ g, kernelNormalizer 15*kernelRotation g*(kernelNormalizer 15)⁻¹=kernelRotation (conjugate 15 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 15 (rotationKernels g (normalInverseKernels 15 x))=rotationKernels (conjugate 15 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_15 g (normalInverseKernels 15 x)
theorem split_conjugacy_15 : ∀ g j, split g j=split (conjugate 15 g) (normalKernels 15 j) := by decide +kernel
theorem infinity_intertwine_15 : ∀ x, normalPoints 15 (infinityPoints x)=infinityPoints (normalPoints 15 x) := by decide +kernel
theorem infinity_conjugacy_15 : pointNormalizer 15*infinity*(pointNormalizer 15)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 15 (infinityPoints (normalInversePoints 15 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_15 (normalInversePoints 15 x)
theorem point_intertwine_16 : ∀ g x, normalPoints 16 (rotationPoints g x)=rotationPoints (conjugate 16 g) (normalPoints 16 x) := by decide +kernel
theorem kernel_intertwine_16 : ∀ g x, normalKernels 16 (rotationKernels g x)=rotationKernels (conjugate 16 g) (normalKernels 16 x) := by decide +kernel
theorem point_conjugacy_16 : ∀ g, pointNormalizer 16*pointRotation g*(pointNormalizer 16)⁻¹=pointRotation (conjugate 16 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 16 (rotationPoints g (normalInversePoints 16 x))=rotationPoints (conjugate 16 g) x
  simpa only [normal_point_right] using point_intertwine_16 g (normalInversePoints 16 x)
theorem kernel_conjugacy_16 : ∀ g, kernelNormalizer 16*kernelRotation g*(kernelNormalizer 16)⁻¹=kernelRotation (conjugate 16 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 16 (rotationKernels g (normalInverseKernels 16 x))=rotationKernels (conjugate 16 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_16 g (normalInverseKernels 16 x)
theorem split_conjugacy_16 : ∀ g j, split g j=split (conjugate 16 g) (normalKernels 16 j) := by decide +kernel
theorem infinity_intertwine_16 : ∀ x, normalPoints 16 (infinityPoints x)=infinityPoints (normalPoints 16 x) := by decide +kernel
theorem infinity_conjugacy_16 : pointNormalizer 16*infinity*(pointNormalizer 16)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 16 (infinityPoints (normalInversePoints 16 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_16 (normalInversePoints 16 x)
theorem point_intertwine_17 : ∀ g x, normalPoints 17 (rotationPoints g x)=rotationPoints (conjugate 17 g) (normalPoints 17 x) := by decide +kernel
theorem kernel_intertwine_17 : ∀ g x, normalKernels 17 (rotationKernels g x)=rotationKernels (conjugate 17 g) (normalKernels 17 x) := by decide +kernel
theorem point_conjugacy_17 : ∀ g, pointNormalizer 17*pointRotation g*(pointNormalizer 17)⁻¹=pointRotation (conjugate 17 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 17 (rotationPoints g (normalInversePoints 17 x))=rotationPoints (conjugate 17 g) x
  simpa only [normal_point_right] using point_intertwine_17 g (normalInversePoints 17 x)
theorem kernel_conjugacy_17 : ∀ g, kernelNormalizer 17*kernelRotation g*(kernelNormalizer 17)⁻¹=kernelRotation (conjugate 17 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 17 (rotationKernels g (normalInverseKernels 17 x))=rotationKernels (conjugate 17 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_17 g (normalInverseKernels 17 x)
theorem split_conjugacy_17 : ∀ g j, split g j=split (conjugate 17 g) (normalKernels 17 j) := by decide +kernel
theorem infinity_intertwine_17 : ∀ x, normalPoints 17 (infinityPoints x)=infinityPoints (normalPoints 17 x) := by decide +kernel
theorem infinity_conjugacy_17 : pointNormalizer 17*infinity*(pointNormalizer 17)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 17 (infinityPoints (normalInversePoints 17 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_17 (normalInversePoints 17 x)
theorem point_intertwine_18 : ∀ g x, normalPoints 18 (rotationPoints g x)=rotationPoints (conjugate 18 g) (normalPoints 18 x) := by decide +kernel
theorem kernel_intertwine_18 : ∀ g x, normalKernels 18 (rotationKernels g x)=rotationKernels (conjugate 18 g) (normalKernels 18 x) := by decide +kernel
theorem point_conjugacy_18 : ∀ g, pointNormalizer 18*pointRotation g*(pointNormalizer 18)⁻¹=pointRotation (conjugate 18 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 18 (rotationPoints g (normalInversePoints 18 x))=rotationPoints (conjugate 18 g) x
  simpa only [normal_point_right] using point_intertwine_18 g (normalInversePoints 18 x)
theorem kernel_conjugacy_18 : ∀ g, kernelNormalizer 18*kernelRotation g*(kernelNormalizer 18)⁻¹=kernelRotation (conjugate 18 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 18 (rotationKernels g (normalInverseKernels 18 x))=rotationKernels (conjugate 18 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_18 g (normalInverseKernels 18 x)
theorem split_conjugacy_18 : ∀ g j, split g j=split (conjugate 18 g) (normalKernels 18 j) := by decide +kernel
theorem infinity_intertwine_18 : ∀ x, normalPoints 18 (infinityPoints x)=infinityPoints (normalPoints 18 x) := by decide +kernel
theorem infinity_conjugacy_18 : pointNormalizer 18*infinity*(pointNormalizer 18)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 18 (infinityPoints (normalInversePoints 18 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_18 (normalInversePoints 18 x)
theorem point_intertwine_19 : ∀ g x, normalPoints 19 (rotationPoints g x)=rotationPoints (conjugate 19 g) (normalPoints 19 x) := by decide +kernel
theorem kernel_intertwine_19 : ∀ g x, normalKernels 19 (rotationKernels g x)=rotationKernels (conjugate 19 g) (normalKernels 19 x) := by decide +kernel
theorem point_conjugacy_19 : ∀ g, pointNormalizer 19*pointRotation g*(pointNormalizer 19)⁻¹=pointRotation (conjugate 19 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 19 (rotationPoints g (normalInversePoints 19 x))=rotationPoints (conjugate 19 g) x
  simpa only [normal_point_right] using point_intertwine_19 g (normalInversePoints 19 x)
theorem kernel_conjugacy_19 : ∀ g, kernelNormalizer 19*kernelRotation g*(kernelNormalizer 19)⁻¹=kernelRotation (conjugate 19 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 19 (rotationKernels g (normalInverseKernels 19 x))=rotationKernels (conjugate 19 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_19 g (normalInverseKernels 19 x)
theorem split_conjugacy_19 : ∀ g j, split g j=split (conjugate 19 g) (normalKernels 19 j) := by decide +kernel
theorem infinity_intertwine_19 : ∀ x, normalPoints 19 (infinityPoints x)=infinityPoints (normalPoints 19 x) := by decide +kernel
theorem infinity_conjugacy_19 : pointNormalizer 19*infinity*(pointNormalizer 19)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 19 (infinityPoints (normalInversePoints 19 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_19 (normalInversePoints 19 x)
theorem point_intertwine_20 : ∀ g x, normalPoints 20 (rotationPoints g x)=rotationPoints (conjugate 20 g) (normalPoints 20 x) := by decide +kernel
theorem kernel_intertwine_20 : ∀ g x, normalKernels 20 (rotationKernels g x)=rotationKernels (conjugate 20 g) (normalKernels 20 x) := by decide +kernel
theorem point_conjugacy_20 : ∀ g, pointNormalizer 20*pointRotation g*(pointNormalizer 20)⁻¹=pointRotation (conjugate 20 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 20 (rotationPoints g (normalInversePoints 20 x))=rotationPoints (conjugate 20 g) x
  simpa only [normal_point_right] using point_intertwine_20 g (normalInversePoints 20 x)
theorem kernel_conjugacy_20 : ∀ g, kernelNormalizer 20*kernelRotation g*(kernelNormalizer 20)⁻¹=kernelRotation (conjugate 20 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 20 (rotationKernels g (normalInverseKernels 20 x))=rotationKernels (conjugate 20 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_20 g (normalInverseKernels 20 x)
theorem split_conjugacy_20 : ∀ g j, split g j=split (conjugate 20 g) (normalKernels 20 j) := by decide +kernel
theorem infinity_intertwine_20 : ∀ x, normalPoints 20 (infinityPoints x)=infinityPoints (normalPoints 20 x) := by decide +kernel
theorem infinity_conjugacy_20 : pointNormalizer 20*infinity*(pointNormalizer 20)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 20 (infinityPoints (normalInversePoints 20 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_20 (normalInversePoints 20 x)
end ArithCoh.Parshin.SwitchLineThickness.Model
