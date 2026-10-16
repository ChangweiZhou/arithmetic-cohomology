import RequestProject.Parshin.SwitchLineThickness.NormalizerData
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.SwitchLineThickness.Model
theorem point_intertwine_0 : ∀ g x, normalPoints 0 (rotationPoints g x)=rotationPoints (conjugate 0 g) (normalPoints 0 x) := by decide +kernel
theorem kernel_intertwine_0 : ∀ g x, normalKernels 0 (rotationKernels g x)=rotationKernels (conjugate 0 g) (normalKernels 0 x) := by decide +kernel
theorem point_conjugacy_0 : ∀ g, pointNormalizer 0*pointRotation g*(pointNormalizer 0)⁻¹=pointRotation (conjugate 0 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 0 (rotationPoints g (normalInversePoints 0 x))=rotationPoints (conjugate 0 g) x
  simpa only [normal_point_right] using point_intertwine_0 g (normalInversePoints 0 x)
theorem kernel_conjugacy_0 : ∀ g, kernelNormalizer 0*kernelRotation g*(kernelNormalizer 0)⁻¹=kernelRotation (conjugate 0 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 0 (rotationKernels g (normalInverseKernels 0 x))=rotationKernels (conjugate 0 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_0 g (normalInverseKernels 0 x)
theorem split_conjugacy_0 : ∀ g j, split g j=split (conjugate 0 g) (normalKernels 0 j) := by decide +kernel
theorem infinity_intertwine_0 : ∀ x, normalPoints 0 (infinityPoints x)=infinityPoints (normalPoints 0 x) := by decide +kernel
theorem infinity_conjugacy_0 : pointNormalizer 0*infinity*(pointNormalizer 0)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 0 (infinityPoints (normalInversePoints 0 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_0 (normalInversePoints 0 x)
theorem point_intertwine_1 : ∀ g x, normalPoints 1 (rotationPoints g x)=rotationPoints (conjugate 1 g) (normalPoints 1 x) := by decide +kernel
theorem kernel_intertwine_1 : ∀ g x, normalKernels 1 (rotationKernels g x)=rotationKernels (conjugate 1 g) (normalKernels 1 x) := by decide +kernel
theorem point_conjugacy_1 : ∀ g, pointNormalizer 1*pointRotation g*(pointNormalizer 1)⁻¹=pointRotation (conjugate 1 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 1 (rotationPoints g (normalInversePoints 1 x))=rotationPoints (conjugate 1 g) x
  simpa only [normal_point_right] using point_intertwine_1 g (normalInversePoints 1 x)
theorem kernel_conjugacy_1 : ∀ g, kernelNormalizer 1*kernelRotation g*(kernelNormalizer 1)⁻¹=kernelRotation (conjugate 1 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 1 (rotationKernels g (normalInverseKernels 1 x))=rotationKernels (conjugate 1 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_1 g (normalInverseKernels 1 x)
theorem split_conjugacy_1 : ∀ g j, split g j=split (conjugate 1 g) (normalKernels 1 j) := by decide +kernel
theorem infinity_intertwine_1 : ∀ x, normalPoints 1 (infinityPoints x)=infinityPoints (normalPoints 1 x) := by decide +kernel
theorem infinity_conjugacy_1 : pointNormalizer 1*infinity*(pointNormalizer 1)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 1 (infinityPoints (normalInversePoints 1 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_1 (normalInversePoints 1 x)
theorem point_intertwine_2 : ∀ g x, normalPoints 2 (rotationPoints g x)=rotationPoints (conjugate 2 g) (normalPoints 2 x) := by decide +kernel
theorem kernel_intertwine_2 : ∀ g x, normalKernels 2 (rotationKernels g x)=rotationKernels (conjugate 2 g) (normalKernels 2 x) := by decide +kernel
theorem point_conjugacy_2 : ∀ g, pointNormalizer 2*pointRotation g*(pointNormalizer 2)⁻¹=pointRotation (conjugate 2 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 2 (rotationPoints g (normalInversePoints 2 x))=rotationPoints (conjugate 2 g) x
  simpa only [normal_point_right] using point_intertwine_2 g (normalInversePoints 2 x)
theorem kernel_conjugacy_2 : ∀ g, kernelNormalizer 2*kernelRotation g*(kernelNormalizer 2)⁻¹=kernelRotation (conjugate 2 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 2 (rotationKernels g (normalInverseKernels 2 x))=rotationKernels (conjugate 2 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_2 g (normalInverseKernels 2 x)
theorem split_conjugacy_2 : ∀ g j, split g j=split (conjugate 2 g) (normalKernels 2 j) := by decide +kernel
theorem infinity_intertwine_2 : ∀ x, normalPoints 2 (infinityPoints x)=infinityPoints (normalPoints 2 x) := by decide +kernel
theorem infinity_conjugacy_2 : pointNormalizer 2*infinity*(pointNormalizer 2)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 2 (infinityPoints (normalInversePoints 2 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_2 (normalInversePoints 2 x)
theorem point_intertwine_3 : ∀ g x, normalPoints 3 (rotationPoints g x)=rotationPoints (conjugate 3 g) (normalPoints 3 x) := by decide +kernel
theorem kernel_intertwine_3 : ∀ g x, normalKernels 3 (rotationKernels g x)=rotationKernels (conjugate 3 g) (normalKernels 3 x) := by decide +kernel
theorem point_conjugacy_3 : ∀ g, pointNormalizer 3*pointRotation g*(pointNormalizer 3)⁻¹=pointRotation (conjugate 3 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 3 (rotationPoints g (normalInversePoints 3 x))=rotationPoints (conjugate 3 g) x
  simpa only [normal_point_right] using point_intertwine_3 g (normalInversePoints 3 x)
theorem kernel_conjugacy_3 : ∀ g, kernelNormalizer 3*kernelRotation g*(kernelNormalizer 3)⁻¹=kernelRotation (conjugate 3 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 3 (rotationKernels g (normalInverseKernels 3 x))=rotationKernels (conjugate 3 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_3 g (normalInverseKernels 3 x)
theorem split_conjugacy_3 : ∀ g j, split g j=split (conjugate 3 g) (normalKernels 3 j) := by decide +kernel
theorem infinity_intertwine_3 : ∀ x, normalPoints 3 (infinityPoints x)=infinityPoints (normalPoints 3 x) := by decide +kernel
theorem infinity_conjugacy_3 : pointNormalizer 3*infinity*(pointNormalizer 3)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 3 (infinityPoints (normalInversePoints 3 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_3 (normalInversePoints 3 x)
theorem point_intertwine_4 : ∀ g x, normalPoints 4 (rotationPoints g x)=rotationPoints (conjugate 4 g) (normalPoints 4 x) := by decide +kernel
theorem kernel_intertwine_4 : ∀ g x, normalKernels 4 (rotationKernels g x)=rotationKernels (conjugate 4 g) (normalKernels 4 x) := by decide +kernel
theorem point_conjugacy_4 : ∀ g, pointNormalizer 4*pointRotation g*(pointNormalizer 4)⁻¹=pointRotation (conjugate 4 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 4 (rotationPoints g (normalInversePoints 4 x))=rotationPoints (conjugate 4 g) x
  simpa only [normal_point_right] using point_intertwine_4 g (normalInversePoints 4 x)
theorem kernel_conjugacy_4 : ∀ g, kernelNormalizer 4*kernelRotation g*(kernelNormalizer 4)⁻¹=kernelRotation (conjugate 4 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 4 (rotationKernels g (normalInverseKernels 4 x))=rotationKernels (conjugate 4 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_4 g (normalInverseKernels 4 x)
theorem split_conjugacy_4 : ∀ g j, split g j=split (conjugate 4 g) (normalKernels 4 j) := by decide +kernel
theorem infinity_intertwine_4 : ∀ x, normalPoints 4 (infinityPoints x)=infinityPoints (normalPoints 4 x) := by decide +kernel
theorem infinity_conjugacy_4 : pointNormalizer 4*infinity*(pointNormalizer 4)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 4 (infinityPoints (normalInversePoints 4 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_4 (normalInversePoints 4 x)
theorem point_intertwine_5 : ∀ g x, normalPoints 5 (rotationPoints g x)=rotationPoints (conjugate 5 g) (normalPoints 5 x) := by decide +kernel
theorem kernel_intertwine_5 : ∀ g x, normalKernels 5 (rotationKernels g x)=rotationKernels (conjugate 5 g) (normalKernels 5 x) := by decide +kernel
theorem point_conjugacy_5 : ∀ g, pointNormalizer 5*pointRotation g*(pointNormalizer 5)⁻¹=pointRotation (conjugate 5 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 5 (rotationPoints g (normalInversePoints 5 x))=rotationPoints (conjugate 5 g) x
  simpa only [normal_point_right] using point_intertwine_5 g (normalInversePoints 5 x)
theorem kernel_conjugacy_5 : ∀ g, kernelNormalizer 5*kernelRotation g*(kernelNormalizer 5)⁻¹=kernelRotation (conjugate 5 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 5 (rotationKernels g (normalInverseKernels 5 x))=rotationKernels (conjugate 5 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_5 g (normalInverseKernels 5 x)
theorem split_conjugacy_5 : ∀ g j, split g j=split (conjugate 5 g) (normalKernels 5 j) := by decide +kernel
theorem infinity_intertwine_5 : ∀ x, normalPoints 5 (infinityPoints x)=infinityPoints (normalPoints 5 x) := by decide +kernel
theorem infinity_conjugacy_5 : pointNormalizer 5*infinity*(pointNormalizer 5)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 5 (infinityPoints (normalInversePoints 5 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_5 (normalInversePoints 5 x)
theorem point_intertwine_6 : ∀ g x, normalPoints 6 (rotationPoints g x)=rotationPoints (conjugate 6 g) (normalPoints 6 x) := by decide +kernel
theorem kernel_intertwine_6 : ∀ g x, normalKernels 6 (rotationKernels g x)=rotationKernels (conjugate 6 g) (normalKernels 6 x) := by decide +kernel
theorem point_conjugacy_6 : ∀ g, pointNormalizer 6*pointRotation g*(pointNormalizer 6)⁻¹=pointRotation (conjugate 6 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 6 (rotationPoints g (normalInversePoints 6 x))=rotationPoints (conjugate 6 g) x
  simpa only [normal_point_right] using point_intertwine_6 g (normalInversePoints 6 x)
theorem kernel_conjugacy_6 : ∀ g, kernelNormalizer 6*kernelRotation g*(kernelNormalizer 6)⁻¹=kernelRotation (conjugate 6 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 6 (rotationKernels g (normalInverseKernels 6 x))=rotationKernels (conjugate 6 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_6 g (normalInverseKernels 6 x)
theorem split_conjugacy_6 : ∀ g j, split g j=split (conjugate 6 g) (normalKernels 6 j) := by decide +kernel
theorem infinity_intertwine_6 : ∀ x, normalPoints 6 (infinityPoints x)=infinityPoints (normalPoints 6 x) := by decide +kernel
theorem infinity_conjugacy_6 : pointNormalizer 6*infinity*(pointNormalizer 6)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 6 (infinityPoints (normalInversePoints 6 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_6 (normalInversePoints 6 x)
end ArithCoh.Parshin.SwitchLineThickness.Model
