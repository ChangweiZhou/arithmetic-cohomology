import RequestProject.Parshin.SwitchLineThickness.NormalizerData
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.SwitchLineThickness.Model
theorem point_intertwine_28 : ∀ g x, normalPoints 28 (rotationPoints g x)=rotationPoints (conjugate 28 g) (normalPoints 28 x) := by decide +kernel
theorem kernel_intertwine_28 : ∀ g x, normalKernels 28 (rotationKernels g x)=rotationKernels (conjugate 28 g) (normalKernels 28 x) := by decide +kernel
theorem point_conjugacy_28 : ∀ g, pointNormalizer 28*pointRotation g*(pointNormalizer 28)⁻¹=pointRotation (conjugate 28 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 28 (rotationPoints g (normalInversePoints 28 x))=rotationPoints (conjugate 28 g) x
  simpa only [normal_point_right] using point_intertwine_28 g (normalInversePoints 28 x)
theorem kernel_conjugacy_28 : ∀ g, kernelNormalizer 28*kernelRotation g*(kernelNormalizer 28)⁻¹=kernelRotation (conjugate 28 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 28 (rotationKernels g (normalInverseKernels 28 x))=rotationKernels (conjugate 28 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_28 g (normalInverseKernels 28 x)
theorem split_conjugacy_28 : ∀ g j, split g j=split (conjugate 28 g) (normalKernels 28 j) := by decide +kernel
theorem infinity_intertwine_28 : ∀ x, normalPoints 28 (infinityPoints x)=infinityPoints (normalPoints 28 x) := by decide +kernel
theorem infinity_conjugacy_28 : pointNormalizer 28*infinity*(pointNormalizer 28)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 28 (infinityPoints (normalInversePoints 28 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_28 (normalInversePoints 28 x)
theorem point_intertwine_29 : ∀ g x, normalPoints 29 (rotationPoints g x)=rotationPoints (conjugate 29 g) (normalPoints 29 x) := by decide +kernel
theorem kernel_intertwine_29 : ∀ g x, normalKernels 29 (rotationKernels g x)=rotationKernels (conjugate 29 g) (normalKernels 29 x) := by decide +kernel
theorem point_conjugacy_29 : ∀ g, pointNormalizer 29*pointRotation g*(pointNormalizer 29)⁻¹=pointRotation (conjugate 29 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 29 (rotationPoints g (normalInversePoints 29 x))=rotationPoints (conjugate 29 g) x
  simpa only [normal_point_right] using point_intertwine_29 g (normalInversePoints 29 x)
theorem kernel_conjugacy_29 : ∀ g, kernelNormalizer 29*kernelRotation g*(kernelNormalizer 29)⁻¹=kernelRotation (conjugate 29 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 29 (rotationKernels g (normalInverseKernels 29 x))=rotationKernels (conjugate 29 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_29 g (normalInverseKernels 29 x)
theorem split_conjugacy_29 : ∀ g j, split g j=split (conjugate 29 g) (normalKernels 29 j) := by decide +kernel
theorem infinity_intertwine_29 : ∀ x, normalPoints 29 (infinityPoints x)=infinityPoints (normalPoints 29 x) := by decide +kernel
theorem infinity_conjugacy_29 : pointNormalizer 29*infinity*(pointNormalizer 29)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 29 (infinityPoints (normalInversePoints 29 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_29 (normalInversePoints 29 x)
theorem point_intertwine_30 : ∀ g x, normalPoints 30 (rotationPoints g x)=rotationPoints (conjugate 30 g) (normalPoints 30 x) := by decide +kernel
theorem kernel_intertwine_30 : ∀ g x, normalKernels 30 (rotationKernels g x)=rotationKernels (conjugate 30 g) (normalKernels 30 x) := by decide +kernel
theorem point_conjugacy_30 : ∀ g, pointNormalizer 30*pointRotation g*(pointNormalizer 30)⁻¹=pointRotation (conjugate 30 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 30 (rotationPoints g (normalInversePoints 30 x))=rotationPoints (conjugate 30 g) x
  simpa only [normal_point_right] using point_intertwine_30 g (normalInversePoints 30 x)
theorem kernel_conjugacy_30 : ∀ g, kernelNormalizer 30*kernelRotation g*(kernelNormalizer 30)⁻¹=kernelRotation (conjugate 30 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 30 (rotationKernels g (normalInverseKernels 30 x))=rotationKernels (conjugate 30 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_30 g (normalInverseKernels 30 x)
theorem split_conjugacy_30 : ∀ g j, split g j=split (conjugate 30 g) (normalKernels 30 j) := by decide +kernel
theorem infinity_intertwine_30 : ∀ x, normalPoints 30 (infinityPoints x)=infinityPoints (normalPoints 30 x) := by decide +kernel
theorem infinity_conjugacy_30 : pointNormalizer 30*infinity*(pointNormalizer 30)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 30 (infinityPoints (normalInversePoints 30 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_30 (normalInversePoints 30 x)
theorem point_intertwine_31 : ∀ g x, normalPoints 31 (rotationPoints g x)=rotationPoints (conjugate 31 g) (normalPoints 31 x) := by decide +kernel
theorem kernel_intertwine_31 : ∀ g x, normalKernels 31 (rotationKernels g x)=rotationKernels (conjugate 31 g) (normalKernels 31 x) := by decide +kernel
theorem point_conjugacy_31 : ∀ g, pointNormalizer 31*pointRotation g*(pointNormalizer 31)⁻¹=pointRotation (conjugate 31 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 31 (rotationPoints g (normalInversePoints 31 x))=rotationPoints (conjugate 31 g) x
  simpa only [normal_point_right] using point_intertwine_31 g (normalInversePoints 31 x)
theorem kernel_conjugacy_31 : ∀ g, kernelNormalizer 31*kernelRotation g*(kernelNormalizer 31)⁻¹=kernelRotation (conjugate 31 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 31 (rotationKernels g (normalInverseKernels 31 x))=rotationKernels (conjugate 31 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_31 g (normalInverseKernels 31 x)
theorem split_conjugacy_31 : ∀ g j, split g j=split (conjugate 31 g) (normalKernels 31 j) := by decide +kernel
theorem infinity_intertwine_31 : ∀ x, normalPoints 31 (infinityPoints x)=infinityPoints (normalPoints 31 x) := by decide +kernel
theorem infinity_conjugacy_31 : pointNormalizer 31*infinity*(pointNormalizer 31)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 31 (infinityPoints (normalInversePoints 31 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_31 (normalInversePoints 31 x)
theorem point_intertwine_32 : ∀ g x, normalPoints 32 (rotationPoints g x)=rotationPoints (conjugate 32 g) (normalPoints 32 x) := by decide +kernel
theorem kernel_intertwine_32 : ∀ g x, normalKernels 32 (rotationKernels g x)=rotationKernels (conjugate 32 g) (normalKernels 32 x) := by decide +kernel
theorem point_conjugacy_32 : ∀ g, pointNormalizer 32*pointRotation g*(pointNormalizer 32)⁻¹=pointRotation (conjugate 32 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 32 (rotationPoints g (normalInversePoints 32 x))=rotationPoints (conjugate 32 g) x
  simpa only [normal_point_right] using point_intertwine_32 g (normalInversePoints 32 x)
theorem kernel_conjugacy_32 : ∀ g, kernelNormalizer 32*kernelRotation g*(kernelNormalizer 32)⁻¹=kernelRotation (conjugate 32 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 32 (rotationKernels g (normalInverseKernels 32 x))=rotationKernels (conjugate 32 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_32 g (normalInverseKernels 32 x)
theorem split_conjugacy_32 : ∀ g j, split g j=split (conjugate 32 g) (normalKernels 32 j) := by decide +kernel
theorem infinity_intertwine_32 : ∀ x, normalPoints 32 (infinityPoints x)=infinityPoints (normalPoints 32 x) := by decide +kernel
theorem infinity_conjugacy_32 : pointNormalizer 32*infinity*(pointNormalizer 32)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 32 (infinityPoints (normalInversePoints 32 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_32 (normalInversePoints 32 x)
theorem point_intertwine_33 : ∀ g x, normalPoints 33 (rotationPoints g x)=rotationPoints (conjugate 33 g) (normalPoints 33 x) := by decide +kernel
theorem kernel_intertwine_33 : ∀ g x, normalKernels 33 (rotationKernels g x)=rotationKernels (conjugate 33 g) (normalKernels 33 x) := by decide +kernel
theorem point_conjugacy_33 : ∀ g, pointNormalizer 33*pointRotation g*(pointNormalizer 33)⁻¹=pointRotation (conjugate 33 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 33 (rotationPoints g (normalInversePoints 33 x))=rotationPoints (conjugate 33 g) x
  simpa only [normal_point_right] using point_intertwine_33 g (normalInversePoints 33 x)
theorem kernel_conjugacy_33 : ∀ g, kernelNormalizer 33*kernelRotation g*(kernelNormalizer 33)⁻¹=kernelRotation (conjugate 33 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 33 (rotationKernels g (normalInverseKernels 33 x))=rotationKernels (conjugate 33 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_33 g (normalInverseKernels 33 x)
theorem split_conjugacy_33 : ∀ g j, split g j=split (conjugate 33 g) (normalKernels 33 j) := by decide +kernel
theorem infinity_intertwine_33 : ∀ x, normalPoints 33 (infinityPoints x)=infinityPoints (normalPoints 33 x) := by decide +kernel
theorem infinity_conjugacy_33 : pointNormalizer 33*infinity*(pointNormalizer 33)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 33 (infinityPoints (normalInversePoints 33 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_33 (normalInversePoints 33 x)
theorem point_intertwine_34 : ∀ g x, normalPoints 34 (rotationPoints g x)=rotationPoints (conjugate 34 g) (normalPoints 34 x) := by decide +kernel
theorem kernel_intertwine_34 : ∀ g x, normalKernels 34 (rotationKernels g x)=rotationKernels (conjugate 34 g) (normalKernels 34 x) := by decide +kernel
theorem point_conjugacy_34 : ∀ g, pointNormalizer 34*pointRotation g*(pointNormalizer 34)⁻¹=pointRotation (conjugate 34 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 34 (rotationPoints g (normalInversePoints 34 x))=rotationPoints (conjugate 34 g) x
  simpa only [normal_point_right] using point_intertwine_34 g (normalInversePoints 34 x)
theorem kernel_conjugacy_34 : ∀ g, kernelNormalizer 34*kernelRotation g*(kernelNormalizer 34)⁻¹=kernelRotation (conjugate 34 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 34 (rotationKernels g (normalInverseKernels 34 x))=rotationKernels (conjugate 34 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_34 g (normalInverseKernels 34 x)
theorem split_conjugacy_34 : ∀ g j, split g j=split (conjugate 34 g) (normalKernels 34 j) := by decide +kernel
theorem infinity_intertwine_34 : ∀ x, normalPoints 34 (infinityPoints x)=infinityPoints (normalPoints 34 x) := by decide +kernel
theorem infinity_conjugacy_34 : pointNormalizer 34*infinity*(pointNormalizer 34)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 34 (infinityPoints (normalInversePoints 34 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_34 (normalInversePoints 34 x)
end ArithCoh.Parshin.SwitchLineThickness.Model
