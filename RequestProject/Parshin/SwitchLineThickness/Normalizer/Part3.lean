import RequestProject.Parshin.SwitchLineThickness.NormalizerData
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.SwitchLineThickness.Model
theorem point_intertwine_21 : ∀ g x, normalPoints 21 (rotationPoints g x)=rotationPoints (conjugate 21 g) (normalPoints 21 x) := by decide +kernel
theorem kernel_intertwine_21 : ∀ g x, normalKernels 21 (rotationKernels g x)=rotationKernels (conjugate 21 g) (normalKernels 21 x) := by decide +kernel
theorem point_conjugacy_21 : ∀ g, pointNormalizer 21*pointRotation g*(pointNormalizer 21)⁻¹=pointRotation (conjugate 21 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 21 (rotationPoints g (normalInversePoints 21 x))=rotationPoints (conjugate 21 g) x
  simpa only [normal_point_right] using point_intertwine_21 g (normalInversePoints 21 x)
theorem kernel_conjugacy_21 : ∀ g, kernelNormalizer 21*kernelRotation g*(kernelNormalizer 21)⁻¹=kernelRotation (conjugate 21 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 21 (rotationKernels g (normalInverseKernels 21 x))=rotationKernels (conjugate 21 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_21 g (normalInverseKernels 21 x)
theorem split_conjugacy_21 : ∀ g j, split g j=split (conjugate 21 g) (normalKernels 21 j) := by decide +kernel
theorem infinity_intertwine_21 : ∀ x, normalPoints 21 (infinityPoints x)=infinityPoints (normalPoints 21 x) := by decide +kernel
theorem infinity_conjugacy_21 : pointNormalizer 21*infinity*(pointNormalizer 21)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 21 (infinityPoints (normalInversePoints 21 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_21 (normalInversePoints 21 x)
theorem point_intertwine_22 : ∀ g x, normalPoints 22 (rotationPoints g x)=rotationPoints (conjugate 22 g) (normalPoints 22 x) := by decide +kernel
theorem kernel_intertwine_22 : ∀ g x, normalKernels 22 (rotationKernels g x)=rotationKernels (conjugate 22 g) (normalKernels 22 x) := by decide +kernel
theorem point_conjugacy_22 : ∀ g, pointNormalizer 22*pointRotation g*(pointNormalizer 22)⁻¹=pointRotation (conjugate 22 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 22 (rotationPoints g (normalInversePoints 22 x))=rotationPoints (conjugate 22 g) x
  simpa only [normal_point_right] using point_intertwine_22 g (normalInversePoints 22 x)
theorem kernel_conjugacy_22 : ∀ g, kernelNormalizer 22*kernelRotation g*(kernelNormalizer 22)⁻¹=kernelRotation (conjugate 22 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 22 (rotationKernels g (normalInverseKernels 22 x))=rotationKernels (conjugate 22 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_22 g (normalInverseKernels 22 x)
theorem split_conjugacy_22 : ∀ g j, split g j=split (conjugate 22 g) (normalKernels 22 j) := by decide +kernel
theorem infinity_intertwine_22 : ∀ x, normalPoints 22 (infinityPoints x)=infinityPoints (normalPoints 22 x) := by decide +kernel
theorem infinity_conjugacy_22 : pointNormalizer 22*infinity*(pointNormalizer 22)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 22 (infinityPoints (normalInversePoints 22 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_22 (normalInversePoints 22 x)
theorem point_intertwine_23 : ∀ g x, normalPoints 23 (rotationPoints g x)=rotationPoints (conjugate 23 g) (normalPoints 23 x) := by decide +kernel
theorem kernel_intertwine_23 : ∀ g x, normalKernels 23 (rotationKernels g x)=rotationKernels (conjugate 23 g) (normalKernels 23 x) := by decide +kernel
theorem point_conjugacy_23 : ∀ g, pointNormalizer 23*pointRotation g*(pointNormalizer 23)⁻¹=pointRotation (conjugate 23 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 23 (rotationPoints g (normalInversePoints 23 x))=rotationPoints (conjugate 23 g) x
  simpa only [normal_point_right] using point_intertwine_23 g (normalInversePoints 23 x)
theorem kernel_conjugacy_23 : ∀ g, kernelNormalizer 23*kernelRotation g*(kernelNormalizer 23)⁻¹=kernelRotation (conjugate 23 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 23 (rotationKernels g (normalInverseKernels 23 x))=rotationKernels (conjugate 23 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_23 g (normalInverseKernels 23 x)
theorem split_conjugacy_23 : ∀ g j, split g j=split (conjugate 23 g) (normalKernels 23 j) := by decide +kernel
theorem infinity_intertwine_23 : ∀ x, normalPoints 23 (infinityPoints x)=infinityPoints (normalPoints 23 x) := by decide +kernel
theorem infinity_conjugacy_23 : pointNormalizer 23*infinity*(pointNormalizer 23)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 23 (infinityPoints (normalInversePoints 23 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_23 (normalInversePoints 23 x)
theorem point_intertwine_24 : ∀ g x, normalPoints 24 (rotationPoints g x)=rotationPoints (conjugate 24 g) (normalPoints 24 x) := by decide +kernel
theorem kernel_intertwine_24 : ∀ g x, normalKernels 24 (rotationKernels g x)=rotationKernels (conjugate 24 g) (normalKernels 24 x) := by decide +kernel
theorem point_conjugacy_24 : ∀ g, pointNormalizer 24*pointRotation g*(pointNormalizer 24)⁻¹=pointRotation (conjugate 24 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 24 (rotationPoints g (normalInversePoints 24 x))=rotationPoints (conjugate 24 g) x
  simpa only [normal_point_right] using point_intertwine_24 g (normalInversePoints 24 x)
theorem kernel_conjugacy_24 : ∀ g, kernelNormalizer 24*kernelRotation g*(kernelNormalizer 24)⁻¹=kernelRotation (conjugate 24 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 24 (rotationKernels g (normalInverseKernels 24 x))=rotationKernels (conjugate 24 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_24 g (normalInverseKernels 24 x)
theorem split_conjugacy_24 : ∀ g j, split g j=split (conjugate 24 g) (normalKernels 24 j) := by decide +kernel
theorem infinity_intertwine_24 : ∀ x, normalPoints 24 (infinityPoints x)=infinityPoints (normalPoints 24 x) := by decide +kernel
theorem infinity_conjugacy_24 : pointNormalizer 24*infinity*(pointNormalizer 24)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 24 (infinityPoints (normalInversePoints 24 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_24 (normalInversePoints 24 x)
theorem point_intertwine_25 : ∀ g x, normalPoints 25 (rotationPoints g x)=rotationPoints (conjugate 25 g) (normalPoints 25 x) := by decide +kernel
theorem kernel_intertwine_25 : ∀ g x, normalKernels 25 (rotationKernels g x)=rotationKernels (conjugate 25 g) (normalKernels 25 x) := by decide +kernel
theorem point_conjugacy_25 : ∀ g, pointNormalizer 25*pointRotation g*(pointNormalizer 25)⁻¹=pointRotation (conjugate 25 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 25 (rotationPoints g (normalInversePoints 25 x))=rotationPoints (conjugate 25 g) x
  simpa only [normal_point_right] using point_intertwine_25 g (normalInversePoints 25 x)
theorem kernel_conjugacy_25 : ∀ g, kernelNormalizer 25*kernelRotation g*(kernelNormalizer 25)⁻¹=kernelRotation (conjugate 25 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 25 (rotationKernels g (normalInverseKernels 25 x))=rotationKernels (conjugate 25 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_25 g (normalInverseKernels 25 x)
theorem split_conjugacy_25 : ∀ g j, split g j=split (conjugate 25 g) (normalKernels 25 j) := by decide +kernel
theorem infinity_intertwine_25 : ∀ x, normalPoints 25 (infinityPoints x)=infinityPoints (normalPoints 25 x) := by decide +kernel
theorem infinity_conjugacy_25 : pointNormalizer 25*infinity*(pointNormalizer 25)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 25 (infinityPoints (normalInversePoints 25 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_25 (normalInversePoints 25 x)
theorem point_intertwine_26 : ∀ g x, normalPoints 26 (rotationPoints g x)=rotationPoints (conjugate 26 g) (normalPoints 26 x) := by decide +kernel
theorem kernel_intertwine_26 : ∀ g x, normalKernels 26 (rotationKernels g x)=rotationKernels (conjugate 26 g) (normalKernels 26 x) := by decide +kernel
theorem point_conjugacy_26 : ∀ g, pointNormalizer 26*pointRotation g*(pointNormalizer 26)⁻¹=pointRotation (conjugate 26 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 26 (rotationPoints g (normalInversePoints 26 x))=rotationPoints (conjugate 26 g) x
  simpa only [normal_point_right] using point_intertwine_26 g (normalInversePoints 26 x)
theorem kernel_conjugacy_26 : ∀ g, kernelNormalizer 26*kernelRotation g*(kernelNormalizer 26)⁻¹=kernelRotation (conjugate 26 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 26 (rotationKernels g (normalInverseKernels 26 x))=rotationKernels (conjugate 26 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_26 g (normalInverseKernels 26 x)
theorem split_conjugacy_26 : ∀ g j, split g j=split (conjugate 26 g) (normalKernels 26 j) := by decide +kernel
theorem infinity_intertwine_26 : ∀ x, normalPoints 26 (infinityPoints x)=infinityPoints (normalPoints 26 x) := by decide +kernel
theorem infinity_conjugacy_26 : pointNormalizer 26*infinity*(pointNormalizer 26)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 26 (infinityPoints (normalInversePoints 26 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_26 (normalInversePoints 26 x)
theorem point_intertwine_27 : ∀ g x, normalPoints 27 (rotationPoints g x)=rotationPoints (conjugate 27 g) (normalPoints 27 x) := by decide +kernel
theorem kernel_intertwine_27 : ∀ g x, normalKernels 27 (rotationKernels g x)=rotationKernels (conjugate 27 g) (normalKernels 27 x) := by decide +kernel
theorem point_conjugacy_27 : ∀ g, pointNormalizer 27*pointRotation g*(pointNormalizer 27)⁻¹=pointRotation (conjugate 27 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 27 (rotationPoints g (normalInversePoints 27 x))=rotationPoints (conjugate 27 g) x
  simpa only [normal_point_right] using point_intertwine_27 g (normalInversePoints 27 x)
theorem kernel_conjugacy_27 : ∀ g, kernelNormalizer 27*kernelRotation g*(kernelNormalizer 27)⁻¹=kernelRotation (conjugate 27 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 27 (rotationKernels g (normalInverseKernels 27 x))=rotationKernels (conjugate 27 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_27 g (normalInverseKernels 27 x)
theorem split_conjugacy_27 : ∀ g j, split g j=split (conjugate 27 g) (normalKernels 27 j) := by decide +kernel
theorem infinity_intertwine_27 : ∀ x, normalPoints 27 (infinityPoints x)=infinityPoints (normalPoints 27 x) := by decide +kernel
theorem infinity_conjugacy_27 : pointNormalizer 27*infinity*(pointNormalizer 27)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 27 (infinityPoints (normalInversePoints 27 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_27 (normalInversePoints 27 x)
end ArithCoh.Parshin.SwitchLineThickness.Model
