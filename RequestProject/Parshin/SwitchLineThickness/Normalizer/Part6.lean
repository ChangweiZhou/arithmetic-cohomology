import RequestProject.Parshin.SwitchLineThickness.NormalizerData
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.SwitchLineThickness.Model
theorem point_intertwine_42 : ∀ g x, normalPoints 42 (rotationPoints g x)=rotationPoints (conjugate 42 g) (normalPoints 42 x) := by decide +kernel
theorem kernel_intertwine_42 : ∀ g x, normalKernels 42 (rotationKernels g x)=rotationKernels (conjugate 42 g) (normalKernels 42 x) := by decide +kernel
theorem point_conjugacy_42 : ∀ g, pointNormalizer 42*pointRotation g*(pointNormalizer 42)⁻¹=pointRotation (conjugate 42 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 42 (rotationPoints g (normalInversePoints 42 x))=rotationPoints (conjugate 42 g) x
  simpa only [normal_point_right] using point_intertwine_42 g (normalInversePoints 42 x)
theorem kernel_conjugacy_42 : ∀ g, kernelNormalizer 42*kernelRotation g*(kernelNormalizer 42)⁻¹=kernelRotation (conjugate 42 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 42 (rotationKernels g (normalInverseKernels 42 x))=rotationKernels (conjugate 42 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_42 g (normalInverseKernels 42 x)
theorem split_conjugacy_42 : ∀ g j, split g j=split (conjugate 42 g) (normalKernels 42 j) := by decide +kernel
theorem infinity_intertwine_42 : ∀ x, normalPoints 42 (infinityPoints x)=infinityPoints (normalPoints 42 x) := by decide +kernel
theorem infinity_conjugacy_42 : pointNormalizer 42*infinity*(pointNormalizer 42)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 42 (infinityPoints (normalInversePoints 42 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_42 (normalInversePoints 42 x)
theorem point_intertwine_43 : ∀ g x, normalPoints 43 (rotationPoints g x)=rotationPoints (conjugate 43 g) (normalPoints 43 x) := by decide +kernel
theorem kernel_intertwine_43 : ∀ g x, normalKernels 43 (rotationKernels g x)=rotationKernels (conjugate 43 g) (normalKernels 43 x) := by decide +kernel
theorem point_conjugacy_43 : ∀ g, pointNormalizer 43*pointRotation g*(pointNormalizer 43)⁻¹=pointRotation (conjugate 43 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 43 (rotationPoints g (normalInversePoints 43 x))=rotationPoints (conjugate 43 g) x
  simpa only [normal_point_right] using point_intertwine_43 g (normalInversePoints 43 x)
theorem kernel_conjugacy_43 : ∀ g, kernelNormalizer 43*kernelRotation g*(kernelNormalizer 43)⁻¹=kernelRotation (conjugate 43 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 43 (rotationKernels g (normalInverseKernels 43 x))=rotationKernels (conjugate 43 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_43 g (normalInverseKernels 43 x)
theorem split_conjugacy_43 : ∀ g j, split g j=split (conjugate 43 g) (normalKernels 43 j) := by decide +kernel
theorem infinity_intertwine_43 : ∀ x, normalPoints 43 (infinityPoints x)=infinityPoints (normalPoints 43 x) := by decide +kernel
theorem infinity_conjugacy_43 : pointNormalizer 43*infinity*(pointNormalizer 43)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 43 (infinityPoints (normalInversePoints 43 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_43 (normalInversePoints 43 x)
theorem point_intertwine_44 : ∀ g x, normalPoints 44 (rotationPoints g x)=rotationPoints (conjugate 44 g) (normalPoints 44 x) := by decide +kernel
theorem kernel_intertwine_44 : ∀ g x, normalKernels 44 (rotationKernels g x)=rotationKernels (conjugate 44 g) (normalKernels 44 x) := by decide +kernel
theorem point_conjugacy_44 : ∀ g, pointNormalizer 44*pointRotation g*(pointNormalizer 44)⁻¹=pointRotation (conjugate 44 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 44 (rotationPoints g (normalInversePoints 44 x))=rotationPoints (conjugate 44 g) x
  simpa only [normal_point_right] using point_intertwine_44 g (normalInversePoints 44 x)
theorem kernel_conjugacy_44 : ∀ g, kernelNormalizer 44*kernelRotation g*(kernelNormalizer 44)⁻¹=kernelRotation (conjugate 44 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 44 (rotationKernels g (normalInverseKernels 44 x))=rotationKernels (conjugate 44 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_44 g (normalInverseKernels 44 x)
theorem split_conjugacy_44 : ∀ g j, split g j=split (conjugate 44 g) (normalKernels 44 j) := by decide +kernel
theorem infinity_intertwine_44 : ∀ x, normalPoints 44 (infinityPoints x)=infinityPoints (normalPoints 44 x) := by decide +kernel
theorem infinity_conjugacy_44 : pointNormalizer 44*infinity*(pointNormalizer 44)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 44 (infinityPoints (normalInversePoints 44 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_44 (normalInversePoints 44 x)
theorem point_intertwine_45 : ∀ g x, normalPoints 45 (rotationPoints g x)=rotationPoints (conjugate 45 g) (normalPoints 45 x) := by decide +kernel
theorem kernel_intertwine_45 : ∀ g x, normalKernels 45 (rotationKernels g x)=rotationKernels (conjugate 45 g) (normalKernels 45 x) := by decide +kernel
theorem point_conjugacy_45 : ∀ g, pointNormalizer 45*pointRotation g*(pointNormalizer 45)⁻¹=pointRotation (conjugate 45 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 45 (rotationPoints g (normalInversePoints 45 x))=rotationPoints (conjugate 45 g) x
  simpa only [normal_point_right] using point_intertwine_45 g (normalInversePoints 45 x)
theorem kernel_conjugacy_45 : ∀ g, kernelNormalizer 45*kernelRotation g*(kernelNormalizer 45)⁻¹=kernelRotation (conjugate 45 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 45 (rotationKernels g (normalInverseKernels 45 x))=rotationKernels (conjugate 45 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_45 g (normalInverseKernels 45 x)
theorem split_conjugacy_45 : ∀ g j, split g j=split (conjugate 45 g) (normalKernels 45 j) := by decide +kernel
theorem infinity_intertwine_45 : ∀ x, normalPoints 45 (infinityPoints x)=infinityPoints (normalPoints 45 x) := by decide +kernel
theorem infinity_conjugacy_45 : pointNormalizer 45*infinity*(pointNormalizer 45)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 45 (infinityPoints (normalInversePoints 45 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_45 (normalInversePoints 45 x)
theorem point_intertwine_46 : ∀ g x, normalPoints 46 (rotationPoints g x)=rotationPoints (conjugate 46 g) (normalPoints 46 x) := by decide +kernel
theorem kernel_intertwine_46 : ∀ g x, normalKernels 46 (rotationKernels g x)=rotationKernels (conjugate 46 g) (normalKernels 46 x) := by decide +kernel
theorem point_conjugacy_46 : ∀ g, pointNormalizer 46*pointRotation g*(pointNormalizer 46)⁻¹=pointRotation (conjugate 46 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 46 (rotationPoints g (normalInversePoints 46 x))=rotationPoints (conjugate 46 g) x
  simpa only [normal_point_right] using point_intertwine_46 g (normalInversePoints 46 x)
theorem kernel_conjugacy_46 : ∀ g, kernelNormalizer 46*kernelRotation g*(kernelNormalizer 46)⁻¹=kernelRotation (conjugate 46 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 46 (rotationKernels g (normalInverseKernels 46 x))=rotationKernels (conjugate 46 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_46 g (normalInverseKernels 46 x)
theorem split_conjugacy_46 : ∀ g j, split g j=split (conjugate 46 g) (normalKernels 46 j) := by decide +kernel
theorem infinity_intertwine_46 : ∀ x, normalPoints 46 (infinityPoints x)=infinityPoints (normalPoints 46 x) := by decide +kernel
theorem infinity_conjugacy_46 : pointNormalizer 46*infinity*(pointNormalizer 46)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 46 (infinityPoints (normalInversePoints 46 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_46 (normalInversePoints 46 x)
theorem point_intertwine_47 : ∀ g x, normalPoints 47 (rotationPoints g x)=rotationPoints (conjugate 47 g) (normalPoints 47 x) := by decide +kernel
theorem kernel_intertwine_47 : ∀ g x, normalKernels 47 (rotationKernels g x)=rotationKernels (conjugate 47 g) (normalKernels 47 x) := by decide +kernel
theorem point_conjugacy_47 : ∀ g, pointNormalizer 47*pointRotation g*(pointNormalizer 47)⁻¹=pointRotation (conjugate 47 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 47 (rotationPoints g (normalInversePoints 47 x))=rotationPoints (conjugate 47 g) x
  simpa only [normal_point_right] using point_intertwine_47 g (normalInversePoints 47 x)
theorem kernel_conjugacy_47 : ∀ g, kernelNormalizer 47*kernelRotation g*(kernelNormalizer 47)⁻¹=kernelRotation (conjugate 47 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 47 (rotationKernels g (normalInverseKernels 47 x))=rotationKernels (conjugate 47 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_47 g (normalInverseKernels 47 x)
theorem split_conjugacy_47 : ∀ g j, split g j=split (conjugate 47 g) (normalKernels 47 j) := by decide +kernel
theorem infinity_intertwine_47 : ∀ x, normalPoints 47 (infinityPoints x)=infinityPoints (normalPoints 47 x) := by decide +kernel
theorem infinity_conjugacy_47 : pointNormalizer 47*infinity*(pointNormalizer 47)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 47 (infinityPoints (normalInversePoints 47 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_47 (normalInversePoints 47 x)
theorem point_intertwine_48 : ∀ g x, normalPoints 48 (rotationPoints g x)=rotationPoints (conjugate 48 g) (normalPoints 48 x) := by decide +kernel
theorem kernel_intertwine_48 : ∀ g x, normalKernels 48 (rotationKernels g x)=rotationKernels (conjugate 48 g) (normalKernels 48 x) := by decide +kernel
theorem point_conjugacy_48 : ∀ g, pointNormalizer 48*pointRotation g*(pointNormalizer 48)⁻¹=pointRotation (conjugate 48 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalPoints 48 (rotationPoints g (normalInversePoints 48 x))=rotationPoints (conjugate 48 g) x
  simpa only [normal_point_right] using point_intertwine_48 g (normalInversePoints 48 x)
theorem kernel_conjugacy_48 : ∀ g, kernelNormalizer 48*kernelRotation g*(kernelNormalizer 48)⁻¹=kernelRotation (conjugate 48 g) := by
  intro g
  apply Equiv.ext
  intro x
  change normalKernels 48 (rotationKernels g (normalInverseKernels 48 x))=rotationKernels (conjugate 48 g) x
  simpa only [normal_kernel_right] using kernel_intertwine_48 g (normalInverseKernels 48 x)
theorem split_conjugacy_48 : ∀ g j, split g j=split (conjugate 48 g) (normalKernels 48 j) := by decide +kernel
theorem infinity_intertwine_48 : ∀ x, normalPoints 48 (infinityPoints x)=infinityPoints (normalPoints 48 x) := by decide +kernel
theorem infinity_conjugacy_48 : pointNormalizer 48*infinity*(pointNormalizer 48)⁻¹=infinity := by
  apply Equiv.ext
  intro x
  change normalPoints 48 (infinityPoints (normalInversePoints 48 x))=infinityPoints x
  simpa only [normal_point_right] using infinity_intertwine_48 (normalInversePoints 48 x)
end ArithCoh.Parshin.SwitchLineThickness.Model
