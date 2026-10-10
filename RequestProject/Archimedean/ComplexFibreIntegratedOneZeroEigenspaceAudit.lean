import RequestProject.Archimedean.ComplexFibreIntegratedOneZeroEigenspace

/-!
Focused original-operator zero eigenspace audit. This imports *only* the
existing accepted analytic/Hodge modules plus the new zero-mode theorem.
No positive-spectrum drafts and no Quillen interface.
-/

open ArithCoh.Archimedean

#check @complexFibreIntegratedWeakOneLaplacianEigenspace_zero_eq_orthogonal
#check @complexFibreIntegratedWeakOneLaplacianEigenspace_zero_finiteDimensional

#print axioms complexFibreIntegratedWeakOneLaplacianEigenspace_zero_eq_orthogonal
#print axioms complexFibreIntegratedWeakOneLaplacianEigenspace_zero_finiteDimensional
