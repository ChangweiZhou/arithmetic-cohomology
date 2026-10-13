import RequestProject.DRR.Divisor.OriginalKernelTensorMultiplication
import RequestProject.DRR.Divisor.OriginalIdealSwapComparison

/-!
# DRR Round 16: kernel inclusion is actual sheafified multiplication

This deliberately audits the ORIGINAL geometric `twistDownTensorIso`
and its actual kernel inclusion, the sheafification-adjunction mate,
the exact original multiplication on pure sections, and the
presheaf-to-sheaf symmetry identification.

These probes were NOT executed and no Lean compile occurred.
-/

#print axioms ArithCoh.DRR.Divisor.originalIdealPresheafSwap_eq_braiding
#print axioms ArithCoh.DRR.Divisor.canonicalSheafTensorSwap_originalCartier
#print axioms ArithCoh.DRR.Divisor.originalIdealActionSheaf
#print axioms ArithCoh.DRR.Divisor.twistDownTensorIso_homEquiv
#print axioms ArithCoh.DRR.Divisor.originalIdealActionSheaf_tmul
#print axioms ArithCoh.DRR.Divisor.twistDownTensorIso_comp_originalKernelInclusion
