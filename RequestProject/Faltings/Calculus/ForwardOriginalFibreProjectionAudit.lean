import RequestProject.Faltings.Calculus.ForwardOriginalFibreProjection

/-!
# Narrow source-specific fibre projection audit

Run only after the upstream per-file forward modules build under
Lean 4.28 / pinned Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365.
Each invocation must be limited to 280s. No Actions jobs launched.

timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardOriginalFibreProjection.lean
timeout 280s lake env lean RequestProject/Faltings/Calculus/ForwardOriginalFibreProjectionAudit.lean

These declarations and `#print axioms` are a VERIFICATION QUEUE.
Their presence does not certify elaboration or kernel correctness.
-/

#check ArithCoh.Faltings.Calculus.originalHorizontal_fibreAffinePullbackIso_firstProjection
#check ArithCoh.Faltings.Calculus.originalHorizontal_fibreTensorSpecIso_firstProjection

#print axioms ArithCoh.Faltings.Calculus.originalHorizontal_fibreAffinePullbackIso_firstProjection
#print axioms ArithCoh.Faltings.Calculus.originalHorizontal_fibreTensorSpecIso_firstProjection
