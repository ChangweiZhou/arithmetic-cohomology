# DRR: exact original cotangent-sheaf frame / Serre-dual transition comparison

Status: newly authored Lean source candidate on `codex/drr-branch`, not yet checked by a local Lean compiler in this session.

Source: `RequestProject/Archimedean/ComplexFibreActualCotangentSerreComparison.lean`.

Unlike an abstract isomorphism or a hypothesis containing the target equation, this theorem **produces** a common affine principal refinement and TWO actual Kähler sheaf frames from the previously main-audited `complexFibreGlobalTransition_exists_cotangentSheafFrames`. It then identifies the original evaluated Kähler frame coordinate times the inverse of the original L-frame transition `g_ij` with the already constructed `complexFibreSerreDualTransition C σ hSmooth L i j z`.

The original restricted line-subordinate charts use exactly the same coordinate and inverse functions as the global charts at `i.center` and `j.center`. Hence the derived Jacobian agrees definitionally with the analytic derivative in the earlier GAGA Serre multiplier.

The major mathematical gap is now more precisely **sheaf-level comparison with the actual integral `omegaAdj ⊗ lineInverse`**, not construction of Kähler differential frames or the analytic Jacobian: the original global conormal/ambient adjunction frames must be compared with the imported complex Kähler sheaf after the actual base change.

Still open and not asserted here: that global adjunction comparison, algebraic cup/residue-trace compatibility (with exact `2πi` normalization), GAGA H0 dimension equalities, scalar extension of the integral S4/S6 determinant line, and the Quillen isometry.

Focused verification (when Lean/Lake are accessible):
    lake build --no-cache RequestProject.Verification.ComplexFibreActualCotangentSerreComparisonAudit
    lake env lean RequestProject/Verification/ComplexFibreActualCotangentSerreComparisonAudit.lean

Source scan: no sorry, admit, axiom or unsafe declaration. This is not a substitute for compilation.