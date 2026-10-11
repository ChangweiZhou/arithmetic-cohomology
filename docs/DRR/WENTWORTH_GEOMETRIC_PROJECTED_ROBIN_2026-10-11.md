# Wentworth §3 — geometric projected Robin solver / exact deficiency decomposition

Date: 2026-10-11. Based on codex/wentworth-branch after geometric constant-mode graph and exact closed shifted-range source candidates.

## Actual operator construction

Take the canonical *minimal closed* real exterior DtN graph G ⊂ E × E from the original compact-surface harmonic exterior, with E its true real Haar-L² circle space. The original Green identity gives nonnegative pairing. The previously derived closed-range result and full product graph bound

    ‖(u,n)‖ ≤ ‖u+n‖

allow construction of a continuous linear equivalence (u,n) ↦ u+n from G onto its ACTUAL CLOSED shifted range R (not onto E).

Orthogonally project any f∈E onto R, then invert within R:

    p_f := (graphSum|G)^(-1) P_R f ∈ G,
    r_f := f - graphSum(p_f) ∈ R^⊥.

The proposed Lean source establishes (conditional on compiling all existing producer modules):

* exact projected equation: graphSum(p_f)=P_R f;
* uniform strong graph estimate ‖p_f‖≤‖f‖;
* residual orthogonality ⟨r_f, u+n⟩=0 for all (u,n)∈G;
* in the *actual original exterior operator*, r_f lies in dom(T*) and T*r_f=-r_f;
* the original geometric constant pair (e₀,0) forces ⟨r_f,e₀⟩=0.

This is a newly CONSTRUCTED best-approximate Robin solver, rather than merely a named conditional surjectivity criterion. The defect is the sole obstruction to exact solvability.

## Immediate genuine PDE gate

The remaining theorem is r_f=0 for every f∈E. It cannot be obtained from graph closure, positivity or L² density of input traces alone. Prove that any negative-one adjoint eigenvector belongs to the minimal closed graph via geometric elliptic regularity and **normal-trace convergence in the graph norm**; alternatively build the distinguished Friedrichs exterior realization and identify its core with the original smooth harmonic DtN graph. Do NOT identify the separately constructed global Dolbeault weak resolvent with this exterior Robin inverse: the former includes interior energy and does not encode the exterior-only boundary form.

After exact Robin solvability the path returns to actual geometric DtN versus two-sided Fourier comparison, Wentworth Prop. 3.5 and BFK determinant gluing.

## Proof and CI status

Source-level Lean candidates, one generic small-import module, one original-geometric consumer and a focused recursive-axiom audit. NO local Lean toolchain or Mathlib cache; no build run; no assertion of kernel certification. GitHub Actions are deliberately skipped.
