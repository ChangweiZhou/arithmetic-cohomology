# DRR geometric Serre-dual transition, 2026-10-11

Status: new Lean source and axiom-audit candidate on codex/drr-branch. Not kernel-verified on this branch: this environment has no Lean/Lake executable, and no new GitHub Actions run was requested.

Construct the specific dual coefficient theta_ij(z) = g_ij(z)^(-1) * deriv(T_ij)(z) from the ORIGINAL evaluated algebraic frame transition g_ij and the ORIGINAL chart transition T_ij.

File: RequestProject/Archimedean/ComplexFibreSerreDualTransition.lean.

Source establishes six explicit endpoints (pending typecheck): nonvanishing, analytic regularity, self identity, reverse inverse, triple-overlap cocycle, and literal transformation rule for the existing complementary holomorphic section carrier.

The cocycle is genuinely derived from the source theorems g_ij * g_jk = g_ik and deriv(T_ik) = deriv(T_jk) * deriv(T_ij). No desired Serre/GAGA isomorphism or metric comparison is assumed.

Audit source: RequestProject/Verification/ComplexFibreSerreDualTransitionAudit.lean.

Critical gap not closed: identify this analytic cocycle with the analytified frames of the ORIGINAL omegaAdj tensor inverse sheaf, then construct normalized algebraic cup/residue trace and prove its equality with the oriented analytic pairing on actual algebraic classes. H0 GAGA and integral determinant scalar extension remain distinct obligations.

Local verification commands once the Lean environment is available:
    lake build --no-cache RequestProject.Verification.ComplexFibreSerreDualTransitionAudit
    lake env lean RequestProject/Verification/ComplexFibreSerreDualTransitionAudit.lean

Proof escape scan (source): no sorry, admit, axiom or unsafe declaration.