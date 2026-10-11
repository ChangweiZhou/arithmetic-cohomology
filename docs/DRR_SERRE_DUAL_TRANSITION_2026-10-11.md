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
## Exact chartwise Serre cup/wedge covariance

The additional source theorem complexFibreSerreWedgeCoefficient_transition proves, for the ORIGINAL smooth L-valued (0,1)-form omega and ANY ORIGINAL complementary holomorphic section t, that the product of their coefficient families transforms by star(T'_ij) * T'_ij. It is proved from the existing original anti-holomorphic form transition, the complementary holomorphic section transition, and the verified nonvanishing of g_ij, with cancellation g_ij * g_ij^(-1) = 1. No analytic metric and no free scalar enter.

This is a genuine **local integrand covariance** lemma required before the original algebraic cup/residue trace can be compared with analytic integration. It does not itself establish global integration, trace normalization by 2 pi i, sheaf-level canonical identification, H0 GAGA or an integral determinant-line comparison. This new theorem is a source candidate pending Lean typechecking.
