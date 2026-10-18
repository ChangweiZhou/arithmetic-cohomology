# GAGA original-H1-to-analytic-Serre functional (2026-10-11)

**Status: Lean source candidate on the retained DRR branch; not locally kernel-checked.**

File: `RequestProject/Archimedean/GagaActualSerreFunctional.lean`.
Axiom audit source: `RequestProject/Verification/GagaActualSerreFunctionalAudit.lean`.

Unlike the old `SerreGagaPairingData` interface, this source *constructs*
an actual map with the true analytification/Ext-induced H1 linear map:

```
H¹_alg(C_σ,L) --> H¹_hol(C_σ,L) --> (Comp(C_σ,L))*
```

The second arrow is the previously main-audited perfect analytic
Serre pairing imported into DRR at `1f6ab965`.
The theorem `gagaActualSerreFunctional_eq_twoI_inner` states its
`2 * Complex.I` pairing value explicitly; the oriented integral
theorem identifies that value with the old smooth-wedge integral.
The injective/surjective iff theorems show that perfectness of the
analytic pairing does **not** falsely imply H1 GAGA.

Local checks: no Lean compiler/Lake binary in the sandbox; all source
delimiter pairs balanced and no explicit proof escapes.
The focused command, when a Lean toolchain is available, is:

```bash
lake build --no-cache RequestProject.Verification.GagaActualSerreFunctionalAudit
lake env lean RequestProject/Verification/GagaActualSerreFunctionalAudit.lean
```

## Exact remaining geometric content

1. Construct from the **actual** dualizing sheaf and frames the
   isomorphism Comp(C_σ,L) = H0_hol(C_σ, ω⊗L^-1), including
   Jacobian/line transition and the sign convention.
2. Construct the algebraic geometric cup product and residue trace
   pairing H1_alg(L) ⊗ H0_alg(ω⊗L^-1) → ℂ, prove perfectness and
   show the **same** original evaluation map carries cup to
   wedge and trace to the oriented 2i integral.
3. Prove H0 algebraization (dual coefficients and L) from actual
   geometry; current finrank equality inputs remain open.
4. Only then finish the pre-existing inverse-transpose GAGA and
   determinant-line theorems, and construct the scalar extension
   from the integral S4/S6 determinant line into the complex
   algebraic determinant before composing analytic GAGA.
   
Neither an integral-analytic determinant-line equivalence nor
Quillen/Faltings isometry is claimed in this source candidate.
