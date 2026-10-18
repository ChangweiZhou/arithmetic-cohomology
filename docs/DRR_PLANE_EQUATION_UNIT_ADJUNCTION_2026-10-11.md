# DRR CP2 — original plane adjunction under a unit change of equation

**Date:** 2026-10-11. **Branch:** codex/drr-branch. **Verification:** Lean source candidate, NOT compiled. Algebraic local milestone only, not the global Mumford/Deligne comparison.

## Original geometry

A Cartier equation is defined only up to an ambient invertible function. The earlier NodeChartUnit sources cover coordinate rescalings, but not this independent change of the lci defining equation. The repository ALREADY constructs the actual ideal conormal I.Cotangent=I/I², its generator [f], conormalFrame f hf, normalFrame f hf, and PlaneAdjunctionIsomorphism.adjunctionEquiv on the genuine ambient determinant tensor normal dual.

The focused source PrincipalConormalNormalDualUnit.lean works for any commutative A, regular f∈A, u∈Aˣ, and D=A/(f); it contains:

1. The quotient-ring version of the actual conormal identity [uf]=ū[f], using the existing generatorMap_mk, not just an R-restricted scalar identity or an assumed line isomorphism.
2. A formula φ([uf])=ū·normalFrame(f,φ) for every functional on the original ideal conormal.
3. The explicit inverse normal-dual reframe φ↦ū⁻¹φ, the cancellation (ū⁻¹φ)([uf])=φ([f]), and uniqueness of the reframed functional.
4. The original two-ambient-unit cocycle: reframing by uv agrees with successive reframings by v and u.

The separate PlaneEquationUnitAdjunction.lean imports the existing original plane adjunctionEquiv and proves candidate endpoints:

5. The ORIGINAL base-changed Kähler relation 1⊗d(uF)=[u]·(1⊗dF) and its image zero under the original first fundamental-sequence map. Leibniz gives d(uF)=u dF+F du; the term F du dies in the quotient even if u depends nontrivially on the ambient variables.
6. On every original pure tensor t⊗φ, inverse normal reframing scales the ORIGINAL adjunction value by ū⁻¹. Evaluating the reframed functional on the actual [uF] instead of [F] exactly cancels this factor, recovering the repo's original adjunctionEquiv_tmul.

These are statements about the actual existing normal dual and original plane adjunction, NOT a newly supplied MumfordIso or metric.

## Exact open boundary

**No Lean/Lake compiler or Mathlib cache was available in this working container.** Neither source has been typechecked or axiom-audited. Both #print axioms files are requests only; no kernel proof receipts are asserted.

The argument does NOT yet construct the full comparison of the separately presented plane ring R[X,Y]/(uF) and R[X,Y]/(F) via their equality-of-ideal quotient equivalence; that complete comparison must include the rescaling of the residue trivialization of the intrinsic Ω module. Nor does it establish étale descent across arbitrary local changes, the global arithmetic-surface cotangent-complex correction, the canonical generic Mumford section and orders, or the true Quillen/Deligne/Faltings metric and arithmetic-degree identity.

## Verification

The exact rational dual-number regression passed 10,000 cases over R=Q[ε]/(ε²), with nonconstant ambient polynomial units c(1+ε(aX+bY+d)), testing F du vanishing modulo F, normal-dual inverses, two-unit cocycle and original adjunction scaling. It is a sanity check only, NOT Lean compilation.

Focused commands in a compatible checkout:

    lake build RequestProject.Mumford.PrincipalConormalNormalDualUnit
    lake env lean RequestProject/Mumford/PrincipalConormalNormalDualUnitAudit.lean
    lake build RequestProject.Mumford.PlaneEquationUnitAdjunction
    lake env lean RequestProject/Mumford/PlaneEquationUnitAdjunctionAudit.lean
    python3 tests/drr_plane_equation_unit_adjunction_regression.py

Next: kernel-compile from the oldest CP2 dependency; then compare genuine quotient/normal/ambient and residue transports for F↦uF, before surface-level étale gluing.
