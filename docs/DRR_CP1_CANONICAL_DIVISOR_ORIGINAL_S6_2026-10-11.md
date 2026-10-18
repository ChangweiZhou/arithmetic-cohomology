# DRR CP1 — original canonical-divisor determinant producer

**Date:** 2026-10-11  
**Development:** codex/drr-canonical-divisor-cp1-20261011  
**Base:** codex/drr-branch @ 06439e75a49cc94c213201fb75bacf5e91bbc530  
**Verification status:** Lean source candidate only; no successful pinned Lean/Lake kernel build or transitive axiom report.

## 1. Frozen target and the genuine missing theorem

The arithmetic DRR target is an actual integral, metrized-line isomorphism on an original arithmetic curve, for every invertible sheaf L,

\[
\lambda_\pi(L)^{\otimes12}
\cong \mathcal O(\Delta_\pi)\otimes
\langle\omega_\pi,\omega_\pi\rangle\otimes
\langle L,L\otimes\omega_\pi^{-1}\rangle^{\otimes6}.
\]

The primary Mumford/noether input remains:

\[
\lambda_\pi(\mathcal O_X)^{\otimes12}
\cong \mathcal O(\Delta_\pi)\otimes
\langle\omega_\pi,\omega_\pi\rangle
\]

as a **canonical map of original determinant/Deligne/discriminant lines**, with the correct generic section and finite-prime orders. These statements are **NOT** proved here.

On a smooth generic curve, the existing integral Serre isomorphism λ(ω)≃λ(O) and the determinant cross-effect identify

\[
\langle\omega,\omega\rangle =
\lambda(\omega^2)\otimes\lambda(\mathcal O)\otimes
\lambda(\omega)^{-2}
\quad\leadsto\quad
\lambda(\omega^2)\otimes\lambda(\mathcal O)^{-1}.
\]

Hence the remaining primitive Mumford input is the **canonical exponent-13 comparison**

\[
\lambda(\omega^2)\overset{\mu_{2}}\simeq
\lambda(\mathcal O)^{\otimes13}
\]

on the actual generic determinant lines (plus integral node corrections).
Merely building an isomorphism for a chosen divisor is not yet this
canonical, divisor-independent μ₂.

## 2. New genuine S6 geometric producer

The code is in:

- RequestProject/DRR/MumfordCanonicalDivisorCrossEffect.lean
- RequestProject/DRR/MumfordCanonicalDivisorSquare.lean
- RequestProject/DRR/MumfordCanonicalDivisorCrossEffectClass.lean
- RequestProject/DRR/MumfordCanonicalDivisorRatio.lean

and four paired *Audit.lean files.

Fix the original LCI projective flat relative arithmetic curve C and an
effective relative Cartier divisor D with a *geometric* isomorphism of
original sheaves

\[
h_D:\ \omega_C(-D)\cong\mathcal O_C.
\]

This is a choice of effective canonical-divisor presentation, NOT a
hypothesis about Mumford, determinant cohomology, Picard classes, global
normalization, or a generic comparison scalar. Such a global
presentation is not guaranteed for every arithmetic curve; use it
as a producer where it exists and later establish choice-independence
and descent from rational canonical divisors.

### a. One presentation produces both required sheaf twists

Using the repo's original \`twistDownTensorIso\`,
\`tensorAssocLineIso\`, \`sheafTensorIso\`, and
\`sheafTensorLeftUnitIso\`, the code CONSTRUCTS:

\[
\begin{aligned}
\omega^{\otimes2}(-D)
&\simeq\mathcal O(-D)\otimes(\omega\otimes\omega)\\
&\simeq(\mathcal O(-D)\otimes\omega)\otimes\omega\\
&\simeq\omega(-D)\otimes\omega\\
&\simeq\mathcal O\otimes\omega
\simeq\omega.
\end{aligned}
\]

Thus no independent \`hSquare\` is required.

### b. Two actual nonacyclic Cartier insertion maps

The accepted \`DRR.Divisor.arithmeticInsertion\` is applied twice on
the original S6 complexes, with full H¹ retained:

\[
\begin{aligned}
\lambda(\mathcal O)\otimes Q_1&\xrightarrow{\sim}\lambda(\omega),\\
\lambda(\omega)\otimes Q_2&\xrightarrow{\sim}\lambda(\omega^2),
\end{aligned}
\]

with **actual original finite divisor quotient determinant lattices**

\[
Q_1=\det H^0(D,\omega|_D),\qquad
Q_2=\det H^0(D,\omega^2|_D).
\]

Each source change is made by the original \`arithmeticLambdaIsoMap\`
applied to the original sheaf isomorphism, not to a free-standing
determinant-line premise. The two insertion maps are combined using
the accepted \`PairingMaps.crossEffect\` and normalized using the
accepted \`CriticalPath.unitSerreLambdaEquiv\`.

### c. Native integral ratio map, with NO artificial Mumford map

The new \`originalCanonicalDivisorRatio\` is an ACTUAL constructed
candidate O_K-linear equivalence

\[
\boxed{
\lambda(\mathcal O)\otimes\lambda(\omega^2)^\vee
\;\simeq\;
Q_2^\vee\otimes Q_1.
}
\]

Its four-factor source is canonically reduced using
\`Module.Invertible.linearEquiv\` on the original
\(\lambda(\mathcal O)\) integral module, not a chosen basis.
The elementwise formula is supplied by the existing
\`crossEffect_tmul_insert\`, specialized to the two original
geometric insertion maps.

### d. Independent sign/class regression

The class-level source independently uses the original
\`curveLambda\`, \`curveLambda_congr\`, and
\`lambdaClass_insertion\` to prove

\[
\boxed{
B(\omega,\omega)
=[Q_2]\,[Q_1]^{-1}
\quad\text{in Pic}(\mathcal O_K).
}
\]

This checks the inverse direction of the line-valued map, including
the class-level determinant and Serre signs. It is NOT substituted
for the actual map.

## 3. Exact outstanding CP1 arrows

1. **Native finite norm of the original quotient lines.** Construct
   an actual integral O_K-line isomorphism between
   \(Q_2^\vee\otimes Q_1\) and the dual of the norm-defined
   Deligne pairing of ω along D. Existing \`FiniteNormSquare\`
   builds field-level determinant tensor identities (and a free
   base-ring variant), and \`DRR.Divisor.NormMultiplicative\`
   gives a Picard-class relation. Neither already provides
   the required *integral original quotient-line map* with its
   functorial sheaf/H⁰ comparison.
2. **Choice independence and genuine generic Mumford section.**
   Compare the maps above under change of canonical section/divisor,
   including poles (differences of effective divisors), and recover
   the intrinsic canonical generic map, not just a chosen presentation.
   The exponent-13 identification with the original λ(O) remains
   additional content, not implied by the cross-effect.
3. **Finite vertical/local order of that SAME μ₂/μ_K.** Connect it to
   the accepted original thick-node cotangent determinant and
   discriminant correction; prove ord_v μ_K=δ_v and no residual
   units/signs. Existing node order lemmas compute correction
   factors but not that order of the missing original global section.
4. **Integral global isomorphism; other L; metrics.** Only after
   constructing the original map and its orders, apply the existing
   local-global descent and horizontal iteration, then finish
   arbitrary L and Quillen/Deligne metrized isometry.

## 4. Audit and acceptance criteria

The four new implementation modules are source candidates. The
four paired audits contain \`#check\` and \`#print axioms\` for
each crucial endpoint. There is **no kernel success receipt**.
The repository is pinned to Lean v4.28.0 / Mathlib v4.28.0.
No GitHub Actions run was launched and no minutes consumed.

Do not merge these modules into the active DRR import graph or
claim CP1 completed until a small-import focused \`lake env lean\`
run succeeds for each module, expected axioms are checked,
and the original norm/choice-independence arrows are discharged.
