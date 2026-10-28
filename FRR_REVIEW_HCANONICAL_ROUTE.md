# Detour review: unconditional FRR / hcanonical (read-only, not compiled)

The shortest honest route avoids Arakelov's admissibility theorem entirely. Change the endpoint so that ω enters as the line bundle `omegaAdj C` with its residue metric, not as a Green-metrized divisor `omega_rel`. `hcanonical`, `omega_rel`/`eOmega` and the canonical-divisor question then drop out. What remains is about 3–6k lines, not 20–50k. All size estimates below are conjectures from reading the sources; I did not run lean or lake.

## Why (a) works, and the version that fails

**How the endpoint consumes ω (facts):**
- χ is the Haar χ of O(D), with its λ-norm defined by the fixed insertion fold along `d.support.toList` (`rr/FaltingsRRActualNumericalInfinity.lean:94`, `rr/FaltingsRRActualTerminalFold.lean:76`). So `actualFaltingsRiemannRoch` is a statement about formal divisors. It never needs χ to be unchanged under D ↦ D + div f.
- Of the 11 import-closure files that mention `hcanonical`, only one really uses it. That is `rr/FaltingsRRActualCanonicalResiduePointNorm.lean:171`, applied at one produced chart per point. It turns the Green-word norm of d(t_G) into the residue norm HG⁻¹. All other uses pass the hypothesis through. (`FaltingsRRActualWholeInfinity` only reuses the name for a local degree fact.)
- The vertical step uses `eOmega` only as transport. The real content, deg(ω ⊗ P_V |_V) = −2χ(O_V), is already proved for `omegaAdj` itself (`rr/FaltingsRRVerticalCanonicalPresentationDegree.lean:130`, using `nativeCanonicalRestriction_geometricDegree`, `rr/FaltingsRRVerticalCanonicalCorrection.lean:152`).
- The infinite step's deg ω = 2g−2 comes from S3B: χ(ω) = −χ(O) (`rr/FaltingsRRActualCanonicalDegree.lean:156`). `omega_rel` is only transported there too.

**Consequence (math reasoning, high confidence, not checked by Lean):**
- Faltings' induction uses the metric on ω only through the adjunction isometry O(−P)|_P ≅ ω|_P. For the residue metric of g_A that isometry holds by definition, for every A.
- Admissibility is needed only to write (D, ω) as `I.pair D omega_rel` with an Arakelov divisor, and for invariance under div f. The endpoint needs neither.
- So the line-bundle form is true for every area density A, including genus 0. Taking A = μ_Ar gives Faltings' RR for the Arakelov metric with no admissibility proof.

**What fails:** making `hcanonical` true "by construction" in the divisor form. Defining A from the curvature of the residue metric is circular: g_A depends on A, and finding the fixed point μ_Ar is exactly Arakelov's theorem. There is no definitional shortcut there.

**What is lost in the line-bundle form:**
- The class-level statement in the Arakelov divisor group (needs admissibility plus a canonical divisor).
- The μ_Ar instance needs μ_Ar packaged as a `ComplexFibreSmoothAreaDensity`. That requires strict Bergman positivity, which is base-point freeness of ω for g ≥ 1. It is optional.

## Ranked plan

**R1 (do this): line-bundle Faltings RR for every A**
1. **Settle chart independence first** (genuinely new, 1–3k lines, main risk). The needed statement is `hcanonical`'s right-hand side with `omega_rel` removed: the absolute value of the chart evaluation of `actualSectionDifferentialEquiv … s`, times `exp(−originalGreenCanonicalResidueLog …)`, does not depend on the refined chart (i,a,r,k,b,h,q) or on the principal subchart.
   - Already available: q-independence is `rfl` (`RequestProject/Archimedean/ComplexFibreNormalizedNestedAdjunction.lean:380`); the residue-log chart covariance (`RequestProject/Faltings/Calculus/Theorem1OriginalGreenResidueCovariance.lean:62`); the conormal basis-change lemmas (`ConormalWedgeBasisChange.lean:29,38`).
   - Missing: a proof that the local adjunction isomorphisms glue across (i,a,r,k,b). `PrincipalAdjunctionKappa.lean` says explicitly that no such independence is asserted.
   - This is needed for honesty, and it is also the one thing that could make `hcanonical` false even for μ_Ar.
2. **Residue norm on ω** (about 300–600 lines). Define it by the chosen chart:
   ```lean
   def actualRRResidueCanonicalPointNorm (w) (q : ComplexRationalPoint C₀ w.embedding) :
     GeometricComplexPointFibre (complexLine C₀ w.embedding (omegaAdj C)) q.val → ℝ
   theorem actualRRResidueCanonicalPointNorm_chart (…binders of actualRRCanonicalDivisorPresentationAt…) (s) :
     actualRRResidueCanonicalPointNorm … p (geometricComplexPointSection _ p.val W hp s) =
       ‖complexFibrePrincipalChartKaehlerEvaluation … 0 hzero
          (actualSectionDifferentialEquiv C w.embedding i a r k b h hSmooth q W hW hRange s)‖ *
       Real.exp (-originalGreenCanonicalResidueLog C₀ w.embedding hSmooth P A hConnected p)
   ```
   The `_chart` lemma is just step 1 restated.
3. **Canonical functional and quadratic** (about 100 lines, new):
   ```lean
   def rrQuadraticFun (I : AdditiveIntersection D) (κ : D →+ ℝ) (chiO : ℝ) (d : D) : ℝ :=
     (I.pair d d - κ d) / 2 + chiO
   def actualRRCanonicalResidueDegree : Divisor →+ ℝ
   ```
   The functional sends (d, r) to Σ_p d_p·ωdeg(p) + (2·h¹(O_K) − 2)·archFibreMass r, where:
   - for a horizontal p, ωdeg(p) is the Arakelov degree of ω|_p with the residue metric;
   - for a vertical p, ωdeg(p) is the native restriction degree of `omegaAdj C` times log N(v).
4. **Rewire the horizontal files** (about 1–2k lines of mostly deletions). Replace the Green-word metric plus `hcanonical` with the residue norm in:
   - `FaltingsRRActualCanonicalResidueMetric` (the `:266` lemma loses its hypothesis; the `Theorem1OriginalGreenJetResidue.lean:76` jet-residue lemma supplies HG⁻¹);
   - `…ResiduePointNorm`, `…ResidueEvaluation`, `…ResidueRepresentative`, `…ResidueFrame`;
   - `FaltingsRRHorizontalAdjunctionProductFormula` (121 lines; the finite part `originalAdjunctionCanonicalScalar_logNormProduct` is already proved);
   - `…HorizontalCanonicalRestrictionIntersection`, `…HorizontalQuadraticHead`.
5. **Vertical and infinite steps** (about 200 lines): remove `eOmega` and use the omegaAdj-level lemmas cited above.
6. **Endpoint:**
   ```lean
   theorem actualFaltingsRiemannRoch_residue (σ) (hGI) (D : Divisor) :
     χ D = ((I).pair D D - actualRRCanonicalResidueDegree … D) / 2 + χ 0
   ```
7. **Unchanged and still blocking:** the `sorry` in `actualRRAdjunctionCanonicalScalar_residueDet` (`rr/FaltingsRRActualCanonicalResidueDeterminant.lean:103–108`), restated with the residue matrix. It is the only `sorry` in the endpoint's closure, and Faltings RR is not proved while it stands. Its content does not depend on `hcanonical`; it is the direct-adjunction step from `FRR_ADJUNCTION_DECISION.md`. I did not size it.

**R2 (optional, later): the old divisor form as a corollary**
```lean
theorem actualRRCanonicalResidueDegree_eq_pair (omega_rel eOmega) (hcanonical) :
  ∀ D, actualRRCanonicalResidueDegree … D = (I).pair D omega_rel
```
This is mostly existing proof content. Discharging `hcanonical` itself still costs canonical-divisor existence, Bergman positivity and Arakelov admissibility (the 15–40k-line part). It is not on the critical path.

**R3: the μ_Ar instance only.** Prove strict Bergman positivity (2–5k lines) and instantiate R1 at A := μ_Ar. Already available: `complexFibreCanonicalBergmanDensity_nonneg`, `_smooth`, `_transition`, `_integral_one`, and `_pos_iff` (positivity iff some holomorphic form is nonzero at z) in `ComplexFibreCanonicalBergmanDensity.lean:58–102`. Missing: base-point freeness, which needs RR on X_σ. Admissibility is not needed.

## (b) What already exists
- **HEAD:** Green function, residue log (`OriginalGreenCanonicalResidueLogCore.lean:61`), residue covariance, jet residue, compactness (`ComplexFibreCompact.lean:155`), holomorphic ⇒ locally constant (`ComplexFibreScalarHolomorphicConstants.lean:83,95`), analytic Serre pairing. Only H⁰ injectivity is proved for GAGA (`M5GagaOmega.lean:50`).
- **No admissibility, Arakelov-theorem or μ_Ar result anywhere.** `M5ArakelovGreen.lean` is named input, not a proof.
- **`origin/jorgenson/branch`:** `RequestProject/Jorgenson/ForwardArakelovGreen.lean` (141 lines) is an abstract L² spectral Green function: weak equation, uniqueness, symmetry in the spectral sense, and the norms (7.2)/(7.3) as definitions. It has no pole, regularity or admissibility content, so it is not usable here. The other Jorgenson hits are model computations (elliptic, sphere). The analytic Serre and GAGA files are on HEAD, not on that branch.

## (c) `hConnected` from `hGI` (new, about 1–3k lines, conjectural route)
```lean
theorem complexRationalPoint_preconnected (C : ProjectiveFlatRelativeCurve K) (σ) (hSmooth)
  (hGI : GeometricallyIrreducible (genericFibreMap C)) : PreconnectedSpace (ComplexRationalPoint C σ)
```
Argument: suppose X^an = U ⊔ V with both open, and pick x ∈ U.
1. The complex-point insertion sequence gives χ(N(x)) = χ(N) + 1 (`ComplexPointCohomologyInsertion.lean:70–166`). So h⁰(O(nx)) ≥ 2 for large n, giving a section f independent of 1.
2. f is holomorphic on the compact V, hence constant on V (existing lemma).
3. Then f − c·1 vanishes at infinitely many points. On the integral curve X_σ that forces f − c·1 = 0, a contradiction.

Still to build: O(x) on X_σ (the inverse of the ideal sheaf of a smooth point), integrality of X_σ from `hGI` + `hSmooth` (no such lemma found), and the fact that a nonzero section has finitely many zeros. Avoid H⁰-GAGA surjectivity and the monodromy argument.

## (d) Canonical divisor existence (∃ `omega_rel`, `eOmega`)
R1 does not need it. If R2 is ever wanted: take a rational section s of ω and use `div s` built from the prime ideal sheaves (`rr/FaltingsRRActualSignedDivisorLines.lean:557–632`). This needs regular local rings of dimension ≤ 2 to be UFDs, or a direct Cartier argument. Nothing in the repo does this; I did not verify whether current Mathlib has it. Estimate 3–8k lines.

## Detours to avoid
- Arakelov admissibility: Hodge theory on H¹, joint regularity of g(x,y), ∂∂̄ on X×X, restriction to the diagonal.
- Any "define A from the residue curvature" fixed-point construction.
- Bergman strict positivity, unless the μ_Ar instance is explicitly wanted.
- Canonical Weil divisors, UFD theory, and `eOmega` transport.
- A separate genus-0 route (R1 covers it).
- Porting the Jorgenson spectral Green function.
- H⁰/H¹ GAGA surjectivity for connectedness.
- Theta or δ machinery.
- Class invariance of χ or independence of the support word (needed only for the class-level form, and probably only for μ_Ar).
- Anything from the abandoned Serre-trace cluster.

Order: settle chart independence first (R1 step 1), then the residue-determinant `sorry`, then the rewiring, then `hConnected`.