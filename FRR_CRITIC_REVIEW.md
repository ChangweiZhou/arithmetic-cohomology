# Critic review: `faltingsRiemannRoch` and FRR_ROADMAP_NOETHER.md

Date 2026-10-30. Branch `claude/gifted-allen-66nogn`, HEAD `4377e487a`, clean tree. This was a read-only pass. The only
compile check was one scratch file (`#check` and `#print axioms`), run through `tl.sh` and then deleted.
Tags: **[V]** means verified (I read the code, ran the check or ran the grep). **[S]** means suspected, or argued on
paper without being formalized.

## 0. Bottom line

- **Soundness hygiene is clean [V].** The theorem's axioms are the standard three. The import closure has no
  `axiom`, `sorry` or kernel bypass.
- **The statement compiles and is not vacuous, but it proves less than "Faltings–Riemann–Roch".** χ is the arithmetic
  degree of det RΓ(O(D)). Its λ-norm, however, is *defined* by insertion along one word, starting from a free ν0. The proof
  uses only three facts about the Green kernel: symmetry, positivity and its local log form. Nothing Arakelov-specific is
  used (no μ_Ar, no admissibility, no Theorem 1).
- **The roadmap has a sign error in the Noether chain.** It also has a spurious [K:ℚ] factor and missing place
  weights. Its plan "state Noether for every δ" would reproduce the tautology the roadmap itself warns against.

## 1. What was verified

1. `#check @…faltingsRiemannRoch` matches the claimed statement. There are no Prop hypotheses besides those listed:
   hregular, hdim, hSmooth, P, A, ν0, hν0Hom, hν0Pos, omega_rel, eOmega, σ and hGI. The divisor types are printed as
   `actualRRDivisor✝`, i.e. **private** (see S5).
2. `#print axioms` gives [propext, Classical.choice, Quot.sound] for `faltingsRiemannRoch`,
   `actualRRTraceFrameCartierFactors_holds`, `complexFibre_exists_finite_frame_partition` and
   `complexFibreSmoothAreaDensity`.
3. Import closure, computed from the import lines: 2072 local files, about 280k lines (502 in rr/, 1570 in
   RequestProject/).
   - There is no `axiom`, `sorry`, `sorryAx`, `admit`, `implemented_by`, `@[extern]`, `unsafe`, `native_decide`,
     `ofReduceBool` or `debug.skipKernelTC` in code. The only matches are English words in comments.
   - The `set_option`s used are autoImplicit, maxHeartbeats (up to 12.8M; the lib default is 8M), synthInstance,
     quotPrecheck, stderrAsMessages, maxRecDepth, Elab.async, maxErrors and cleanup.letToHave. None of them weakens
     the kernel.
   - About 70 files contain `run_cmd`, `#eval` or `elab`. None calls `addDecl`, `setEnv`, `modifyEnv` or
     `*WithoutChecking`; they only log.
4. Every closure module has an `.olean`. One olean predates its source mtime:
   `rr/FaltingsRRVerticalGenericMapReadback.lean`. Its content equals HEAD, and lake uses hashes, so this is probably
   harmless (nit N1).
5. I read the definitions behind every symbol in the statement. Answers are in §6.

## 2. Blocker (for the headline claim, not for soundness)

### B1. The theorem is a divisor-level identity for an insertion-defined λ-norm, not Faltings' Theorem 3 for his metric

**Evidence [V]:**
- χ' = `actualRRGreenHaarChi` (rr/FaltingsRRActualNumericalInfinity.lean:94). It is `originalPointNormHaarChi`
  (RequestProject/Faltings/OriginalPointNormHaarDensityContinuation.lean:247) evaluated on `actualRRGreenLambdaNorm`
  (…NumericalInfinity.lean:63).
- `actualRRGreenLambdaNorm` is exp(−r_w·χ_K(D)) times `actualRRFiniteSignedNorm` (rr/FaltingsRRActualFiniteSignedNorm.lean:257).
  That is the fold `actualRRFiniteSignedNormList` (:234) over `d.support.toList`, starting from ⟨ν0, …⟩.
  - Horizontal steps transport the norm through the insertion isomorphism, using the Green fibre metric.
  - Vertical steps pull the norm back along O(V)|_{X_σ} ≅ O.
- The Haar formula itself is a correct arithmetic degree of λ = det H⁰ ⊗ (det H¹)⁻¹. It includes both torsion
  cardinalities and the normalization deg Ô_K = 0. So χ really is deg of det RΓ, but for a norm that is *built from*
  Faltings' axioms (ii) and (iii) along one word.
- Faltings' Theorem 1 is not formalized: consistency over all words, invariance under isometries (axiom (i)),
  uniqueness, and the normalization (iv).

**The rr/ layer uses almost nothing about the Green function [V, by grep over the 502 rr/ files].** The only Green
facts it references are:
- `complexFibreMultiplicativeGreen` and `complexFibreNormalizedLogPotential` (as definitions);
- `complexFibreMultiplicativeGreen_pos`, `_apply_of_ne` and `_reciprocity`;
- `complexFibreNormalizedLogPotential_reciprocity`;
- `complexFibreLogRegularPart_continuous`.

Green's equation (`complexFibreChosenLogSmoothCorrection_laplacian`) and the normalization
(`complexFibreNormalizedLogPotential_integral`) are used only inside RequestProject/Archimedean, to prove reciprocity.
Consequently the theorem would hold verbatim for **any** symmetric, positive kernel with the local form |z|·e^{−R}
(`complexFibreMultiplicativeGreen_chart_eventuallyEq`).

**For A ≠ μ_Ar, χ is not an invariant of the hermitian line bundle [S, paper argument].** Write div̂f for the principal
Arakelov divisor, and assume (div̂f, ·) = 0 (this needs Green's equation and the product formula).
- The theorem then gives χ(D + div̂f) − χ(D) = −½ κ_ω(div̂f).
- Here κ_ω(div̂f) = Σ_w ε_w Σ_x n_x h(x), with h = log(‖·‖_{Green, O(K)} / ‖·‖_res). This equals ∫ log|f|² dd^c h.
- It vanishes for all f iff c₁(ω̂_res) = (2g−2)μ_A, i.e. iff A is Arakelov's μ_Ar.
- So "the theorem holds for every A" is a symptom that χ is not Faltings' χ. It is not a generalization.

**Why it matters.** Faltings' Theorem 3 concerns χ(L) for admissible hermitian L with the Theorem-1 metric. What is
formalized is Faltings' §4 derivation of RR from axioms (ii) and (iii), along a fixed word, for an arbitrary
log-singular kernel G_A. That derivation is real work: vertical increments, horizontal insertion, finite residue
duality and arithmetic adjunction. But it is not the theorem as claimed.

**Fix:**
1. Re-word FRR_STATUS and README as follows: "divisor-level RR for the insertion-defined λ-norm (axioms (ii) and
   (iii) along the support word), for every smooth area density. Identification with Faltings' Theorem-1 metric is
   open. It needs A = μ_Ar (M3), admissibility (M4), isometry invariance (M5b) and the normalization (iv) (M6)."
2. Put the same warning in the docstring of `actualRRGreenHaarChi`.
3. Add the cheap corollaries from M4 below.

## 3. Serious

### S1. The hypothesis set has no Lean inhabitant, and omega_rel/eOmega are uninstantiated
- **Evidence [V]:** rr/FaltingsRRFinalTheorem.lean:40–42. No definition anywhere produces a divisor with
  O(D) ≅ `omegaAdj C` (M2 is open).
- **Evidence [V]:** `p1SerreLCICurve` (RequestProject/SerreLambda/P1SerreGeometricSetup.lean:60) shows that the
  curve type is inhabited. But hregular, hdim, hSmooth, hGI and `IsIntegral` are proved for no concrete curve.
- **Why it matters.** Mathematically the bundle is satisfiable: X is regular, so ω ≅ O(div s). Still, nothing in Lean
  certifies that the joint hypotheses are consistent. κ_ω is defined only relative to the auxiliary pair.
- **Fix:**
  - Run M2.
  - Before that, add a smoke test on P¹_{O_K}: prove the hypotheses, take omega_rel = −2·[∞], and build eOmega from
    the existing `omegaAdj ≅ O(−2)` comparison.
  - Instantiate `faltingsRiemannRoch` there.

### S2. `omegaAdj` is an "adjunction candidate", not a proved dualizing sheaf
- **Evidence [V]:**
  - RequestProject/RelativeCanonical/OriginalRelativeAdjunctionLineCore.lean:63–65 defines
    `omegaAdj := det N_{X/P} ⊗ i^*omegaPN`.
  - Its docstring says "Its intrinsic comparison is still required". Line 19 says "Embedding independence … not
    asserted".
  - `omegaPN` is *defined* as O(−N−1) (ProjectiveCanonicalLineCore.lean:12), not as Ω^N_{P^N}.
- **Mitigation [V].** χ, (D·D) and χ(0) do not involve ω. So the theorem itself forces
  κ_ω(D) = D·D − 2(χ(D) − χ(0)). Numerically ω is pinned down, and κ_ω is independent of (omega_rel, eOmega) as a
  corollary.
- **Why it still matters.** Noether (M6) needs the integral trace H¹(X, ω) ≅ O_K, i.e. relative duality for *this*
  ω. Per the addendum, nobody owns that.
- **Fix:** state κ_ω independence and embedding independence as theorems. Give LCI relative duality an owner and a
  milestone.

### S3. Roadmap: the Noether chain has a sign error, so as written it cannot produce N12 [S, paper check]
- **Evidence:** FRR_ROADMAP_NOETHER.md:28, :53–54, :58 and d4 (:181–185).
- **The derivation:**
  - The roadmap uses λ(ω²) ≅ λ(ω)^{13} ⊗ O(−Δ). A section μ of λ(ω²) ⊗ λ(ω)^{−13} therefore has a **pole** along Δ:
    ord_p μ = −δ_p, not +δ_p.
  - From deg = Σ ord_p log Np − Σ log‖μ‖ with ord_p = −δ_p, step 1 as written
    (χ(ω̂²) = 13χ(ω̂) − Σδ_p log Np − Σ log‖μ‖) is correct.
  - But steps 2 and 3 then give 12χ(ω̂) = ω̂² + Σδ_p log Np + Σ_σ log‖μ‖_σ.
  - So AN must read **log‖μ‖_σ = δ(X_σ) − 4g log 2π**. The roadmap writes −log‖μ‖.
  - Taken literally, the chain yields 12 deg = ω̂² + Σδ_p log Np − Σδ + 4g[K:ℚ] log 2π.
- **Why it matters.** M7 takes AN as a hypothesis. A wrong sign makes the input Props jointly unsatisfiable, and the
  conditional theorem vacuous.
- **Fix:** use s = μ⁻¹ ∈ λ(ω)^{13} ⊗ λ(ω²)^{−1} ≅ O(Δ), with ord_p s = δ_p and AN: −log‖s‖_σ = δ(X_σ) − 4g log 2π.
  Then 13χ(ω̂) − χ(ω̂²) = Σδ_p log Np + Σ_σ (δ − 4g log 2π), which gives N12. Add a g = 1 consistency check
  (Δ-modular form, N13) before freezing d4.

### S4. Roadmap: "Noether for every δ satisfying an interface" is vacuous or tautological
- **Evidence:** d5 (:190–199), M5 risk (:269–270), M7 (:280–289).
  - `FaltingsDeltaSpec.δ` is a free field. Its only constraint is `theta`.
  - Per :197, `theta` cannot even be stated without M5(c), which is research-scale.
  - The M7 proof never uses `theta`. δ appears only in `MumfordNormFormula` (a hypothesis) and in the conclusion.
- **Why it matters.** `faltingsNoether_of_inputs` is then just "AN ∧ Mumford ⇒ Noether". This is the "δ := Mumford
  defect" tautology that §(c) row "Faltings δ" forbids, re-entering through a hypothesis.
- **Further inconsistency:** d4 refers to a global `faltingsDelta σ`, while d5 makes δ a field.
- **Fix:**
  - Call M7 a *reduction*, not Noether.
  - Make `MumfordNormFormula` take `S` explicitly.
  - Require (a) a uniqueness lemma (`theta` determines δ) and (b) at least one instance, e.g. g = 1, before calling
    any version "Noether".

### S5. Roadmap: hidden dependencies and ownership gaps
- **Ownership is inconsistent.**
  - Semistability is UNOWNED per the addendum (:353).
  - But table (c) (:125), M8 (:293) and d4's `[Semistable C]` still assign it to the Deligne session. No `Semistable`
    predicate exists anywhere.
  - M6 (:275) says relative duality is "consumed by import from the Deligne session". The addendum (:354) says the LCI
    case "stays on our side", but no milestone owns it.
  - Mumford for g ≥ 2 is research-level with no owner or date (:349).
  - The owner of AN is "decided at M7".
- **Missing dependencies:**
  1. **Step 3 needs H¹(X, ω) to be torsion-free.** Duality gives H¹(ω) ≅ O_K ⊕ Ext¹(H¹(O_X)_tors, O_K). Torsion-freeness
     holds for reduced or semistable fibres, but neither d4 nor M6 lists it.
  2. **AN is a statement about Faltings' metric.** It holds for the fold norm only if the fold equals that metric. That
     needs A = μ_Ar (M3), M4, ν0 fixed by (iv), and independence of the choice of omega_rel (d3.isometry). M5(a,b) are
     scheduled after M6 and treated as optional for Noether.
  3. **d3.isometry is false unless A = μ_Ar and ω̂_res is admissible (B1).** M5(b) lists "Weil reciprocity" instead and
     omits the dependency on M4.
  4. **No path from the regular semistable X to M̄_g, or to an integral Mumford isomorphism for semistable families.**
     The Deligne side has only smooth P1Covers.
- **Fix:** rewrite table (c) and M6–M9 from the addendum. Add milestones for "LCI relative duality and H¹(ω) ≅ O_K"
  and for "Semistable predicate and δ_p". Make M4 a prerequisite of M5(b).

### S6. Roadmap: wrong constants in the M7 conclusion
- **Evidence:** :288 reads "12·faltingsHeight·[K:ℚ] = … + Σ_σ S.δ σ − 4g[K:ℚ] log 2π".
- **The problems:**
  - d5 (:195) defines `faltingsHeight` as an *unnormalized* Arakelov degree, so the factor [K:ℚ] is spurious. Compare
    N12, "12 deg det π_*ω".
  - `S.δ : InfinitePlace K → ℝ` is summed without the weight ε_w, which is 2 at complex places.
  - N4 (:41) likewise mixes "Σ_σ" over embeddings with ε_σ.
- **Fix:** sum Σ_w (w.mult) δ_w and drop the [K:ℚ] factor. Alternatively, define the normalized h_F explicitly in
  d5 and pin it in one place.

### S7. The statement depends on private names reached through `mkPrivateNameCore`
- **Evidence [V]:**
  - `actualRRPrime`, `actualRRDivisor` and `actualRRDivisorSheaf` are `private` (rr/FaltingsRRActualSignedDivisorLines.lean:28, :542, :632).
  - The final theorem reaches them through the `frLines%` macro (FaltingsRRFinalTheorem.lean:15–17).
  - Across the closure there are 1439 `mkPrivateNameCore` uses in 279 files.
  - `actualRRPrime` is re-declared verbatim, privately, in 3 more files: DistinctPrimeMeeting:25,
    NativeCycleAffine:25 and VerticalGeometricDegree:24.
- **Why it matters.**
  - Downstream code (Noether, the d1–d5 instances) cannot name the statement's types normally.
  - Renaming or moving a module silently changes the private-name mangling.
  - The four duplicate abbrevs are the "duplicate definition of one object" pattern, held together only by
    definitional unfolding.
- **Fix:** make one public `ArithCoh.Faltings.RR.Prime`/`Divisor`/`divisorSheaf` (an abbrev, in a small file).
  Re-export it, and restate the endpoint with it before M0 freezes the interfaces.

## 4. Minor

- **M1. `_proof_N` fragility affects 8 files, not 1 [V].** The team names only
  FaltingsRRHorizontalTraceFrameCartierFactorInstance.lean:147–165. Other references include:
  - `actualRRRestrictionPointEvaluation._proof_5` (RestrictionMapNaturality:336/387, PointEvaluationEquiv:62,
    HorizontalTensorPasting:191/209, TraceFrameCarrier:287, UnitPointReadback:494, SupportEvaluationReadback:207);
  - `arithmeticComplexSupportPullbackIso._proof_1` (TensorPasting:164/188/208);
  - `HR._proof_4` and `pointLambda._proof_4` (FaltingsOriginalImageGeneratorCongruence.lean:136).

  The last is the most fragile, because it depends on Mathlib-adjacent definition bodies.

  *Fix:* extract each auxiliary proof as a named `theorem`, and refer to that.
- **M2. The residue metric is Arakelov's for G_A, but this is checked only by reading [V/S].**
  - `actualOriginalOmegaPointCore` (rr/FaltingsRRActualOriginalOmegaPointMetric.lean:71) gives ‖v‖ = |dz-coord(v)|·e^{Re R(q)}.
  - From `complexFibreMultiplicativeGreen_chart_eventuallyEq` (G = |z|·e^{−R} near q), this is lim |z|/G. Both use
    `complexFibreChosenChart q`.
  - It is not circular: there is no use of omega_rel.
  - Not checked: that the analytic chart map equals evaluation of `.coordinate`, and that `omegaAdjKaehlerIso`
    (rr/FaltingsRRActualGlobalIso.lean:25) is the canonical adjunction isomorphism (it is glued from
    `Classical.choice` charts). RR consistency only shows that this is right up to |·| = 1.

  *Fix:* state the limit lemma (about 30 lines) as d2.residue now.
- **M3. The "fixed insertion order" caveat is overstated (good news) [V].** `lbRRFixedWord_riemannRoch`
  (rr/FaltingsRRLineBundleFinalAssembly.lean:94) holds for **every** list `ps`. Both `actualRRFixedWordDivisor`
  (TerminalFold:71) and the δ-sum depend only on the multiset. So numeric word independence is a roughly 20-line
  corollary, and M5(a)'s estimate of "2–5k" is too high for the numeric statement. Per-place norm equality is still
  open.
- **M4. Cheap corollaries are missing:**
  - κ_ω independent of (omega_rel, eOmega), and of omega_rel.2 (the infinite part cancels inside δ; checked at
    TraceRestrictionIntersection:194–222);
  - word independence;
  - the ∀A corollary that the roadmap, (e)5, calls for.
- **M5. Dependence on P [V].** `complexFibreGlobalAreaMeasure` (ComplexFibreGlobalAreaMeasure.lean:128) is a sum over
  the partition. The Green correction is chosen by `Classical.choose` (NormalizedLogPotential.lean:76), and no
  uniqueness lemma is used. Both are mathematically P-independent, but unproven. The roadmap's "intrinsic claims are
  false as stated" (:213) should say "unproven".
- **M6. The normalization of χ is unstated [V/S].** χ uses deg Ô_K = 0, via +(r₀ − r₁)·log covol(O_K) at :247–259.
  This differs from −log vol(M_ℝ/M) by χ_K(L)·½ log|d_K|, and only the deg normalization makes the stated formula
  hold. Check this against the paper, and document it in the docstring.
- **M7. Errors in the roadmap interface sketches:**
  - d1.`fibre_right` omits ε_σ. The code gives deg·mult, via `archFibreMass` (ArakelovInfiniteFibreExtension.lean:117).
  - d1.`principal` must use the Arakelov principal divisor, with its F_σ parts.
  - d3.`unique` is false without a vertical-prime law (N(D+V) = transport along O(V)_σ ≅ O).
  - d4 should name *the* Mumford section, not "a generic section".
  - N5's conjecture b_E = −½ log N(𝔇) needs the different of the *order* O_E for non-normal E.
- **M8. The size estimates are not credible.** Calibration: the archimedean part of the closure (charts, Green
  function) is already about 72k lines, and the whole closure about 280k. Against that:
  - M4 at 5–15k (Arakelov admissibility, which needs the Bergman kernel and Abel–Jacobi) and M5(c) at 10–30k (theta,
    Θ = W_{g−1}) look low by several times [S].
  - M9 at "≥20k" is not an estimate.
  - M3 at 2–6k is plausible only if μ_Ar is built from algebraic forms, with no GAGA.
- **M9. The roadmap repeats past patterns.**
  - The d1–d5 sketches are an uncompiled bulk draft, frozen at M0 (rule 6) before any instance is checked.
  - `FaltingsRRResidueMetric` is "frozen" rather than given an equality to the owner's metric, which violates its own
    rule 3.
  - It plans `FaltingsLambdaMetric` alongside `DetSystem` and `FaltingsTheorem1`.

  *Fix:* compile d1–d3 together with their instances in M0. Delete or bridge the frozen duplicate.

## 5. Nits

- **N1.** One olean predates its source mtime (§1.4). Confirm with `lake build FaltingsRRFinalTheorem` reporting no
  rebuild.
- **N2. FRR_STATUS.md is internally inconsistent.**
  - Line 3 still says "NOT yet proved".
  - Line 41 says κ_ω uses "residue over Green". The code (TraceRestrictionIntersection:212–221) uses log(Green) −
    log(residue). The code is the correct one.
- **N3. Stale docstrings.** 209 closure files contain "No compiler has been run", "SOURCE-ONLY" or "not yet checked",
  e.g. SignedDivisorLines.lean:13–16. These mislead auditors.
- **N4. Root-level copies.** `FaltingsPrimeHorizontalField.lean` and `FaltingsRRActualIntersectionDonorPrefix.lean`
  at the repo root **differ** from their rr/ versions. The root copies are not built.
- **N5.** `σ : K →+* ℂ` is an unused hypothesis (`include σ`) in the endpoint.
- **N6.** The lib-wide maxHeartbeats is 8,000,000 (lakefile `leanOptions`), so `tl.sh` checks at the default
  heartbeat limit do not reproduce `lake`.
- **N7. The roadmap is stale.**
  - HEAD `f9ed2eec9`.
  - "R3 … another agent … Do not touch" (:207); R3 is done.
  - It names `rr/FaltingsRRFinal.lean`, but the file is `FaltingsRRFinalTheorem.lean`.

## 6. Answers to the specific questions

| question | answer |
|---|---|
| Is χ deg det RΓ with Faltings' metric? | It is deg det RΓ(O(D)) [V, :247]. The metric is the insertion fold along `d.support.toList` from ν0 [V, FiniteSignedNorm:234]. That is Faltings' metric only if his Theorem 1 holds and A = μ_Ar; neither is formalized (B1). RR is not "true by construction": each step needs a real increment computation. But the proof never touches Green's equation. |
| Is κ_ω independent of χ? | Yes [V]. It is (D, omega_rel) + Σ d_p δ(E_p), and δ is a pointwise log-ratio of the Green metric of O(omega_rel) to the residue metric (LineBundleFinalAssembly:73–83). The residue metric uses G's regular part, not omega_rel (OmegaPointMetric:66–71). RR then forces its value. |
| Does the pairing have the right finite and ∞ parts? | Distinct primes: Σ_x length(O_x/(I_p+I_q))·log #k(x), plus Σ_w ε_w Σ_{x,y} −log G_A(x,y) [V, Intersection:86–131]. Diagonal: arithmetic degree of Ô(p)\|_p (RestrictionGreenFrame:184; vertical case VerticalSelfRestrictionDegree:33). Infinity: (D, rF) = deg·Σ ε r and (F,F) = 0 [V]. This is correct for kernel G_A, and Arakelov's pairing only when A = μ_Ar. |
| Same metrics in D·D, κ_ω and χ? | Yes [V]. The diagonal uses `actualRRFiniteSheafListPointCore`, i.e. the fold's fibre datum. The away coefficients are products of the same `complexFibreMultiplicativeGreen` (ArithmeticAwayGreen:159). The support coefficient is the proved limit G/\|t\| (CartierGreenWeight:158). |
| Are the hypotheses satisfiable? | P and A are constructed (FiniteFramePartition:82, SmoothAreaDensity:168), and ν0 is trivial. omega_rel/eOmega exist mathematically but not in Lean. The full bundle has no Lean inhabitant (S1). Nothing is contradictory. |
| Is `omegaAdj` the dualizing sheaf? | It is the adjunction formula, up to a canonical isomorphism that is not formalized, and it depends on the embedding (S2). It is numerically forced by RR. |
| Is the ω metric Arakelov's residue metric? | Yes for G_A, by reading (M2). It is Arakelov's only for A = μ_Ar. Admissibility is not proved. |
| Any circular definitions? | I found none in κ_ω, δ, the residue metric or (E,E). The circularity is subtler (B1): the λ-metric is defined by the axioms whose consequence is being proved, and the analytic input reduces to symmetry. |
| Are the team's caveats honest? | Mostly. Not mentioned: B1 (only symmetry is used, and χ is not an invariant for A ≠ μ_Ar), S7, M1 (7 more `_proof_N` files), N2 and N4. The order caveat is overstated (M3). |
| Is "Noether doesn't need §5" sound? | Yes, Theorems 4–5 are not needed. It does need Theorem 1 (fold = Faltings' metric) and H¹(ω) torsion-free. Making δ a free field makes the result tautological (S4). |

## 7. Recommended order of fixes

1. Re-word the claim (B1) and add the docstring warning.
2. Make the endpoint types public (S7), before M0 freezes interfaces.
3. Add the cheap corollaries (M3, M4) and the residue limit lemma (M2).
4. Do the P¹ smoke test of the hypotheses (S1).
5. Fix the roadmap signs, weights and ownership (S3–S6). Make M4 a prerequisite of M5(b). Add owners for LCI
   duality and semistability.
6. Replace the `_proof_N` references (M1). Clean up the stale docstrings and root copies (N2–N4).
