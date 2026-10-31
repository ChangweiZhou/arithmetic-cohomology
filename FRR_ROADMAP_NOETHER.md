# Roadmap: Faltings 1984, §2–§8 (the whole paper after the introduction)

Revision 3, 2026-10-31. Branch `claude/gifted-allen-66nogn`, HEAD `971789ac7`. Rewritten from scratch. This is a
read-only survey: nothing was compiled and git was not touched.

Revision 4, 2026-10-31 (extension of rev 3). §7 and §8 are now in scope. It adds register rows E01–E09 and Z01–Z21,
lanes E and Z, interfaces d8–d9, milestones M20a–M20d, M21a–M21f and M22, and decisions 8–12. Rows, milestones and
decisions of rev 3 are unchanged except for cross-references. Rev 4 statuses were checked on the branch with `ls`
and `grep` (`.olean` presence and age; `sorry`/`axiom` scan). The PDF was re-read for pp. 416–424.

**Scope (user decision; widened in rev 4).** Every statement of §2–§8 of Faltings, *Calculus on arithmetic surfaces*,
Ann. Math. 119 (1984):
- §2, the review of Arakelov's work;
- §3, Theorems 1 and 2 and the definition of δ(X);
- §4, Theorem 3 and its corollary;
- §5, Theorems 4(a–d) and 5(a–b);
- §6, Theorem 6 and N01–N14;
- §7, the genus-one Lemma (a–c), its proof identities, and Theorem 7(a–b) (E01–E09);
- §8, the divisor zeta function ζ(L,d,s), Theorem 8 and its Corollary, and Theorem 9(a–b) with the closing remark
  (Z01–Z21).

**No in-scope row is optional.** §1, the introduction, has no register rows.

**Sources.** Statements are copied or condensed from the repo. None is re-derived.
- docs/FALTINGS_1984_POST_RR_ALL_ASSERTIONS_2026-10-11.md gives the IDs R00–R10, H01–H12, C01–C07, N01–N14,
  E01–E09 and Z01–Z21. They are kept.
- docs/FALTINGS_1984_FULL_PAPER_ROADMAP_2026-10-10.md, deliverables S2.1–S2.5, S3-A–S3-F and S4-A–S4-C, gives the
  new IDs A0x, Gx, T1-x, T2-x, Dx, Xx and T3-x.
- The Theorem 3 increments come from …_RR_FIRST_CRITICAL_PATH_… and …_REVERSE_NOETHER_TO_RR_…. The Theorem 1 proof
  steps come from …_THEOREM1_III_PROOF_….
- I checked these against the PDF in this revision; they are marked [p✓]: Theorem 1 (p.395) and its proof
  (pp.396–397), Theorem 2 (pp.398–400), θ, the metric on O(Θ) and the normalization (pp.400–401), δ(X) (p.402), and
  Theorem 6 (pp.411–412).
- Rev 4 checked all of pp. 416–424 against the PDF, so every E and Z row is [p✓]. The §7/§8 endpoints come from
  …_FULL_PAPER_ROADMAP_… S7-A–S7-C and S8-A–S8-D. Two corrections came out of that check:
  - p.423 prints g′ − 1 ≥ m(g − 1). S8-D's "g′−1 > m(g−1)" is a misquote.
  - p.417 prints φ_{n,m} = exp(2πim(x − ya/b) + 2πiny). Periodicity under z ↦ z + τ and the p.418 expansion both
    need 2πiny/b. E06 uses y/b and marks the discrepancy AUDIT.

**Status words.** Each status was checked on the branch, not guessed. "Checked" means the `.olean` exists, grep
finds no `sorry` and no `axiom` in code, and the file was read.
- **built**: the `.olean` in `.lake/build/lib/lean` is newer than the source, there is no `sorry` or `axiom`, and
  the Lean statement is the row's statement in the scope noted.
- **partial**: built Lean proves only a restricted form, for example divisor level, any area density A, or one
  fixed insertion word.
- **hypothesis**: the content enters only as a hypothesis or structure field of built Lean. No row is in this
  state today. N02 will be, by design.
- **missing**: nothing built. `[src]` marks a source file that exists but has no `.olean` on this branch (it was
  never built here). It is reused by building and importing it, never by copying.
- *in progress*: M3, M5b and M5g are being worked on now. They are recorded as such, not as new work.

**Paths and units.** `RP/` = `RequestProject/`, `Arch/` = `RequestProject/Archimedean/`,
`FC/` = `RequestProject/Faltings/Calculus/`. Sizes are new Lean lines (k = 1000). Lanes are defined in §3.

## 0. Decisions

1. **The current RR must be described honestly (critic B1; unchanged).**
   - `faltingsRiemannRoch`, `RR.riemannRoch` and `frrCanonical_riemannRoch` are divisor-level RR.
   - Their λ-norm is *defined by insertion* along `d.support.toList`, starting from a free ν0.
   - They hold for every smooth area density A, and they use κ_ω in place of (L, ω̂).
   - Theorem 1, a well-defined metric on λ(L), is NOT formalized (FRR_CRITIC_REVIEW.md B1).
   - For A ≠ μ_Ar this χ is not invariant under D ↦ D + div̂f.
   - R00 therefore stays **partial** until M5ce.
2. **§5 is in scope.** Rev 2 decision 0.2 ("Noether does not need §5; optional lane") is withdrawn. All of H01–H12
   and C01–C07 have milestones.
3. **Theorem 6 is stated as printed [p✓ 412].** It is N03:
   - χ(ω_X) = (1/12)((ω,ω) + δ), with δ = Σ_v δ_v;
   - for finite v, δ_v = log q_v · #(singular points of F_v);
   - for infinite v, δ_v = ε_v · (an invariant of X_v).

   N14 identifies that invariant with §3's δ(X), up to a universal constant (p.416). This is the paper's own split,
   and it matches rev 2's M7/M9 split. Rev 2's form with h(X) and −4g[K:ℚ] log 2π is Moret-Bailly's later
   normalization. It is not a register row.
4. **Theorem 1 has three properties plus uniqueness [p✓ 395].** The normalization by the L² product on Γ(X,Ω¹) is
   a separate statement on p.401 (row T1-N). Rev 2 wrongly called it property (iv) of Theorem 1.
5. **Ownership (user decisions, kept).**
   - Mumford's isomorphism for g ≥ 2 (the isomorphism inside N02 and N11) is a **permanent named hypothesis**,
     `FaltingsMumfordInput` (d4). It is owned by the Deligne session and has no proof milestone.
   - The Deligne session also owns semistability (node charts, δ_p, connected reduced fibres: N04, C01) and LCI
     relative duality for `omegaAdj` (A06, H¹(X,ω) ≅ O_K). We import these. Until then they are typed hypotheses
     with *their* field names.
   - The theta package (period matrix, Riemann vanishing, δ via θ) is **ours** (Θ lane). It is built on Jorgenson's
     `FiniteHolAtlas` (RP/Jorgenson/Surface/HolAtlasCore.lean), following THETA_PACKAGE_PLAN.md.
   - One owner per concept. Interfaces first. Import, don't copy.
6. **The moduli rows N05–N07 and N12 are assigned to the Deligne session (user decision, 2026-10-31).** We consume them through the N lane interfaces. Superseded note: No session owns A_g, its
   compactification or the theta-characteristic covers. The node geometry for N12 and N13 is imported from the
   Deligne session.
7. **Only the user can turn a row into a hypothesis.** If a budget is exceeded (§5, rule (f)5), we write an obstacle
   note and escalate to the user. We do not drop the row.
8. **§7 and §8 are in scope (user decision, 2026-10-31; rev 4).** Their rows E01–E09 and Z01–Z21 have the same
   standing as §2–§6 rows. None is optional.
9. **The §8 zeta is the arithmetic divisor Dirichlet series.** It is ζ(L,d,s) = Σ exp(−s⟨L,D⟩) over effective
   divisors (p.420). It is NOT the spectral zeta of the heat operator: Arch/ComplexFibre*Zeta*.lean,
   Arch/HeatConstructedZeta*.lean. No Z row may depend on the spectral files, and no Z name may reuse their names.
   Mathlib's `LSeries` and Dedekind-zeta results are reused only as Dirichlet-series analysis.
10. **Z01 is FLAG and is escalated to the user.** On p.420 the parenthetical "(This implies g > 1, and we may then
    choose ω_X for L.)" does not follow from the displayed hypotheses. The assertions register gives a genus-0
    counterexample: P¹ over ℤ with a shifted O(1). The proof of Theorem 8 does not need L = ω_X, but it divides by
    2gd (p.421). Proposal for the user:
    - d8 carries `1 ≤ g` as a separately named hypothesis;
    - the parenthetical is recorded as a remark, with the counterexample in Lean.

    Until the user decides, no Z row may use the implication r > 0 ⇒ g > 1.
11. **Genus-one objects are explicit functions first and are identified afterwards.** On C/⟨1,τ⟩ the E lane defines
    explicit functions, for example g_τ := log‖θ‖(τ, z + (1+τ)/2) − log‖η‖(τ). It proves their Green, residue and δ
    properties on the torus. The equality theorems with G03's `complexFibreMultiplicativeGreen`, G05's
    `residueMetric` and d5's `faltingsDelta`, at an elliptic X_w, belong to the same rows and close them (rule
    (f)3: a second construction needs its equality theorem). Until they exist, E03–E05 are not closed.
12. **Theorem 7(b) follows the paper's route.** The route is:
    - Mumford's isomorphism for g = 1, O(Δ) ≅ π_*(ω)^{⊗12}. This is N02 at g = 1, which the Deligne session
      proves (decision 5).
    - The explicit archimedean section ω = (2π)^12 Δ(τ) dz^{⊗12}.

    Its algebraicity is the identity g₂³ − 27g₃² = (2π)^12 Δ(τ) for the lattice ⟨1,τ⟩. That identity is proved
    from E02's uniqueness and Mathlib's `PeriodPair.g₂`, `PeriodPair.g₃`. No stack of genus-one curves is built
    in our lanes.

**Conventions (from rev 2, kept).**
- Infinite places w have ε_w = `w.mult`. A sum over embeddings Σ_σ equals Σ_w ε_w.
- deg L̂ = Σ_p ord_p(s) log Np − Σ_w ε_w log‖s‖_w.
- δ_p is the number of singular points of the geometric fibre. O(Δ) = O(Σ_p δ_p·[p]). Its canonical section has
  ord_p = δ_p and norm 1 at every w.

## 1. What is on the branch now (newer than the registers)

| item | declarations (file) | status |
|---|---|---|
| RR, divisor level | `faltingsRiemannRoch` (rr/FaltingsRRFinalTheorem.lean); public `RR.riemannRoch`, `RR.Prime`, `RR.Divisor`, `RR.divisorSheaf` (rr/FaltingsRRPublicNames.lean) | built |
| every line bundle is O(D); a divisor K with O(K) ≅ ω | `frrCanonical_everyLineIsDivisorial` (rr/FaltingsCanonicalCartierProof.lean); `frrCanonical_omegaCartier`, `frrCanonicalOmegaRel`, `frrCanonicalEOmega`, `frrCanonical_riemannRoch` (rr/FaltingsCanonicalCartierRiemannRoch.lean) | built |
| ℙ¹ instance, with no hypotheses | `faltingsRiemannRoch_P1` (rr/FaltingsRRSmokeP1.lean) | built |
| corollaries | κ_ω is forced by RR and independent of (omega_rel, eOmega); `actualRRFixedWordChi_perm`; `RR.riemannRoch_forall_areaDensity` (rr/FaltingsRRCorollaries.lean) | built |
| interfaces d1–d3, with instances | `ArakelovPairingSpec.actual`, `pair_unique` (rr/FaltingsIfacePairing.lean); `ArakelovOmegaMetric.residueMetric`, `arakelovOmegaResidue_tendsto`, Prop `OmegaAdmissible` (rr/FaltingsIfaceOmegaMetric.lean); `FaltingsLambdaMetric`, `faltingsLambdaFoldMetric`, `unique`, `scale_fibre` (rr/FaltingsIfaceLambdaMetric.lean) | built |
| G_A does not depend on the partition P | `arakelovMultiplicativeGreen_partition_independent` (Arch/ComplexFibreGreenPartitionIndependence.lean); consumers in rr/FaltingsRRPartitionIndependence.lean | built. For the pairing, κ_ω and χ(D), P-independence is conditional on `hcore` and `hlog` (M5g, in progress) |
| X_w is connected | `complexRationalPoint_preconnected` (rr/FaltingsRRComplexFibreConnectedPole.lean) | built |
| theta T0 and T1 | RP/Theta/Core/{Sections,Marking,Theta,Statements}.lean; RP/Theta/Analytic/{Summable,Holomorphic,QuasiPeriodic,Characteristic,Nonvanishing,GenusOne}.lean | built |
| reverse and conditional files cited by the registers | FC/NoetherReverse, RP/Faltings/RRToHodgeReverse, FC/WeightedFibreHodge, RP/Faltings/IntersectionMatrixRadical, FC/CanonicalSquareNonnegativeReverse, RP/Faltings/NoetherToRRReverse, FC/P1NaiveVolumeRemark, FC/DeterminantFrame{,Uniqueness}Reverse, FC/Section3VolumeReverse, FC/Theorem1ThetaCurvatureAlgebra | `[src]`: no `.olean`, no `sorry` |
| in progress | M3 (μ_Ar area density); M5b (principal divisors pair to zero); M5g (discharge `hcore` and `hlog`) | in progress |
| §7 inputs, checked in rev 4 | RP/Theta/Analytic/GenusOne.lean:`riemannTheta_jacobiTheta₂`, `riemannTheta_fin_one`; Inversion.lean:`riemannTheta_inversion_unique` (g = 1), `ThetaInversionFormula`; ThetaMetric.lean:`thetaNorm` (at g = 1 this is p.416's ‖θ‖ = b^{1/4}e^{−πy²/b}abs(θ)), `thetaNormJac`; ThetaMetricIntegral.lean:`integral_thetaNormJac_sq`; ThetaParseval.lean:`fourierChar`, `integral_fourierChar`; Jacobian.lean:`periodLattice`, `Jac` | built, no `sorry`. Not yet reflected in rev 3's D01/D02 rows (left unchanged here) |
| §7 inputs, `[src]` | RP/Mumford/WeierstrassDiscriminant.lean:`weierstrassDelta_weight12`, `weierstrass_sectionOrd`, `weierstrass_mumford_trivialization` (Del's Mumford directory; hypotheses for the Hodge line) | `[src]` |
| §8 inputs, `[src]` | 52 files FC/DivisorZeta*.lean, plus FC/{ClosedPointResidueDegree, EffectiveDivisorQuadraticBound, FiniteFieldSquareCoverContrast, IrreducibleDivisorPoleReverse, QuadraticBadImageLocus, ReducibleDivisorPoleGap, ReverseDivisorClassExpansion, ReverseNoetherToOriginalFibreGaussian, ReverseNoetherRRHodgeZetaGlue}.lean; RP/Lattice/Poisson.lean:`ArithCoh.tsum_eq_tsum_fourier`; audits RP/Verification/FaltingsZ0{4,7}*Audit.lean, FaltingsZ13UniformPackingAudit.lean, FaltingsReverseWaveP424Audit.lean | `[src]`: no `.olean`, no `sorry`. 40 of the DivisorZeta files still use pre-`module` `import` headers and must be ported when they are built |
| Mathlib reuse for §7/§8 (pinned v4.28.0) | `ModularForm.eta`, `ModularForm.eta_ne_zero`, `ModularForm.logDeriv_eta_eq_E2`; `EisensteinSeries.G2_S_transform`, `E2_slash_action`; `CuspForm`; `ModularFormClass.levelOne_weight_zero_const`; `jacobiTheta₂`, `jacobiTheta₂_functional_equation`, `jacobiTheta_S_smul`; `PeriodPair.weierstrassP`, `PeriodPair.g₂`, `PeriodPair.g₃`, `derivWeierstrassP_sq`; `WeierstrassCurve.exists_isMinimal`; `LSeries`, `hasSum_mellin`, `LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_and_nonneg`; `NumberField.mixedEmbedding.fundamentalCone`, `volume_normLeOne`, `NumberField.Ideal.tendsto_norm_le_and_mk_eq_div_atTop`; `Nat.infinite_setOf_prime_and_modEq` | **absent from Mathlib:** Δ (`ModularForm.delta` does not exist), the transformation η(−1/τ) = √(−iτ)η(τ), dim S₁₂(SL₂ℤ) = 1, the Jacobi triple product, Mordell–Weil, Chebotarev |

## 2. Register (paper order)

Columns: ID · printed page · statement · status · the Lean that carries it now · remaining work · deps · size · lane.

### §2 Review of Arakelov's work (pp. 389–392), from S2.1–S2.5

| ID | p. | statement | status | Lean now | remaining | deps · size · lane |
|---|---|---|---|---|---|---|
| A01 | 389–392 | Arakelov divisors D = Σ n_C·C + Σ_w r_w·F_w on the regular X: C runs over codim-1 primes (horizontal or vertical), n_C ∈ ℤ, r_w ∈ ℝ; full fibres F_p with multiplicities; generic degree | partial | rr/FaltingsRRPublicNames.lean:`RR.Prime`, `RR.Divisor`, `RR.divisorSheaf`; rr/FaltingsActualNativeSignedEuler.lean:`actualRRPrimeGenericDegree` | define the full fibre divisor F_p = div(ϖ_p), using `frrCanonicalOrdAt`, with its components C_i and multiplicities a_i | — · 1–2k · F |
| A02 | 389–392 | principal Arakelov divisor div̂(f) for f ∈ K(X)^×: finite part from valuations, F_w parts from the Green norm; (div̂f, D) = 0 | partial, *in progress (M5b)* | rr/FaltingsCanonicalCartierOrder.lean:`frrCanonicalOrdAt` (ord_p on K(X)^×); FC/ArakelovPrincipalProductFormula.lean:`principalLogDegree_eq_zero`; FC/ArakelovPairingReverse.lean:`arakelovPairingReverse_base_principal_zero` (constants only) | M5b: define `arakelovPrincipal f` with its F_w parts; prove pair = 0 from the Green equation and the product formula on K(E) | A01, A04, G03 · 3–10k · Λ |
| A03 | 389–392 | admissible hermitian metrics on line bundles over X_w (curvature = deg·μ); closed under tensor, inverse and pullback; metrized O(D) | missing | — (only the ω case exists, as Prop `ArakelovOmegaMetric.OmegaAdmissible`) | interface d6 `ArakelovAdmissible`: weak c₁ = deg·μ_A as in d2, closed under ⊗, ⁻¹ and pullback | G03 · 1–2k · arch |
| A04 | 389–392 | (D,E) = Σ_p (D,E)_p log Np + Σ_w ε_w(−log G_w(D_w,E_w)); bilinear and symmetric; (D,F_w) = ε_w deg D_K; (F_v,F_w) = 0; self-pairing by pullback to the prime | built (any A) | rr/FaltingsRRActualIntersection.lean:`actualRRIntersection`; rr/FaltingsIfacePairing.lean:`ArakelovPairingSpec.actual` (`fibre_right`, `fibre_fibre`, `horiz_kernel`, `self_kernel`), `pair_unique`; RP/Faltings/RRVariation.lean:`AdditiveIntersection` | — (P-independence waits for `hcore`, M5g) | — · — · F (d1 file: N) |
| A05 | 389–392 | pullback to a prime: (D,E) = deg Ô(D) restricted to E; projection formula; base change O_K → O_K′ multiplies (·,·) by [K′:K] | partial | rr/FaltingsRRHorizontalFixedWordRestrictionDegree.lean:`actualRRFiniteWordRestrictionDegree_eq_intersection` | base change of X, of the divisors and of `actualRRIntersection` to K′; regular model after extension (Del) | A04, X03 · 3–8k · F |
| A06 | 389–392 | relative dualizing sheaf ω_X (LCI); restricted to X_w it is Ω¹ | partial | RP/RelativeCanonical/OriginalRelativeAdjunctionLineCore.lean:`omegaAdj` (an adjunction candidate, not proved dualizing); rr/FaltingsRRActualGlobalIso.lean:`omegaAdjKaehlerIso` | relative duality for `omegaAdj`; trace isomorphism H¹(X,ω) ≅ O_K | — · Del · Del |
| A07 | 389–392 | adjunction: the residue isomorphism ω(E) restricted to E ≅ ω_{E/B} (isometric at ∞); (E, E+ω̂) = log N(𝔇_{O_E/O_K}) for horizontal E | partial | rr/FaltingsRRHorizontalTraceRestrictionIntersection.lean:`actualRRHorizontalConstant_trace_intersection` (2b_E + (E,E) + κ_ω(E) = 0); rr/FaltingsRRHorizontalAdjunctionProductFormulaTrace.lean:`actualRRHorizontalConstant_trace_restriction`; rr/FaltingsRRResidueDualityTate.lean:`traceDual_eq_jacobian_inv` (conditional on `hF`) | b_E = −½ log N(𝔇_{O_E}): discharge `hF` via (B⊗B)/ϖ ≅ B̄[X]/(f̄), then identify DW·DB⁻¹ with 𝔇⁻¹. Rev 2 marked this optional | A06, G05 · 2–5k · K |

### §3 Analytical part (pp. 392–403), from S3-A–S3-F

| ID | p. | statement | status | Lean now | remaining | deps · size · lane |
|---|---|---|---|---|---|---|
| G01 | 392–393 | μ_Ar = (i/2g) Σ_j ω_j∧ω̄_j, with ω_j L²-orthonormal in Γ(X,Ω¹): a smooth positive probability measure for g ≥ 1 | partial, *in progress (M3)* | Arch/ComplexFibreNonnegativeBergmanDensity.lean (normalized and nonnegative; finite-dimensionality is an explicit input); Arch/ComplexFibreBergmanPartitionIndependence.lean; `[src]` Arch/ComplexFibreCanonicalBergmanDensity.lean:`complexFibreCanonicalBergmanDensity` | M3: the forms have no common zero, dim = g, and the density is smooth; together these give a `ComplexFibreSmoothAreaDensity` | — · 5–20k · arch |
| G02 | 393–394, 399 | the Laplacian of μ: kernel = constants, discrete spectrum λ_m, and the expansion g(P,Q) = −Σ_m λ_m⁻¹ φ_m(P) φ̄_m(Q) (sign as on p.399) | partial | Arch/ComplexFibreSmoothScalarLaplacian.lean:`complexFibreSmoothScalarFaltingsLaplacian`; Arch/ComplexFibreGreenPartitionIndependence.lean:`arakelovSmoothScalar_eq_zero_of_faltingsLaplacian` | compact resolvent, an orthonormal eigenbasis, and the L² expansion of G_A | G03 · 5–15k · arch |
| G03 | 393–394 | Green function: the Green equation with source μ − δ_Q; ∫ log G·μ = 0; G(P,Q) = G(Q,P); log G = log abs(z) + smooth near the diagonal | built (any smooth A; the μ_Ar instance comes with G01) | Arch/ComplexFibreMultiplicativeGreen.lean:`complexFibreMultiplicativeGreen` (`_pole`, `_chart_eventuallyEq`); Arch/ComplexFibreNormalizedLogPotential.lean:`complexFibreChosenLogSmoothCorrection_laplacian`, `complexFibreNormalizedLogPotential_integral`; Arch/ComplexFibreGreenReciprocity.lean:`complexFibreMultiplicativeGreen_reciprocity`; `arakelovMultiplicativeGreen_partition_independent`; `complexRationalPoint_preconnected` | — | — · — · arch |
| G04 | 393–394 | admissible metrics from G: ‖1‖ on O(P) at Q is G(P,Q); tensor law for O(D₁+D₂); O(P)[P] via the regular part; chart independence; curvature = deg·μ | partial | Arch/ComplexFibreCartierGreenWeight.lean (Cartier Green weights); `complexFibreLogRegularPart_continuous`; the point metric inside the fold (rr/FaltingsRRActualFiniteSignedNorm.lean) | curvature and admissibility of these metrics, stated through d6 | A03, G03 · 1–3k · arch |
| G05 | 393–394 | residue metric on Ω¹: ‖dz‖(P) = lim_{Q→P} abs(z(Q)−z(P))/G(P,Q); it is admissible for μ_Ar, i.e. c₁ = (2g−2)μ_Ar (Arakelov) | partial | rr/FaltingsIfaceOmegaMetric.lean:`ArakelovOmegaMetric.residueMetric`, `arakelovOmegaResidue_tendsto`, Prop `OmegaAdmissible` (not proved); rr/FaltingsRRActualOriginalOmegaPointMetric.lean:`actualOriginalOmegaPointCore` | M4: prove `OmegaAdmissible` at A = μ_Ar, via the Bergman-kernel identity for ∂_z∂̄_w log G and diagonal regularization | G01, G02, G03 · 30–80k · arch |
| T1-i | 395 [p✓] (proof 396–397) | an isometric isomorphism of admissible bundles induces an isometry of the λ(RΓ)'s | missing | — | descent: on X^r, log(insertion metric / φ*θ-metric) is pluriharmonic, hence constant | T1-Θ, T1-W · 3–10k · Λ |
| T1-ii | 395 [p✓] | scaling the metric on L by α > 0 scales the metric on λ(RΓ) by α^{χ(L)}, where χ(L) = deg L + 1 − g | partial | rr/FaltingsIfaceLambdaMetric.lean:`FaltingsLambdaMetric.scale_fibre`; rr/FaltingsRRActualNumericalInfinity.lean:`actualRRGreenLambdaNorm_infinite_action` (only for D + t·F_w) | general admissible L, once T1-i identifies L with Ô(D) up to a constant | T1-i, A02 · <1k · Λ |
| T1-iii | 395 [p✓] | for a divisor D and a point P, λ(RΓ(O(D))) ≅ λ(RΓ(O(D−P))) ⊗ O(D)[P] is an isometry | partial | rr/FaltingsIfaceLambdaMetric.lean:`faltingsLambdaFold_insertH`, `faltingsLambdaFold_insertV`, `faltingsLambdaFoldMetric` (along `d.support.toList` only); RP/DRR/Divisor/CurveInsertionMaps.lean:`arithmeticInsertion` | for all D and P, at each place: this follows from T1-W | T1-W · (in T1-W) · Λ |
| T1-U | 395 [p✓] | the metrics are unique up to one common scalar | partial | rr/FaltingsIfaceLambdaMetric.lean:`FaltingsLambdaMetric.unique` (fixed word, given ν0); `[src]` FC/DeterminantFrameUniquenessReverse.lean | extend to every admissible L, via T1-i | T1-i · <1k · Λ |
| T1-W | 396 | the insertion-defined metric does not depend on the order of the points (this uses G(P,Q) = G(Q,P)); repeated points use the regular part | partial | rr/FaltingsRRCorollaries.lean:`actualRRFixedWordChi_perm` (numeric χ only); `[src]` FC/DeterminantFrameReverse.lean | M5f: equality of the per-place norms for two words, from two-step determinant coherence plus `complexFibreMultiplicativeGreen_reciprocity` | G03, G04 · 5–20k · Λ |
| T1-Θ | 396–397 [p✓] | on X^r, λ(RΓ(O(E − ΣP_k))) ≅ φ*O(−Θ), isometric up to Π_{k<l} G(P_k,P_l); the curvature is Σ_j (Σ_k p_k*ω_j)∧conj(Σ_k p_k*ω_j) | missing | `[src]` FC/Theorem1ThetaCurvatureAlgebra.lean (finite algebra only) | the two-point Green ∂∂̄ identity [A2] on X×X, the θ-metric curvature (D02), and the cancellation | G01, G03, D01, D02 · 10–30k · Θ |
| T2 | 398 [p✓] | for every ε > 0 there is d(ε) such that deg L ≥ d(ε) implies Vol{f ∈ Γ(X,L) : ∫‖f‖²dμ ≤ 1} ≥ exp(−εd²) | missing | `[src]` FC/Section3VolumeReverse.lean:`sectionUnitBallVolume_lower_of_smoothing` (reduction to a two-scale estimate) | build the reduction; feed it T2-a and T2-b | T2-a, T2-b · 1–2k · arch |
| T2-a | 398–399 [p✓] | 1/V(L) = π^{−r}∫_{X^r} v(P)⁻¹ Π_{j≠k} G(P_j,P_k) dμ^r. This follows from Γ(L) ≅ ⊕_j L[P_j], from ∫‖det f_j(P_k)‖² = r!, and from v being bounded below via O(−Θ) | missing | — | the evaluation-determinant volume, with the Theorem-1 metric | T1-iii, T1-U, T1-Θ, D02 · 5–15k · arch |
| T2-b | 399–400 [p✓] | smoothing kernels K_n with properties (a)–(d); the Claim g ≤ (1−ε)g̃_n + ε + ε·sup g; Σ_{k≠l} g̃_n(P_k,P_l) = O(r) | missing | — | the spectral bound from G02, and the local log-convolution inequality | G02 · 3–10k · arch |
| D01 | 400–401 [p✓] | Jac(X) = ℂ^g/(ℤ^g + Zℤ^g) ≅ Pic_{g−1}(X) via a Θ-characteristic. θ(Z,z) = Σ_n e^{πi ᵗnZn + 2πi ᵗnz}, with θ(z+m) = θ(z), θ(z+Zm) = e^{−πi ᵗmZm − 2πi ᵗmz}θ(z), and θ(−Z⁻¹,−Z⁻¹z) = √det(−iZ)·e^{πi ᵗzZ⁻¹z}θ(Z,z) | partial | RP/Theta/Analytic/*:`riemannTheta`, `riemannTheta_add_int`, `riemannTheta_add_period`, `thetaChar`, `HalfChar.theta_neg`, `riemannTheta_ne_zero_somewhere`; RP/Theta/Core/*:`genus`, `SymplecticMarking`, `periodMatrix`, Props `RiemannBilinear`, `GenusEqMarkingCard` | the inversion formula; theta T2–T11: Jac Ω, forms and periods, bilinear relations, markings (T6), Abel–Jacobi, Abel and Jacobi inversion, RR on X_w, Θ = W_{g−1} + κ | Jorgenson `FiniteHolAtlas` · 50–130k · Θ |
| D02 | 401 [p✓] | metric on O(Θ): ‖1‖(x+iy) = det(Y)^{1/4}·exp(−π ᵗyY⁻¹y)·abs(θ(Z,x+iy)); its curvature is translation-invariant; ∫_{Jac}‖1‖² = 2^{−g/2} | missing | — | define it on `Jac Ω` (theta T2); compute the integral following the `integral_riemannTheta_cube` pattern | D01 · 3–8k · Θ |
| T1-N | 401 [p✓], 411 | normalization: the metric on λ(RΓ(X,Ω¹)) ≅ Λ^g Γ(X,Ω¹) is the one given by the scalar product on Γ(X,Ω¹) | missing (ν0 is free) | inputs built: Arch/ComplexFibreIntrinsicHolomorphicFormPairing.lean; Arch/ComplexFibreUnitCorrectedHolomorphicForms.lean; `frrCanonicalOmegaRel` | M5d: fix ν0 so that λ(O(K̂)) carries the L² volume. This needs H⁰ GAGA for ω and the trace H¹(X_w,Ω) ≅ ℂ | A06, G05, T1-W · 1–3k · Λ |
| D03 | 401–402 [p✓] | for deg L = g−1 with no sections, the norm on λ(RΓ(L)) = ℂ does not depend on the admissible metric, and it is an X-invariant multiple of ‖1‖_{O(Θ)}⁻¹ | missing | — | follows from T1-Θ, T1-ii and the normalization | T1-Θ, T1-ii, T1-N · 1–3k · Θ |
| D04 | 402 [p✓] | δ(X): ‖θ‖(P₁+…+P_g−Q) = exp(−δ(X)/8) · ‖det ω_j(P_k)‖ · Π_{j<k}G(P_j,P_k)⁻¹ · Π_j G(Q,P_j) | missing | `[src]` Arch/M5DeltaDefect.lean:`m5DeltaF` (Deligne form); field `faltingsDelta` in `[src]` Arch/WentworthConstants_Bosonization.lean (a hypothesis field, not this definition) | write d5 `faltingsDelta` (name reserved) and `FaltingsDeltaSpec.unique`; prove independence of Q and of the P_j | D03, G05, T1-N · 3–8k · Θ |
| D05 | 402–403 | behaviour of δ(X) under a separating-node degeneration (the paper only sketches it) | missing | — | first pin the exact claim from p.403 (not re-checked in this revision); then use the local smoothing xy = t with the normalized Green correction | D04, N13 · 10–30k · Θ |

### §4 Riemann–Roch (pp. 403–407), from S4-A–S4-C

| ID | p. | statement | status | Lean now | remaining | deps · size · lane |
|---|---|---|---|---|---|---|
| X01 | 403–405 | χ(M) = −log(covol(M_free)/#M_tors) + rank(M)·log covol(O_K), for finitely generated O_K-modules with volumes at ∞; additive on volume-exact sequences; in rank one, χ = degree | partial | RP/Faltings/OriginalPointNormHaarDensityContinuation.lean:`originalPointNormHaarChi` (private); additivity and the rank-one case are used inside `actualRRHorizontalHeadHaar_full_insertion` | a public name; additivity and rank-one lemmas stated on their own | — · 1–2k · F |
| X02 | 404–405 | χ(L) = χ(H⁰(X,L)) − χ(H¹(X,L)), with the Theorem-1 volume on λ(RΓ(X_w,L)) | partial | rr/FaltingsRRActualNumericalInfinity.lean:`actualRRGreenHaarChi` (fold norm on O(D)) | switch to the Theorem-1 metric | T1-i, T1-N · <1k · Λ |
| X03 | 404–405 | base change: χ over O_K′ equals [K′:K]·χ over O_K | missing | — | flat base change of H⁰, of H¹ and of the Haar volumes | X01, A05 · 2–5k · F |
| R00 | 405–406 | Theorem 3: χ(L) = ½(L, L−ω) + χ(O) for admissible L | partial | rr/FaltingsRRFinalTheorem.lean:`faltingsRiemannRoch`; rr/FaltingsRRPublicNames.lean:`RR.riemannRoch`; rr/FaltingsCanonicalCartierRiemannRoch.lean:`frrCanonical_riemannRoch`; rr/FaltingsRRSmokeP1.lean:`faltingsRiemannRoch_P1`; rr/FaltingsRRCorollaries.lean:`RR.riemannRoch_forall_areaDensity` | M5ce: at A = μ_Ar, prove κ_ω(D) = (D, ω̂) with ω̂ = Ô(K̂), and χ(D + div̂f) = χ(D); then restate for admissible L̂ ≅ Ô(D). M5g (in progress) discharges `hcore` and `hlog` | G01, G05, A02, T1-N, T1-i · 0.5–2k · Λ |
| T3-D | 405–406 | reduction: every L is O(D) for some Arakelov divisor D. The paper also extends the base so that horizontal components become sections | built | rr/FaltingsCanonicalCartierProof.lean:`frrCanonical_everyLineIsDivisorial` | — (our horizontal step works with the residue field K(E), so no base extension is needed) | — · — · K |
| T3-∞ | 405 | D ↦ D + t·F_w changes both sides equally (scaling (ii) plus curve RR) | built | `actualRRGreenLambdaNorm_infinite_action`; `FaltingsLambdaMetric.scale_fibre` | — | — · — · F |
| T3-V | 405–406 | vertical component C: χ(D+C) − χ(D) = ½(C, 2D+C−ω), from finite-field curve RR and adjunction | built (κ_ω form) | rr/FaltingsRRVerticalQuadraticHead.lean:`actualRRFixedVerticalWholeHead_quadratic_increment` | — | — · — · F |
| T3-H | 406 | horizontal section: T1-iii makes the insertion sequence volume-exact, the quotient norm is the residue metric, and rank-one χ = deg; the increment is the same | built (fold metric, κ_ω form) | rr/FaltingsRRHorizontalHeadInsertionDirect.lean:`actualRRHorizontalHeadHaar_full_insertion` | — | — · — · F |
| R01 | 406 | the naive Arakelov volume, defined by the log-norm unit convex body | missing | — | define it on H⁰(X,L) ⊗ ℝ | X01 · 1–2k · F |
| R02 | 406 | on ℙ¹ with O(n∞), K totally complex: the naive covolume is ((n!)^n(n+1)/((2π)^{n+1} Π_{i<n}(i!)²))^{[K:ℚ]/2} | missing | — | compute it on `p1SerreLCICurve` with the monomial basis | R01 · 3–8k · F |
| R03 | 406 | the logarithm of that expression is not quadratic in n (third multiplicative difference 80/81) | missing | `[src]` FC/P1NaiveVolumeRemark.lean:`p1_naive_four_sample_log_nonquadratic` | build and import | — · <0.3k · F |
| R04 | 406 | hence the naive normalization gives no quadratic RR | missing | — | combine R02 and R03 | R02, R03 · <0.5k · F |
| R05 | 406–407 | Corollary: if deg L_K > 0 and (L,L) > 0, then high powers of L have effective positive representatives | missing | — | assemble R06–R10 | R06–R10 · 1–2k · F |
| R06 | 407 | Jensen reduces log-norm negativity to an L¹ bound | missing | — | Jensen's inequality on (X_w, μ_Ar) | G01 · 1–3k · arch |
| R07 | 407 | Minkowski: the 2^rank convex-volume threshold gives a nonzero integral section | missing | Mathlib `MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure` | apply it to H⁰(X,L^n), with the volumes of X01 | X01 · 1–3k · F |
| R08 | 407 | eventually H¹(X_K, L^n) = 0, and the arithmetic H¹ becomes torsion | missing | `[src]` RP/DRR/Divisor/CurvePositiveInsertionAgreement.lean | Serre vanishing on X_K; torsion of H¹(X, L^n) | X01 · 3–8k · F |
| R09 | 407 | RR gives the determinant-covolume bound exp(−n²(L,L)/2 + O(n)) | missing | — | from R00, R08 and X01 | R00, R08 · 2–4k · F |
| R10 | 407 | Theorem 2 gives the exp(−εn²) lower bound for the L² unit ball | missing | — | apply T2 to L_w^n | T2 · 1–2k · arch |

### §5 Hodge index and positivity (pp. 407–411)

| ID | p. | statement | status | Lean now | remaining | deps · size · lane |
|---|---|---|---|---|---|---|
| H01 | 407–408 | a positive-square direction D + tF exists when the generic degree is positive | missing | — | (D + tF_w)² = D² + 2tε_w deg D_K, from `fibre_right` and `fibre_fibre` | A04 · <0.3k · H |
| H02 | 408–409 | Thm 4(a): the pairing is negative semidefinite on the component space of F_v = Σ a_i C_i | missing | `[src]` FC/WeightedFibreHodge.lean:`fibreIntersection_nonpos` | build it; produce the fibre matrix from `actualRRIntersection`: a_i > 0, off-diagonal ≥ 0, (C_i,F_v) = 0, connected incidence | A01, A04, Del (connected fibres) · 2–5k · H |
| H03 | 408–409 | Thm 4(a): the square-zero radical is exactly ℝ·F_v | missing | `[src]` RP/Faltings/IntersectionMatrixRadical.lean:`componentIntersection_zero_iff_fibre`; FC/WeightedFibreHodge.lean:`fibreIntersection_zero_iff_multiple_of_full_fibre` | build them; uses connected fibres (Del) | H02 · 1–2k · H |
| H04 | 408–409 | Thm 4(b): fibre spaces at distinct places are orthogonal, and the vertical sum is ≤ 0 | missing | input: `ArakelovPairingSpec.fibre_fibre` | components over p ≠ q do not meet; sum H02 over the places | H02 · 1–3k · H |
| H05 | 409 | the relative Pic^{g−1} has a finite-type open part that contains every E + nD | missing | — | the relative Picard functor of X/B and its finite-type part | A01, Del · 20–60k · H |
| H06 | 409 | the metrized determinant/theta isometry λ(Rp_*ℒ) ≅ O(−Θ) | missing | — | the family version of T1-Θ and D03, over Pic^{g−1} | H05, T1-Θ, D03 · 5–15k · Θ |
| H07 | 409 | theta height: h(E+nD) = n²·ĥ_NT(D) + O(n) | missing | — | the Néron–Tate height on Jac(X_K), normalized by θ; quadraticity | H06, D02 · 10–30k · H |
| H08 | 408–409 | Thm 4(c): if D is orthogonal to every fibre component, then (D,D) = −2[K:ℚ]·ĥ(O(D)) | missing | `[src]` RP/Faltings/RRToHodgeReverse.lean:`hodge_height_identity_of_rr_theta` | build it; instantiate it with R00 and H07 | R00, H07 · 2–5k · H |
| H09 | 408–410 | Thm 4(d): one positive sign and the stated negative index | missing | — | the signature, from H01, H04, H08 and the rank of Jac(K) | H08, H12 · 2–5k · H |
| H10 | 408–410 | negative semidefinite on every fibre-perpendicular hyperplane | missing | `[src]` RRToHodgeReverse:`hodge_index_nonpos_of_vertical_orthogonal_decomposition` | build it; the orthogonal decomposition comes from H02–H04 | H04, H08 · 1–2k · H |
| H11 | 407–410 | the numerical-triviality quotient is torsion in Jac(K) | missing | — | height zero ⇔ torsion | H08, H12 · 5–15k · H |
| H12 | 408–410 | that quotient is finite, by finiteness of the Mordell–Weil torsion | missing | — | Jac(K)_tors is finite (reduction mod p) | H05 · 10–30k · H |
| C01 | 410 | vertical components: genus and adjunction; no exceptional (−1)-curves on the semistable model | missing | `[src]` RP/Mumford/SemistableBookkeeping.lean (node lengths) | import from the semistability owner | Del · Del · Del |
| C02 | 410 | section adjunction (S,S) + (ω,S) = 0, including the metric at ∞ | partial | `actualRRHorizontalConstant_trace_intersection` | b_S = 0 for a section (O_E = O_K), from A07; κ_ω = (·,ω̂), from R00 | A07, R00 · <1k · K |
| C03 | 410 | ((2g−2)S − ω)² ≤ 0 for the degree-zero divisor of the source | missing | — | apply H10 | H10, C02 · 1–2k · H |
| C04 | 410 | Thm 5(b) for horizontal sections: (ω,S) ≥ (ω,ω)/(4g(g−1)) | missing | `[src]` RRToHodgeReverse:`canonical_section_bound_of_rr_theta` | build it; derive from C02 and C03 | C03 · 1–2k · H |
| C05 | 410 | Thm 5(b) for vertical and arbitrary effective D: (ω,D) ≥ (ω,ω)·deg D/(4g(g−1)) | missing | — | vertical D via C01; horizontal D by base change to sections | C04, C01, A05, X03 · 3–8k · H |
| C06 | 410 | Thm 5(a): (ω,ω) ≥ 0 | missing | `[src]` FC/CanonicalSquareNonnegativeReverse.lean:`canonical_square_nonneg_of_rational_effective_bounds` | build it; its inputs are R05 and C05 | R05, C05 · 1–3k · H |
| C07 | 411 | Remark: an upper bound for (ω,ω) in terms of K, g and the bad places would imply Mordell | missing | — | the conditional Parshin–Szpiro implication | C06, N03 · ≥50k (research) · H |

### §6 Noether's formula (pp. 411–416)

| ID | p. | statement | status | Lean now | remaining | deps · size · lane |
|---|---|---|---|---|---|---|
| N01 | 411 | classical family Noether: 12·deg p_*ω = (ω,ω) + δ | missing | `[src]` RP/DRR/Noether/{Boundary,Comparison,PoweredComparison}.lean; Deligne `drr_curve` (codex/mumford-branch) | import from the Deligne session | — · 0.5k adapter · Del |
| N02 | 411 | λ(p_*ω)^{⊗13} ≅ λ(p_*ω^{⊗2}) ⊗ O(Δ) on the stack of stable curves, with Δ = Δ₀ ∪ … ∪ Δ_{[g/2]} | missing (planned as the permanent hypothesis) | `[src]` RP/Mumford/GlobalMumford.lean | g ≥ 2: d4 `FaltingsMumfordInput`, a permanent hypothesis. g = 0, 1: import the Deligne session's proofs | — · 0.3–1k · Del (the d4 file is N's) |
| N03 | 412 [p✓] | Thm 6: χ(ω_X) = (1/12)((ω,ω) + δ), δ = Σ_v δ_v; δ_v = log q_v·#(singular points of F_v) for finite v; δ_v = ε_v·(an invariant of X_v) at ∞ | missing | `[src]` FC/NoetherReverse.lean:`noether_chiOmega_of_node_comparison` (conditional) | M7: 13χ(ω̂) − χ(ω̂²) = δ, from N02 and N11; χ(ω̂) = χ(Ô) and χ(ω̂²) = (ω,ω) + χ(Ô), from R00. The invariant is the Mumford norm defect −log‖s‖_w | N02, N04, N11, R00 · 1–2k · N |
| N04 | 412 | finite δ_v = log q_v · (number of nodes) | missing | `[src]` RP/DRR/Noether/Boundary.lean, RP/Mumford/SemistableBookkeeping.lean | global node gluing (semistability owner); then import | — · Del · Del |
| N05 | 412 | for g > 1, compactifying A_g(ℂ) adds an analytic subset of codimension g | missing | — | the boundary of A_g; nothing in the tree | — · ≥30k (research) · **Deligne** |
| N06 | 412 | an analytic isomorphism of line bundles on A_g, or on its finite covers, is a constant times an algebraic one | missing | — | GAGA on the compactification, plus Hartogs extension across the boundary from N05 | N05 · 10–30k · **Deligne** |
| N07 | 412–413 | the degree-2^{2g} covers Q → A_g (symmetric theta divisor) and P → M_g (theta characteristic), and the cartesian square over ℤ[1/2] | missing | — | the moduli functors and the Jacobian map | N05, D01 · 10–30k · **Deligne** |
| N08 | 413 | Siegel θ, the translated norm, and the det(Im τ) metric identities | partial | RP/Theta/Analytic/*:`riemannTheta`, `thetaChar`, `riemannTheta_add_period` | ‖θ‖ = det(Y)^{1/4}e^{−π ᵗyY⁻¹y}abs(θ) on Siegel space, and its identities in τ | D02 · 3–8k · Θ |
| N09 | 414 | the theta isometry transforms under the symplectic group up to μ₄ | missing | — | the theta multiplier and the modular transformation (D01's inversion formula) | N08, D01 · 5–15k · Θ |
| N10 | 414 | the determinant–theta norm anomaly exp(δ(X)/8) | missing | — | the family form of D04 | D04, N08 · 2–5k · Θ |
| N11 | 414–415 | family RR and the metrized relation between λ(ω)^{13} and λ(ω²) | missing | — | the Theorem-1 metrics on λ(p_*ω) and λ(p_*ω²), normalized by T1-N, make N02 an isometry for some metric on O(Δ); this uses H¹(X,ω) ≅ O_K (A06) | N02, T1-i, T1-N, A06 · 3–8k · N |
| N12 | 415–416 | the boundary coefficients c_i equal 1, by nodal degeneration | missing | — | one-node degenerations (N13) along each Δ_i | N13, N07, N04 · 10–30k · **Deligne** |
| N13 | 415–416 | one-node geometry Y² = Z² = −1, Y·Z = 1; generic spin cohomology vanishes | missing | Prop `SpinThetaVanishing` (RP/Theta/Core/Statements.lean; a statement only) | the node geometry is imported (Del); the spin part comes from theta T10–T11 | D01, Del · 5–15k · Θ |
| N14 | 416 | the archimedean Noether defect equals §3's δ(X) up to a universal constant | missing | — | compare N03's Mumford defect with D04 through N05–N13 (rev 2's M9) | N03, N06, N07, N09, N10, N12, D04 · 5–15k · N |

**Counts (78 in-scope rows).**

| status | §2 | §3 | §4 | §5 | §6 | total |
|---|---|---|---|---|---|---|
| built | 1 | 1 | 4 | 0 | 0 | **6** |
| partial | 5 | 9 | 3 | 1 | 1 | **19** |
| hypothesis | 0 | 0 | 0 | 0 | 0 | **0** |
| missing | 1 | 10 | 11 | 18 | 13 | **53** |

- Rows in progress: G01 (M3) and A02 (M5b). M5g also affects A04 and R00.
- 15 of the missing rows have a `[src]` file to build and import: T1-Θ, T2, R03, R08, H02, H03, H08, H10, C01,
  C04, C06, N01, N02, N03 and N04.

## 3. Owners and lanes (one owner per concept; file sets are disjoint)

| lane | concepts owned | files owned | name prefix |
|---|---|---|---|
| F | divisors and fibre divisors, values of the pairing, base change, Haar χ, the RR increments, the naive volume, the finite side of the RR corollary | rr/FaltingsRR*.lean except `*PartitionIndependence*` and `*ResidueDuality*`. New files: rr/FaltingsRR{FibreDivisor,HaarChi,BaseChange,NaiveVolume,Effective}*.lean | `actualRR…`, `ArithCoh.Faltings.RR.*` |
| K | the canonical divisor K, adjunction, the different b_E | rr/FaltingsCanonicalCartier*.lean, rr/FaltingsRRResidueDuality*.lean | `frrCanonical…` |
| arch | μ_Ar, the Laplacian, G, admissible metrics, the residue metric, the analysis for Theorem 2, Jensen | Arch/ComplexFibre{Arakelov,Bergman,Green}*.lean; rr/FaltingsRRPartitionIndependence*.lean; rr/FaltingsIface{OmegaMetric,Admissible}.lean; rr/FaltingsArakelov{Admissible,Volume}*.lean | `arakelov…` |
| Λ | the λ metric (Theorem 1 (i)–(iii), uniqueness, word independence, normalization), principal divisors (M5b), RR as in the paper | rr/FaltingsLambda*.lean, rr/FaltingsIfaceLambdaMetric.lean, rr/FaltingsArakelovPrincipal*.lean | `faltingsLambda…`; `arakelovPrincipal…` is reserved to M5b |
| Θ | periods, θ, the Jacobian, Θ = W_{g−1}, spin, the θ-metric, δ(X), Siegel θ | RP/Theta/** | `ArithCoh.Theta.*` |
| H | Hodge index, heights, positivity (§5) | rr/FaltingsHodge*.lean; the `[src]` §5 files are built where they are | `faltingsHodge…` |
| N | Noether (N03, N11, N14), moduli (N05–N07, N12), interfaces d1, d4 and d5 | rr/FaltingsNoether*.lean, rr/FaltingsModuli*.lean, rr/FaltingsIface{Pairing,Mumford,Delta}.lean | `faltingsNoether…`, `faltingsModuli…`, `faltingsDelta…`, `mumfordNormDefect` |
| Del (external) | the Mumford isomorphism (all g; a permanent hypothesis for g ≥ 2), semistability, node charts, δ_p, connected fibres, LCI relative duality | their branch; we import | their names, kept stable (`drr_curve`) |
| Jorgenson (external) | `FiniteHolAtlas`, chart chains, `differentialSpace` | RP/Jorgenson/** | theirs |

Rules carried over from rev 2:
- **Plug-in rule.** The Deligne session's objects arrive by `import` once they are in HEAD. If their closure is too
  heavy, they are moved once into a `…Core` module. Until then they are typed hypotheses with *their* field names.
- **Retired.** `FaltingsRRResidueMetric` (no consumer) and the abstract `DetSystem` are retired. Copies of
  OmegaAdjKaehler are never imported twice.

## 4. Interfaces (each compiled together with its instance; rule (f)3)

- **d1** `ArakelovPairingSpec`: built. Still to add (M5b) is a separate Prop:
  `∀ f D, pair (arakelovPrincipal f) D = 0`.
- **d2** `ArakelovOmegaMetric`: built. Its Prop `OmegaAdmissible` is proved at A = μ_Ar by M4.
- **d3** `FaltingsLambdaMetric`: built, in fixed-word form. Still to add:
  - the per-place, any-word form (M5f);
  - isometry invariance (M8c);
  - the normalization (M5d).
- **d4** `FaltingsMumfordInput` (rr/FaltingsIfaceMumford.lean, N lane, written in M16). Its producer is the Deligne
  session, and it is permanent for g ≥ 2. Fields:
  - `s`, a generic section of λ(ω)^{⊗13} ⊗ λ(ω^{⊗2})^{⊗−1};
  - `isMumford`;
  - `ord : ordAt p s = nodeCount C p`.

  Also defined: `mumfordNormDefect := −log‖s‖_w`. `isMumford` stops the hypothesis from being "any section with
  divisor Δ".
- **d5** `faltingsDelta` and `FaltingsDeltaSpec.unique` (rr/FaltingsIfaceDelta.lean, N lane, written in M16). The
  instance is D04 (M8c). Until that instance exists, no theorem may take a `FaltingsDeltaSpec` as a free hypothesis.
- **d6** `ArakelovAdmissible` (rr/FaltingsIfaceAdmissible.lean, arch, M14). It is the line-bundle version of d2's
  Prop.
- **d7** the height and Pic^{g−1} interface for H05–H08 (rr/FaltingsHodgeIface.lean, H lane). It is written at the
  start of M18, before any H05–H08 code.

## 5. Milestones (ordered; each covers the rows listed)

Old milestone names keep their old meaning. M6 (height), M10 (g = 1 regression) and M11 (optional §5) are retired.

**Done.**
- **M0** advanced A04, T1-iii (fixed word), T1-U (fixed word) and T3-∞: public names, d1–d3 and the corollaries.
- **M1**: the ℙ¹ instance of R00.
- **M2**: T3-D. It also supplied omega_rel and eOmega for R00.
- Before rev 2: G03, T3-V and T3-H.

**In progress (do not restart).**
- **M3** (arch): G01.
- **M5b** (Λ): A02.
- **M5g** (arch): discharge `hcore` and `hlog`.

| milestone | lane | rows | after | size |
|---|---|---|---|---|
| **Wave 1: start now. All parallel, with disjoint files** | | | | |
| M12 §2/§4 bookkeeping | F | A01, X01, A05, X03, R01, R02, R03, R04, R07 | — | 13–31k |
| M13 adjunction and the different | K | A07, C02 (finite part) | — | 2–6k |
| M14 admissibility, spectrum, smoothing | arch | A03 (d6), G04, G02, T2-b | — | 10–30k |
| M5f per-place word independence | Λ | T1-W, T1-iii | — | 5–20k |
| M8a theta T2–T5, inversion, O(Θ) metric | Θ | D01 (analytic half), D02 | Jorgenson hash | 13–33k |
| M15 fibre algebra | H | H01, H02, H03, H04 | A01 (M12), with a typed hypothesis until then | 4–10k |
| M16 Noether interfaces | N | N02 (d4), d5, and the statement of N03 with its inputs as hypotheses | — | 1–3k |
| M9m-probe moduli feasibility (1 week, then commit) | N | N05, N06 | — | ≥40k |
| MDel imports, as Del delivers | Del → us | A06, C01, N01, N04, N02 (g = 0, 1), node geometry for N13 | Del | 1–3k adapters |
| **Wave 2: after M3** | | | | |
| M4 residue admissibility | arch | G05 | M3, M14 | 30–80k |
| **Wave 3** | | | | |
| M8b theta T6–T11 | Θ | D01 (complete), N13 (spin part) | M8a | 45–115k |
| M8c Theorem 1 and δ | Θ + Λ | T1-Θ (Θ), T1-i, T1-ii, T1-U (Λ), D03, D04, D05 (Θ) | M8b, M5f, M3 | 28–83k |
| M5d normalization | Λ | T1-N | M5f, MDel (A06) | 1–3k |
| M5ce RR as in the paper | Λ | R00 and X02. The numeric part needs M4, M5b and M5g. The restatement for admissible L̂ needs M8c and M5d | see left | 1–3k |
| **Wave 4** | | | | |
| M7 Noether as printed | N | N11, N03 (discharging the M16 hypotheses; Mumford stays a hypothesis) | M5ce, M5d, M8c, MDel | 4–10k |
| M17 Theorem 2 and the RR corollary | arch + F | T2-a, T2, R06, R10 (arch); R08, R09, R05 (F) | M8c, M5ce, M14 | 14–36k |
| M9θ Siegel θ | Θ | N08, N09, N10 | M8c | 10–28k |
| M9m moduli | **Deligne session** | N05, N06, N07, N12 | probe, M8b, MDel | 60–120k |
| M18 heights and Theorem 5 | H + Θ | H05, H06 (Θ), H07, H08, H09, H10, H11, H12, C03, C04, C05, C06 | M5ce, M8c, M15, M17, d7 | 61–177k |
| **Wave 5** | | | | |
| M9 archimedean identification | N | N14 | M7, M9θ, M9m | 5–15k |
| M19 Mordell remark | H | C07 | M18, M7 | ≥50k |

**Coverage.** Every one of the 78 rows appears above, either as done or in exactly one milestone. C02 has its
finite part in M13 and closes with R00 (M5ce). N13 is split between the theta spin part (M8b) and the node geometry
(MDel).

**Critical path.**
- **Overall:** M8a → M8b → M8c → M7 → M9, i.e. theta, then Theorem 1(i) and δ(X), then the printed Theorem 6, then
  N14.
- **N14 also waits on the moduli chain** M9m (N05 → N06 → N07 → N12). This chain has no foundation in the tree, so
  its probe runs in wave 1.
- **The analytic chain** M3 → M4 → M5ce is near-critical. It merges at M7.
- **Printed Theorem 6 (N03) also needs T1-i.** Theorem 6 says δ_v is an invariant of X_v, and the per-place norm is
  canonical only after T1-i. So theta lies on N03's path as well.
- **§5** (M15 → M18 → M19) does not feed N03. It is in scope, gated by M5ce and M8c.

**Totals.** About 0.35–0.85M new lines. The research-scale items are T6 (markings), N05–N07 and N12, H05, H12 and
C07. For comparison, the closure of the current RR is 280k lines.

## 6. Out of scope (listed only)

- **§7 Elliptic curves (pp. 416–419).**
  - E01: complex torus, η and θ.
  - E02: Δ = η²⁴.
  - E03: Green formula.
  - E04: the norm of dz.
  - E05: δ = −log‖Δ‖ − 8 log 2π.
  - E06: theta special values and the Fourier eigenbasis.
  - E07: the Green Fourier series, with summation limit log 2.
  - E08: Theorem 7(a), ω² = 0.
  - E09: Theorem 7(b), the η/Δ Noether formula.
- **§8 Zeta functions (pp. 419–424).**
  - Z01–Z07: the setup, the divisor series and the fixed-class pole.
  - Z08–Z13: proper loci, class sums and Theorem 8.
  - Z14–Z16: the density corollary and irreducibles.
  - Z17–Z21: Theorem 9(a,b) and the closing remark.

## 7. In-scope items that rev 2 dropped or marked optional

- **§2.**
  - A01: full fibre divisors.
  - A03: admissibility of O(D) metrics.
  - A05: projection formula and base change.
  - A07: b_E = −½ log N(𝔇). Rev 2's leftover item 7 marked it "optional".
- **§3.**
  - G02: the spectral expansion.
  - Theorem 2 entirely: T2, T2-a, T2-b.
  - D03: the θ-multiple statement.
  - D05: separating-node degeneration.
- **§4.**
  - The additivity and rank-one lemmas of X01.
  - X03: base change of χ.
  - The naive-volume remark R01–R04.
  - The corollary R05–R10.
- **§5, all of H01–H12 and C01–C07.** Rev 2 decision 0.2 called §5 an optional lane. Its M11 mapped only 4(a).
- **§6, N05–N10, N12 and N13.** Rev 2 did not itemize them. It folded them into M8/M9, gave M9 "no credible
  estimate", and proposed turning N14 into a permanent hypothesis. N05–N07 and N12 had no owner.
- **Statements rev 2 restated instead of copying.** Theorem 6 was given in the h(X)/Moret-Bailly form, and a
  property "(iv)" was attached to Theorem 1. Both are corrected here from the PDF.

## (f) Coordination rules (kept verbatim from rev 2)

1. **One owner per file and full name.** Prefixes:

   | lane | prefix |
   |---|---|
   | Noether | `faltingsNoether…`, `faltingsHeight…`, `faltingsDelta…`, `mumfordNormDefect`, `FaltingsIface*` |
   | Λ | `faltingsLambda…` |
   | K | `frrCanonical…` |
   | arch | `arakelov…` |
   | F | `actualRR…`, `ArithCoh.Faltings.RR.*` |

   Before adding a name, run `git grep -n "def <n>\|theorem <n>\|structure <n>\|abbrev <n>"` over HEAD and over
   mumford, drr, faltings and jorgenson. **No new `private` declaration may be reached by `mkPrivateNameCore`
   from another file**; make the declaration public instead (S7). Do not reference new `_proof_N` names (critic
   M1).
2. **Re-export, never copy.** Port byte-identical, or log the port with its source commit. Keep the names
   `m5DeltaF` and `drr_curve` stable.
3. **Interfaces with instances.**
   - Concrete defs are unfolded only in their instance file.
   - A second construction of an existing concept needs an equality theorem in the same commit, or it is
     retired.
   - **No hypothesis structure may carry a free field that also occurs in the conclusion** (the S4 lesson).
4. **Compile as you go.**
   - No file over 400 lines without a green `lake build <module>`; at most one unbuilt file per agent.
   - Every theorem has a written type.
   - `#print axioms` goes in the paired Audit file.
   - Check with `lake` (8M heartbeats), not `tl.sh` defaults (critic N6).
5. **Budgets.**
   - ≤ 60 s per declaration and ≤ 300 s per file.
   - ½ day per theorem attempt. After 2 failures, write an obstacle note here.
   - Re-estimate a milestone at 50% of its budget.
6. **Freezing.** An interface is frozen only after it has compiled together with its instance. A change after
   that needs a note here and a check of every consumer.
7. **Status words:** built / checked (receipt re-run) / src / hyp / conj. A conditional theorem must list its
   hypotheses in its docstring.

**Rev 3 additions to rule 1** (the rules above are unchanged):
- New prefixes: Θ lane `ArithCoh.Theta.*`; H lane `faltingsHodge…`; N lane `faltingsModuli…`.
- `FaltingsIface*` files belong to the lane named for each interface in §4.
- The register's status words (built / partial / hypothesis / missing) are defined in the header. Rule 7's words
  still apply to receipts.
