# Roadmap: Faltings 1984, §2–§8 (the whole paper after the introduction)

Revision 3, 2026-10-31. Branch `claude/gifted-allen-66nogn`, HEAD `971789ac7`. Rewritten from scratch. This is a
read-only survey: nothing was compiled and git was not touched.

Revision 4, 2026-10-31 (extension of rev 3). §7 and §8 are now in scope. It adds register rows E01–E09 and Z01–Z21,
lanes E and Z, interfaces d8–d9, milestones M20a–M20d, M21a–M21f and M22, and decisions 8–12. Rows, milestones and
decisions of rev 3 are unchanged except for cross-references. Rev 4 statuses were checked on the branch with `ls`
and `grep` (`.olean` presence and age; `sorry`/`axiom` scan). The PDF was re-read for pp. 416–424.

Revision 5, 2026-10-31 (recalibration; read-only survey, nothing compiled, git untouched). This revision:
- inventories the heat-kernel, spectral and regularity work (§1a);
- rechecks every Prop that was blocked on Weyl's lemma or a C⁰ estimate (§1b);
- removes Weyl's lemma and the C⁰ estimate as milestones;
- rewrites the milestone order and the critical path (§5, "Rev 5" block);
- updates the register statuses that recent work touched. Every status was checked with `ls` and `grep` against
  `.lake/build/lib/lean` on HEAD `abf06906a`.
Two new status words are used: **conditional** and **Del-proved** (defined below). Rows, IDs and decisions of rev 4
are otherwise unchanged.

Revision 8, 2026-11-12: recount per Faltings result (§2–§7; Theorem 8/§8 out of scope by decision 13) with the
remaining hypotheses of each final theorem classified and `#print axioms` checked, a table of the named classical
citations, and the decision that Faltings' residue-Serre metric on λ(O) (`faltingsLambdaNu0Canonical`, `_serre`
theorems) is canonical; `faltingsLambdaNu0` is off by `π` (`π^g` in genus `g`). See "Rev 8 recount" below.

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
- **conditional** (rev 5): built Lean, with no `sorry`, proves the row from named Props that are not yet proved.
  The Props are listed in the status cell.
- **Del-proved** (rev 5): the Deligne session reports a proof, but the proof is in no ref of this clone. We consume
  it through a built interface shape.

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
13. **Theorem 8 is out of scope (user decision, 2026-10-31; supersedes decision 8 for §8).** All work on Theorem 8
    and on what consumes it stops. That covers Z03–Z13 (the decomposition, the fixed-class series and fundamental
    region, the envelope), the Corollary Z14–Z15, Z16, and Theorem 9 (Z17–Z20). Existing §8 files stay as built and
    are not extended. `hdual` (A06 all-D duality) stays in scope, because §4 R08 and the Corollary to Theorem 3 use it.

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
| in progress | rev 4: M3 (μ_Ar area density); M5b (principal divisors pair to zero); M5g (discharge `hcore` and `hlog`) | **rev 5:** M3 is built, modulo `ComplexFibreCanonicalBasePointFreeness`. M5b is conditional. M5g is still in progress (rr/FaltingsRRPartitionIndependenceFull.lean, no `.olean`). See §5 "Rev 5" |
| §7 inputs, checked in rev 4 | RP/Theta/Analytic/GenusOne.lean:`riemannTheta_jacobiTheta₂`, `riemannTheta_fin_one`; Inversion.lean:`riemannTheta_inversion_unique` (g = 1), `ThetaInversionFormula`; ThetaMetric.lean:`thetaNorm` (at g = 1 this is p.416's ‖θ‖ = b^{1/4}e^{−πy²/b}abs(θ)), `thetaNormJac`; ThetaMetricIntegral.lean:`integral_thetaNormJac_sq`; ThetaParseval.lean:`fourierChar`, `integral_fourierChar`; Jacobian.lean:`periodLattice`, `Jac` | built, no `sorry`. Not yet reflected in rev 3's D01/D02 rows (left unchanged here) |
| §7 inputs, `[src]` | RP/Mumford/WeierstrassDiscriminant.lean:`weierstrassDelta_weight12`, `weierstrass_sectionOrd`, `weierstrass_mumford_trivialization` (Del's Mumford directory; hypotheses for the Hodge line) | `[src]` |
| §8 inputs, `[src]` | 52 files FC/DivisorZeta*.lean, plus FC/{ClosedPointResidueDegree, EffectiveDivisorQuadraticBound, FiniteFieldSquareCoverContrast, IrreducibleDivisorPoleReverse, QuadraticBadImageLocus, ReducibleDivisorPoleGap, ReverseDivisorClassExpansion, ReverseNoetherToOriginalFibreGaussian, ReverseNoetherRRHodgeZetaGlue}.lean; RP/Lattice/Poisson.lean:`ArithCoh.tsum_eq_tsum_fourier`; audits RP/Verification/FaltingsZ0{4,7}*Audit.lean, FaltingsZ13UniformPackingAudit.lean, FaltingsReverseWaveP424Audit.lean | `[src]`: no `.olean`, no `sorry`. 40 of the DivisorZeta files still use pre-`module` `import` headers and must be ported when they are built |
| Mathlib reuse for §7/§8 (pinned v4.28.0) | `ModularForm.eta`, `ModularForm.eta_ne_zero`, `ModularForm.logDeriv_eta_eq_E2`; `EisensteinSeries.G2_S_transform`, `E2_slash_action`; `CuspForm`; `ModularFormClass.levelOne_weight_zero_const`; `jacobiTheta₂`, `jacobiTheta₂_functional_equation`, `jacobiTheta_S_smul`; `PeriodPair.weierstrassP`, `PeriodPair.g₂`, `PeriodPair.g₃`, `derivWeierstrassP_sq`; `WeierstrassCurve.exists_isMinimal`; `LSeries`, `hasSum_mellin`, `LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_and_nonneg`; `NumberField.mixedEmbedding.fundamentalCone`, `volume_normLeOne`, `NumberField.Ideal.tendsto_norm_le_and_mk_eq_div_atTop`; `Nat.infinite_setOf_prime_and_modEq` | **absent from Mathlib:** Δ (`ModularForm.delta` does not exist), the transformation η(−1/τ) = √(−iτ)η(τ), dim S₁₂(SL₂ℤ) = 1, the Jacobi triple product, Mordell–Weil, Chebotarev |

## 1a. Heat-kernel, spectral and regularity inventory (rev 5)

"Built" means: the `.olean` is newer than the source, and grep finds no `sorry` or `axiom` in code. `[src]` means the
file has no `.olean` on this branch. Paths: `Arch/` = RequestProject/Archimedean/, `PE/` =
RequestProject/Analysis/PlanarElliptic/. All `Arch/` statements hold for an arbitrary smooth area density A.

| # | topic | main declarations (file) | on our branch |
|---|---|---|---|
| 1 | spectral theory of Δ_F (G02) | Arch/ComplexFibreGreenSpectralHilbert.lean; Arch/ComplexFibreGreenSpectralExpansion.lean: `arakelovScalarEigenbasis` (a Hilbert eigenbasis of L²(μ_A)), `arakelovFaltingsEigenvalue_finite_le` (discreteness), `arakelovFaltingsSpectralGap`, `arakelovFaltingsEigenvalue_eq_zero_iff` (kernel = constants), `arakelovScalarGreenOperator` 𝒢 with `_hasSum` (𝒢f = −Σλ⁻¹⟨φ,f⟩φ), `_form_bounds` (0 ≤ ⟨f,−𝒢f⟩ ≤ λ₁⁻¹‖f‖²), `_of_graph`, `_kernel` (𝒢 is integration against g = log G) | built |
| 2 | resolvents and carriers | Arch/ComplexFibreScalarWeakResolvent, …ScalarResolventUniqueness, …IntegratedWeakResolvent, …IntegratedResolventComparison; Arch/ComplexFibreScalarAreaL2Equivalence.lean:`complexFibreUnitLineScalarAreaL2Equiv` (the unit-line completion ≅ L²(μ_A)) | built |
| 3 | elliptic regularity on X_σ | Arch/ChartWeakWeylLemma.lean:`ChartWeaklyHolomorphicOn.exists_contDiff_ae_eq_nhds` (weak-∂̄ Weyl lemma in a chart); Arch/ChartWeakDbarSmoothRegularity.lean; Arch/ComplexFibreIntegratedDbarSmoothRegularity.lean:`complexFibreIntegratedGlobalGraph_smooth_primitive`; Arch/ComplexFibreIntegratedAdjointSmoothRegularity.lean; Arch/ComplexFibreScalarPositiveSmoothRegularity.lean:`complexFibreScalarPositiveDbar_exists_smooth_input` (L u smooth ⇒ u smooth) | built |
| 4 | Dolbeault–Hodge on X_σ | Arch/ComplexFibreIntegratedGlobalClosedRange.lean:`complexFibreIntegratedGlobalGraphDerivative_isClosed_range`; Arch/ComplexFibreIntegratedHarmonicOne.lean (harmonic representatives of the L² cokernel of ∂̄); Arch/ComplexFibreHarmonicOneLocalRegularity.lean; Arch/ComplexFibreHarmonicOneSmoothRepresentative.lean:`…_metricConjugate_analyticOnNhd` (harmonic (0,1)-forms are smooth, with holomorphic conjugate coefficient) | built. `[src]`: …IntegratedFiniteWeakH1, …IntegratedOneZeroEigenspace, …IntegratedHarmonicKernel, …IntegratedHeatZeroModes |
| 5 | Green function, one variable at a time | Arch/ComplexFibreGreenOffPoleRegularity.lean:`complexFibreMultiplicativeGreen_contMDiffOn_compl_pole`, `_continuous`; …GreenReciprocity; …NormalizedGreenPotential; …NormalizedGreenGermLaplacian; Arch/M5ArakelovGreen.lean; Arch/ChartCutoffLogParametrix.lean | built. **Joint (two-variable) regularity: absent** |
| 6 | planar elliptic lane (foundation worker) | PE/Weyl.lean:`weylLemmaPlane : ArithCoh.Theta.WeylLemmaPlane`; PE/C0Estimate.lean:`abs_le_of_laplacian_bound`, i.e. for C² t with abs(Δt) ≤ M on closedBall a R and x ∈ ball a (R/2), abs(t(x)) ≤ 4/(πR²)·‖t‖_{L¹(B(a,R))} + MR²/8; PE/{Mollifier,RadialMeanValue,ConvolutionLaplacian}.lean:`convolution_mollifier_eq_of_harmonic`, `laplacian_convolution_eq_zero_of_weak` | built (PE/Audit.lean has no `.olean` yet) |
| 7 | heat semigroup and heat trace | Arch/ComplexFibreIntegratedSpectralHeat.lean:`complexFibreIntegratedHeatReal` (e^{−tL}: semigroup, contraction, strong continuity); …IntegratedHeatSpectralSummability (Σe^{−tλ} ≤ C/t); …IntegratedHeatDiagonalTrace; …IntegratedHeatTraceAsymptotic; …IntegratedHeatTwoTermExpansion; …IntegratedHeatZeta{Continuation,Holomorphy}; …IntegratedZetaDeterminant; HeatConstructedZeta*; QuillenHeatZeta* | `[src]` |
| 8 | constructed heat kernel K_t(x,y) | Arch/ComplexFibreFrozenHeatParametrix*, …FrozenResidualResolvent*, HeatKernelParametrix*, HeatKernelResidual*, HeatKernelSchur*. Its results: a kernel on the finite chart array for 0 < t ≤ τ; `complexFibreFrozenCorrectedCountedKernel_stripContinuous` (jointly continuous in (t,x,y) for t ≥ δ); `MeasureHeatKernelEnvelope` (row and column mass ≤ p(t), sup ≤ p(t)/t); HeatKernelResidualSeparatedBound (off-diagonal bounds for the residual); `complexFibreFrozenCorrectedOperator_eq_integratedHeat` (it is the kernel of e^{−tL} on the line L² completion) | `[src]`. Smoothness in (x,y) is **not** proved: there is continuity only |
| 9 | short-time expansion | Arch/ChartHeat*Coefficient*, ChartHeat*Asymptotic* (~120 files): the first and second local coefficients of the **diagonal** trace | `[src]`. There is no pointwise off-diagonal expansion |
| 10 | Green as a heat integral, G = ∫₀^∞ (K_t − 1/V) dt | — | **absent.** No file mentions both a heat kernel and `complexFibreMultiplicativeGreen` or `arakelovGreenKernel` (grep) |
| 11 | eigenfunction sup bounds | — | **absent.** Derivable from row 8: abs(φ(x)) ≤ e^{tλ}·‖K_t(x,·)‖_{L²}·‖φ‖ |
| 12 | smoothing kernels for T2-b (a)–(d) | rr/FaltingsArakelovVolumeKernelFamily.lean:`arakelovSmoothingKernels` (normalized chart indicators, not heat kernels) | built |
| 13 | Jorgenson branch (`origin/jorgenson/branch` @ `607420402`) | RP/Jorgenson/Surface/AtlasPort/** (329 files, including UniformHeat/Gen and Gen2): ports of rows 2–9 to `LineAtlas`, no `sorry` (`git grep`). Also RP/Jorgenson/ForwardArakelovGreen.lean (spectral Green on an abstract `LaplaceSpectrum`), AtlasPort/ForwardJorgensonConformal{Duhamel,HeatVariation}.lean (Polyakov inputs) | only AtlasPort/Core.lean is on our branch (built). The rest cannot be checked from our `.lake` |

Summary: the **spectral and regularity half** of the stream (rows 1–6) is built. The **pointwise heat-kernel half**
(rows 7–9) is `[src]`, 327 of 335 heat/zeta/resolvent files. Rows 10 and 11 exist nowhere.

## 1b. Props that were blocked on Weyl's lemma or a C⁰ estimate, rechecked (rev 5)

Route **S** is the spectral route, and every input it needs is built (rows 1–6). Route **H** is the pointwise
heat-kernel route. It needs rows 7–8 built, row 10 written, and two bridges: chart array → X_σ, and line → scalar
L². The Props are those of rr/FaltingsArakelovVolume{JointRegularity,KernelFamily}.lean,
rr/FaltingsArakelovAdmissibleOmegaResidue.lean, Arch/ComplexFibreArakelovAreaDensity.lean and
RP/Theta/Analytic/WeylLemma.lean.

| Prop | consumer | discharged? | exact route | milestone |
|---|---|---|---|---|
| `ArakelovScalarC0Estimate` | `ArakelovGreenJointRegularity` (route (b) of JointRegularity.lean) | **yes, route S** | Take a smooth t with ∫t dμ = 0 and abs(Δ_F t) ≤ B. (1) ‖t‖_{L²} ≤ λ₁⁻¹‖Δ_F t‖_{L²} ≤ λ₁⁻¹V^{1/2}B, by `arakelovScalarGreenOperator_of_graph` and `arakelovFaltingsSpectralGap`. (2) On finitely many chart discs of uniform radius, Δ_Euclid t = −2πA·Δ_F t (the chart coefficient of `complexFibreSmoothScalarFaltingsLaplacian`). `abs_le_of_laplacian_bound` then gives abs(t) ≤ c₁‖t‖_{L¹} + c₂B. (3) ‖t‖_{L¹(μ)} ≤ V^{1/2}‖t‖_{L²}. Route H also works: Duhamel t − e^{−τL}t = ∫₀^τ e^{−sL}Lt ds, the row-8 envelope and the gap. It costs the 327-file build | a ≤ 1k lemma inside **MJR**. It is no longer a milestone |
| `ArakelovGreenJointRegularity` | `ArakelovSmoothingClaim` (T2-b, Theorem 2) | **yes, route S** | Use route (b) as recorded in JointRegularity.lean. Take the canonical parametrix Γ(x,y) = Σ_i χ_i(x)χ′_i(y) log abs(z_i(x) − z_i(y)), with χ′_i = 1 near supp χ_i. Then ρ(x,·) = g(x,·) − Γ(x,·), minus its mean, is smooth: use off-pole smoothness (row 5) and the holomorphic transitions. Also Δ_F ρ(x,·) = F(x,·) with F jointly continuous. The C⁰ lemma above, applied to ρ(x,·) − ρ(x′,·), gives joint continuity, and with it the log split near the diagonal. Route H: G = −c∫₀^∞(K_t − V⁻¹)dt, using strip continuity, the separated residual bounds as t → 0 and the gap as t → ∞. It needs rows 7, 8 and 10 | **MJR** |
| `ArakelovSmoothingClaim` | T2-b, hence T2 | yes, once JointRegularity holds | it is already reduced in-file to JointRegularity plus the proved local `arakelovLogConvolution_lower` | **MJR** |
| `ArakelovGreenDiagonalRegularization` | M4 (G05) | **yes, but not by heat** (row 8 gives continuity, not C^∞) | From MJR, H(z,w) = log G − log abs(w − z) is jointly continuous. In a chart, Δ_w H(z,w) = c·a(w) with a the area coefficient, independently of z, by the Green equation and `arakelovGreenLog_chart_laplacian`; the same holds in z. So h = H − α(z) − α(w), where Δα = c·a locally, is separately harmonic and jointly continuous. `convolution_mollifier_eq_of_harmonic` (PE) in each variable gives h = (ρ_ε ⊗ ρ_ε) ⋆ h on a smaller bidisc, so h is C^∞. No Weyl lemma is needed, because each slice is already smooth | **MDR** |
| `ArakelovGreenBergmanIdentity` | M4 (G05); also T1-Θ's two-point ∂∂̄ identity [A2] | **yes, by Dolbeault–Hodge** (rows 1, 4), not by heat | (1) k = ∂_z∂̄_w H is smooth (MDR). (2) ∂̄_z k = ∂̄_w(Δ_z H) = 0. (3) Chart covariance holds, because ∂_z∂̄_w log abs(q(z,w)) = 0 for holomorphic q. So z ↦ k(z,w) is a holomorphic 1-form and w ↦ k is conjugate-holomorphic, and k = Σ c_{ab} ω_a(z) conj ω_b(w) over an orthonormal basis (`ComplexFibreUnitCorrectedHolomorphicForms`, built). (4) Pair with ω_b on X minus an ε-disc and apply planar Stokes (`integral_dx_dy_sub_dy_dx_eq_zero`) with a partition of unity: the boundary circle gives (π/2)ω_b(z). Cross-check: the operator identity Id = Π_ℋ + ∂̄L⁻¹∂̄* on L²Ω^{0,1}, from closed range and 𝒢 | **MBerg** |
| `WeylLemmaPlane` (THETA H3) | theta T5 | **already proved** (`weylLemmaPlane`, PE/Weyl.lean, built), and not used on the rev 5 route | THETA_PACKAGE_PLAN.md T5 is rewritten as Dolbeault steps D0–D5. card κ ≤ genus comes from row 4: the class map from closed real forms modulo exact ones into ℋ^{0,1} ≅ conj(holForms). The heat semigroup is not used | **MT5D** |
| `ComplexFibreCanonicalBasePointFreeness` | G01 (μ_Ar), the `hbpf` of M4 | **yes, by Dolbeault–Hodge** (rows 3–4) and Mittag-Leffler; no RR, no heat | (1) Let p be a common zero of all holomorphic forms. Put h = χ/z_p, with χ a cutoff at p. (2) ∂̄h is a smooth (0,1)-form. Its pairing with each harmonic conj ω is, by residue, 2πi·(coefficient of ω at p) = 0. (3) By closed range there is u ∈ L² with ∂̄u = ∂̄h, and u is smooth (row 3). So f = h − u is meromorphic with one simple pole, at p. (4) For every holomorphic ω, fω is holomorphic, since ω(p) = 0. So ω ↦ fω is an endomorphism of the nonzero finite-dimensional space of forms. An eigenvector gives (f − λ)ω = 0, hence ω = 0 by the identity theorem on the connected X_σ (`complexRationalPoint_preconnected`). This is a contradiction. The same step, by induction on D, gives analytic RR on X_σ (theta T9) | **MDol** |
| other M4 Props | — | not Weyl/C⁰ items | `ArakelovOmegaFrameChartCompatible`: being proved (rr/FaltingsArakelovAdmissibleOmegaFrameChart.lean, in progress, no `.olean`). `ArakelovOmegaGenusComparison`: GAGA plus flat base change, MGAGA. M5b's `ArakelovPrincipalLocalStructure`: local analysis f = z^n u with G03's pole structure, M5b-close | — |

## 2. Register (paper order)

Columns: ID · printed page · statement · status · the Lean that carries it now · remaining work · deps · size · lane.

### §2 Review of Arakelov's work (pp. 389–392), from S2.1–S2.5

| ID | p. | statement | status | Lean now | remaining | deps · size · lane |
|---|---|---|---|---|---|---|
| A01 | 389–392 | Arakelov divisors D = Σ n_C·C + Σ_w r_w·F_w on the regular X: C runs over codim-1 primes (horizontal or vertical), n_C ∈ ℤ, r_w ∈ ℝ; full fibres F_p with multiplicities; generic degree | **built** (rev 5, M12): rr/FaltingsRRFibreDivisor.lean:`actualRRFibreDivisor`, `actualRRFiniteOrdDivisor`; rr/FaltingsRRFibreDivisorHodge.lean | rr/FaltingsRRPublicNames.lean:`RR.Prime`, `RR.Divisor`, `RR.divisorSheaf`; rr/FaltingsActualNativeSignedEuler.lean:`actualRRPrimeGenericDegree` | define the full fibre divisor F_p = div(ϖ_p), using `frrCanonicalOrdAt`, with its components C_i and multiplicities a_i | — · 1–2k · F |
| A02 | 389–392 | principal Arakelov divisor div̂(f) for f ∈ K(X)^×: finite part from valuations, F_w parts from the Green norm; (div̂f, D) = 0 | **conditional** (rev 5, M5b): rr/FaltingsArakelovPrincipalGreen.lean:`arakelovPrincipal_pair_eq_zero_of_local`, from Prop `ArakelovPrincipalLocalStructure` (M5b-close) | rr/FaltingsCanonicalCartierOrder.lean:`frrCanonicalOrdAt` (ord_p on K(X)^×); FC/ArakelovPrincipalProductFormula.lean:`principalLogDegree_eq_zero`; FC/ArakelovPairingReverse.lean:`arakelovPairingReverse_base_principal_zero` (constants only) | M5b: define `arakelovPrincipal f` with its F_w parts; prove pair = 0 from the Green equation and the product formula on K(E) | A01, A04, G03 · 3–10k · Λ |
| A03 | 389–392 | admissible hermitian metrics on line bundles over X_w (curvature = deg·μ); closed under tensor, inverse and pullback; metrized O(D) | **built** (rev 5, M14): d6 in rr/FaltingsIfaceAdmissible.lean | — (only the ω case exists, as Prop `ArakelovOmegaMetric.OmegaAdmissible`) | interface d6 `ArakelovAdmissible`: weak c₁ = deg·μ_A as in d2, closed under ⊗, ⁻¹ and pullback | G03 · 1–2k · arch |
| A04 | 389–392 | (D,E) = Σ_p (D,E)_p log Np + Σ_w ε_w(−log G_w(D_w,E_w)); bilinear and symmetric; (D,F_w) = ε_w deg D_K; (F_v,F_w) = 0; self-pairing by pullback to the prime | built (any A) | rr/FaltingsRRActualIntersection.lean:`actualRRIntersection`; rr/FaltingsIfacePairing.lean:`ArakelovPairingSpec.actual` (`fibre_right`, `fibre_fibre`, `horiz_kernel`, `self_kernel`), `pair_unique`; RP/Faltings/RRVariation.lean:`AdditiveIntersection` | — (P-independence waits for `hcore`, M5g) | — · — · F (d1 file: N) |
| A05 | 389–392 | pullback to a prime: (D,E) = deg Ô(D) restricted to E; projection formula; base change O_K → O_K′ multiplies (·,·) by [K′:K] | partial (rev 5: the rank-one module case is in rr/FaltingsRRBaseChange.lean; base change of the surface and of the pairing is open) | rr/FaltingsRRHorizontalFixedWordRestrictionDegree.lean:`actualRRFiniteWordRestrictionDegree_eq_intersection` | base change of X, of the divisors and of `actualRRIntersection` to K′; regular model after extension (Del) | A04, X03 · 3–8k · F |
| A06 | 389–392 | relative dualizing sheaf ω_X (LCI); restricted to X_w it is Ω¹ | partial | RP/RelativeCanonical/OriginalRelativeAdjunctionLineCore.lean:`omegaAdj` (an adjunction candidate, not proved dualizing); rr/FaltingsRRActualGlobalIso.lean:`omegaAdjKaehlerIso` | relative duality for `omegaAdj`; trace isomorphism H¹(X,ω) ≅ O_K | — · Del · Del |
| A07 | 389–392 | adjunction: the residue isomorphism ω(E) restricted to E ≅ ω_{E/B} (isometric at ∞); (E, E+ω̂) = log N(𝔇_{O_E/O_K}) for horizontal E | **conditional** (rev 5, M13): the finite part is unconditional, rr/FaltingsCanonicalDifferentNorm.lean:`frrCanonicalHorizontalConstant_eq`, b_E = −½ log N(𝔇) + archimedean terms; the archimedean part is Prop `FrrCanonicalUnitFrameDiscriminant` | rr/FaltingsRRHorizontalTraceRestrictionIntersection.lean:`actualRRHorizontalConstant_trace_intersection` (2b_E + (E,E) + κ_ω(E) = 0); rr/FaltingsRRHorizontalAdjunctionProductFormulaTrace.lean:`actualRRHorizontalConstant_trace_restriction`; rr/FaltingsRRResidueDualityTate.lean:`traceDual_eq_jacobian_inv` (conditional on `hF`) | b_E = −½ log N(𝔇_{O_E}): discharge `hF` via (B⊗B)/ϖ ≅ B̄[X]/(f̄), then identify DW·DB⁻¹ with 𝔇⁻¹. Rev 2 marked this optional | A06, G05 · 2–5k · K |

### §3 Analytical part (pp. 392–403), from S3-A–S3-F

| ID | p. | statement | status | Lean now | remaining | deps · size · lane |
|---|---|---|---|---|---|---|
| G01 | 392–393 | μ_Ar = (i/2g) Σ_j ω_j∧ω̄_j, with ω_j L²-orthonormal in Γ(X,Ω¹): a smooth positive probability measure for g ≥ 1 | **conditional** (rev 5, M3 built): Arch/ComplexFibreArakelovAreaDensity.lean:`complexFibreArakelovAreaDensity` given `hbpf`; the one open Prop is `ComplexFibreCanonicalBasePointFreeness` (MDol, §1b) | Arch/ComplexFibreNonnegativeBergmanDensity.lean (normalized and nonnegative; finite-dimensionality is an explicit input); Arch/ComplexFibreBergmanPartitionIndependence.lean; `[src]` Arch/ComplexFibreCanonicalBergmanDensity.lean:`complexFibreCanonicalBergmanDensity` | M3: the forms have no common zero, dim = g, and the density is smooth; together these give a `ComplexFibreSmoothAreaDensity` | — · 5–20k · arch |
| G02 | 393–394, 399 | the Laplacian of μ: kernel = constants, discrete spectrum λ_m, and the expansion g(P,Q) = −Σ_m λ_m⁻¹ φ_m(P) φ̄_m(Q) (sign as on p.399) | **built** (rev 5, M14): Arch/ComplexFibreGreenSpectralExpansion.lean (§1a row 1) | Arch/ComplexFibreSmoothScalarLaplacian.lean:`complexFibreSmoothScalarFaltingsLaplacian`; Arch/ComplexFibreGreenPartitionIndependence.lean:`arakelovSmoothScalar_eq_zero_of_faltingsLaplacian` | compact resolvent, an orthonormal eigenbasis, and the L² expansion of G_A | G03 · 5–15k · arch |
| G03 | 393–394 | Green function: the Green equation with source μ − δ_Q; ∫ log G·μ = 0; G(P,Q) = G(Q,P); log G = log abs(z) + smooth near the diagonal | built (any smooth A; the μ_Ar instance comes with G01) | Arch/ComplexFibreMultiplicativeGreen.lean:`complexFibreMultiplicativeGreen` (`_pole`, `_chart_eventuallyEq`); Arch/ComplexFibreNormalizedLogPotential.lean:`complexFibreChosenLogSmoothCorrection_laplacian`, `complexFibreNormalizedLogPotential_integral`; Arch/ComplexFibreGreenReciprocity.lean:`complexFibreMultiplicativeGreen_reciprocity`; `arakelovMultiplicativeGreen_partition_independent`; `complexRationalPoint_preconnected` | — | — · — · arch |
| G04 | 393–394 | admissible metrics from G: ‖1‖ on O(P) at Q is G(P,Q); tensor law for O(D₁+D₂); O(P)[P] via the regular part; chart independence; curvature = deg·μ | **built** (rev 5, M14): rr/FaltingsArakelovAdmissiblePoincareLelong.lean:`arakelovGreenFramedMetric_admissible_uncond` | Arch/ComplexFibreCartierGreenWeight.lean (Cartier Green weights); `complexFibreLogRegularPart_continuous`; the point metric inside the fold (rr/FaltingsRRActualFiniteSignedNorm.lean) | curvature and admissibility of these metrics, stated through d6 | A03, G03 · 1–3k · arch |
| G05 | 393–394 | residue metric on Ω¹: ‖dz‖(P) = lim_{Q→P} abs(z(Q)−z(P))/G(P,Q); it is admissible for μ_Ar, i.e. c₁ = (2g−2)μ_Ar (Arakelov) | **conditional** (rev 5, M4): rr/FaltingsArakelovAdmissibleOmega.lean:`arakelovOmegaResidueMetric_omegaAdmissible`, from `hbpf` (MDol), `ArakelovGreenDiagonalRegularization` (MDR), `ArakelovGreenBergmanIdentity` (MBerg), `ArakelovOmegaFrameChartCompatible` (in progress) and `ArakelovOmegaGenusComparison` (MGAGA) | rr/FaltingsIfaceOmegaMetric.lean:`ArakelovOmegaMetric.residueMetric`, `arakelovOmegaResidue_tendsto`, Prop `OmegaAdmissible` (not proved); rr/FaltingsRRActualOriginalOmegaPointMetric.lean:`actualOriginalOmegaPointCore` | M4: prove `OmegaAdmissible` at A = μ_Ar, via the Bergman-kernel identity for ∂_z∂̄_w log G and diagonal regularization | G01, G02, G03 · 30–80k · arch |
| T1-i | 395 [p✓] (proof 396–397) | an isometric isomorphism of admissible bundles induces an isometry of the λ(RΓ)'s | missing | — | descent: on X^r, log(insertion metric / φ*θ-metric) is pluriharmonic, hence constant | T1-Θ, T1-W · 3–10k · Λ |
| T1-ii | 395 [p✓] | scaling the metric on L by α > 0 scales the metric on λ(RΓ) by α^{χ(L)}, where χ(L) = deg L + 1 − g | partial | rr/FaltingsIfaceLambdaMetric.lean:`FaltingsLambdaMetric.scale_fibre`; rr/FaltingsRRActualNumericalInfinity.lean:`actualRRGreenLambdaNorm_infinite_action` (only for D + t·F_w) | general admissible L, once T1-i identifies L with Ô(D) up to a constant | T1-i, A02 · <1k · Λ |
| T1-iii | 395 [p✓] | for a divisor D and a point P, λ(RΓ(O(D))) ≅ λ(RΓ(O(D−P))) ⊗ O(D)[P] is an isometry | partial | rr/FaltingsIfaceLambdaMetric.lean:`faltingsLambdaFold_insertH`, `faltingsLambdaFold_insertV`, `faltingsLambdaFoldMetric` (along `d.support.toList` only); RP/DRR/Divisor/CurveInsertionMaps.lean:`arithmeticInsertion` | for all D and P, at each place: this follows from T1-W | T1-W · (in T1-W) · Λ |
| T1-U | 395 [p✓] | the metrics are unique up to one common scalar | partial | rr/FaltingsIfaceLambdaMetric.lean:`FaltingsLambdaMetric.unique` (fixed word, given ν0); `[src]` FC/DeterminantFrameUniquenessReverse.lean | extend to every admissible L, via T1-i | T1-i · <1k · Λ |
| T1-W | 396 | the insertion-defined metric does not depend on the order of the points (this uses G(P,Q) = G(Q,P)); repeated points use the regular part | partial | rr/FaltingsRRCorollaries.lean:`actualRRFixedWordChi_perm` (numeric χ only); `[src]` FC/DeterminantFrameReverse.lean | M5f: equality of the per-place norms for two words, from two-step determinant coherence plus `complexFibreMultiplicativeGreen_reciprocity` | G03, G04 · 5–20k · Λ |
| T1-Θ | 396–397 [p✓] | on X^r, λ(RΓ(O(E − ΣP_k))) ≅ φ*O(−Θ), isometric up to Π_{k<l} G(P_k,P_l); the curvature is Σ_j (Σ_k p_k*ω_j)∧conj(Σ_k p_k*ω_j) | missing | `[src]` FC/Theorem1ThetaCurvatureAlgebra.lean (finite algebra only) | the two-point Green ∂∂̄ identity [A2] on X×X, the θ-metric curvature (D02), and the cancellation | G01, G03, D01, D02 · 10–30k · Θ |
| T2 | 398 [p✓] | for every ε > 0 there is d(ε) such that deg L ≥ d(ε) implies Vol{f ∈ Γ(X,L) : ∫‖f‖²dμ ≤ 1} ≥ exp(−εd²) | missing | `[src]` FC/Section3VolumeReverse.lean:`sectionUnitBallVolume_lower_of_smoothing` (reduction to a two-scale estimate) | build the reduction; feed it T2-a and T2-b | T2-a, T2-b · 1–2k · arch |
| T2-a | 398–399 [p✓] | 1/V(L) = π^{−r}∫_{X^r} v(P)⁻¹ Π_{j≠k} G(P_j,P_k) dμ^r. This follows from Γ(L) ≅ ⊕_j L[P_j], from ∫‖det f_j(P_k)‖² = r!, and from v being bounded below via O(−Θ) | missing | — | the evaluation-determinant volume, with the Theorem-1 metric | T1-iii, T1-U, T1-Θ, D02 · 5–15k · arch |
| T2-b | 399–400 [p✓] | smoothing kernels K_n with properties (a)–(d); the Claim g ≤ (1−ε)g̃_n + ε + ε·sup g; Σ_{k≠l} g̃_n(P_k,P_l) = O(r) | partial (rev 5, M14): the kernels (a)–(d) are built, `arakelovSmoothingKernels`; Prop `ArakelovSmoothingClaim` is open and reduces to `ArakelovGreenJointRegularity` (MJR) | — | the spectral bound from G02, and the local log-convolution inequality | G02 · 3–10k · arch |
| D01 | 400–401 [p✓] | Jac(X) = ℂ^g/(ℤ^g + Zℤ^g) ≅ Pic_{g−1}(X) via a Θ-characteristic. θ(Z,z) = Σ_n e^{πi ᵗnZn + 2πi ᵗnz}, with θ(z+m) = θ(z), θ(z+Zm) = e^{−πi ᵗmZm − 2πi ᵗmz}θ(z), and θ(−Z⁻¹,−Z⁻¹z) = √det(−iZ)·e^{πi ᵗzZ⁻¹z}θ(Z,z) | partial (rev 5): built are the inversion `thetaInversionFormula` for every g (Theta/Analytic/InversionGeneral.lean), `Jac`, T3, T4, the Abel–Jacobi map T7 (`abelJacobi_contMDiff`) and the genus link `complexFibreAnalyticGenus_eq_theta_genus`. T5 is reduced to `HarmonicPeriodsExist` (MT5D). T6 and T8–T10 are open | RP/Theta/Analytic/*:`riemannTheta`, `riemannTheta_add_int`, `riemannTheta_add_period`, `thetaChar`, `HalfChar.theta_neg`, `riemannTheta_ne_zero_somewhere`; RP/Theta/Core/*:`genus`, `SymplecticMarking`, `periodMatrix`, Props `RiemannBilinear`, `GenusEqMarkingCard` | the inversion formula; theta T2–T11: Jac Ω, forms and periods, bilinear relations, markings (T6), Abel–Jacobi, Abel and Jacobi inversion, RR on X_w, Θ = W_{g−1} + κ | Jorgenson `FiniteHolAtlas` · 50–130k · Θ |
| D02 | 401 [p✓] | metric on O(Θ): ‖1‖(x+iy) = det(Y)^{1/4}·exp(−π ᵗyY⁻¹y)·abs(θ(Z,x+iy)); its curvature is translation-invariant; ∫_{Jac}‖1‖² = 2^{−g/2} | partial (rev 5): Theta/Analytic/ThetaMetric.lean:`thetaNorm`, `thetaNormJac`; ThetaMetricIntegral.lean:`integral_thetaNormJac_sq`, built; the curvature statement is open | — | define it on `Jac Ω` (theta T2); compute the integral following the `integral_riemannTheta_cube` pattern | D01 · 3–8k · Θ |
| T1-N | 401 [p✓], 411 | normalization: the metric on λ(RΓ(X,Ω¹)) ≅ Λ^g Γ(X,Ω¹) is the one given by the scalar product on Γ(X,Ω¹) | **done modulo `FaltingsGagaSerreBase` (rev 8.5, every genus)**: `Lambda.faltingsLambdaNu0Canonical_serreDual_sq` / `_eq_sqrt` / `_of_orthonormal` / `_serreDualBasis_sq` (rr/FaltingsLambdaNu0CanonicalNorm.lean): `ν0_can(1 ⊗ (α_1∧…∧α_g)^∨)² = det(⟨ω_j,ω_k⟩_{L²})` for `α` Serre-dual to `ω` (per vector the Serre-dual norm is `1/π`·Dolbeault-L², so `π^g` on det = the factor of `faltingsLambdaNu0Canonical`); earlier: missing (ν0 is free) | inputs built: Arch/ComplexFibreIntrinsicHolomorphicFormPairing.lean; Arch/ComplexFibreUnitCorrectedHolomorphicForms.lean; `frrCanonicalOmegaRel` | M5d: fix ν0 so that λ(O(K̂)) carries the L² volume. This needs H⁰ GAGA for ω and the trace H¹(X_w,Ω) ≅ ℂ | A06, G05, T1-W · 1–3k · Λ |
| D03 | 401–402 [p✓] | for deg L = g−1 with no sections, the norm on λ(RΓ(L)) = ℂ does not depend on the admissible metric, and it is an X-invariant multiple of ‖1‖_{O(Θ)}⁻¹ | missing | — | follows from T1-Θ, T1-ii and the normalization | T1-Θ, T1-ii, T1-N · 1–3k · Θ |
| D04 | 402 [p✓] | δ(X): ‖θ‖(P₁+…+P_g−Q) = exp(−δ(X)/8) · ‖det ω_j(P_k)‖ · Π_{j<k}G(P_j,P_k)⁻¹ · Π_j G(Q,P_j) | partial (rev 5, M16): d5 `faltingsDelta` and `FaltingsDeltaSpec.unique` are built, with the θ and det norms as parameters (rr/FaltingsIfaceDelta.lean) | `[src]` Arch/M5DeltaDefect.lean:`m5DeltaF` (Deligne form); field `faltingsDelta` in `[src]` Arch/WentworthConstants_Bosonization.lean (a hypothesis field, not this definition) | write d5 `faltingsDelta` (name reserved) and `FaltingsDeltaSpec.unique`; prove independence of Q and of the P_j | D03, G05, T1-N · 3–8k · Θ |
| D05 | 402–403 | behaviour of δ(X) under a separating-node degeneration (the paper only sketches it) | missing | — | first pin the exact claim from p.403 (not re-checked in this revision); then use the local smoothing xy = t with the normalized Green correction | D04, N13 · 10–30k · Θ |

### §4 Riemann–Roch (pp. 403–407), from S4-A–S4-C

| ID | p. | statement | status | Lean now | remaining | deps · size · lane |
|---|---|---|---|---|---|---|
| X01 | 403–405 | χ(M) = −log(covol(M_free)/#M_tors) + rank(M)·log covol(O_K), for finitely generated O_K-modules with volumes at ∞; additive on volume-exact sequences; in rank one, χ = degree | **built** (rev 5, M12): rr/FaltingsRRHaarChi.lean:`actualRRHaarChi` | RP/Faltings/OriginalPointNormHaarDensityContinuation.lean:`originalPointNormHaarChi` (private); additivity and the rank-one case are used inside `actualRRHorizontalHeadHaar_full_insertion` | a public name; additivity and rank-one lemmas stated on their own | — · 1–2k · F |
| X02 | 404–405 | χ(L) = χ(H⁰(X,L)) − χ(H¹(X,L)), with the Theorem-1 volume on λ(RΓ(X_w,L)) | partial | rr/FaltingsRRActualNumericalInfinity.lean:`actualRRGreenHaarChi` (fold norm on O(D)) | switch to the Theorem-1 metric | T1-i, T1-N · <1k · Λ |
| X03 | 404–405 | base change: χ over O_K′ equals [K′:K]·χ over O_K | partial (rev 5, M12): the rank-one case, `actualRRHaarChi_baseChange_rankOne` | — | flat base change of H⁰, of H¹ and of the Haar volumes | X01, A05 · 2–5k · F |
| R00 | 405–406 | Theorem 3: χ(L) = ½(L, L−ω) + χ(O) for admissible L | partial | rr/FaltingsRRFinalTheorem.lean:`faltingsRiemannRoch`; rr/FaltingsRRPublicNames.lean:`RR.riemannRoch`; rr/FaltingsCanonicalCartierRiemannRoch.lean:`frrCanonical_riemannRoch`; rr/FaltingsRRSmokeP1.lean:`faltingsRiemannRoch_P1`; rr/FaltingsRRCorollaries.lean:`RR.riemannRoch_forall_areaDensity` | M5ce: at A = μ_Ar, prove κ_ω(D) = (D, ω̂) with ω̂ = Ô(K̂), and χ(D + div̂f) = χ(D); then restate for admissible L̂ ≅ Ô(D). M5g (in progress) discharges `hcore` and `hlog` | G01, G05, A02, T1-N, T1-i · 0.5–2k · Λ |
| T3-D | 405–406 | reduction: every L is O(D) for some Arakelov divisor D. The paper also extends the base so that horizontal components become sections | built | rr/FaltingsCanonicalCartierProof.lean:`frrCanonical_everyLineIsDivisorial` | — (our horizontal step works with the residue field K(E), so no base extension is needed) | — · — · K |
| T3-∞ | 405 | D ↦ D + t·F_w changes both sides equally (scaling (ii) plus curve RR) | built | `actualRRGreenLambdaNorm_infinite_action`; `FaltingsLambdaMetric.scale_fibre` | — | — · — · F |
| T3-V | 405–406 | vertical component C: χ(D+C) − χ(D) = ½(C, 2D+C−ω), from finite-field curve RR and adjunction | built (κ_ω form) | rr/FaltingsRRVerticalQuadraticHead.lean:`actualRRFixedVerticalWholeHead_quadratic_increment` | — | — · — · F |
| T3-H | 406 | horizontal section: T1-iii makes the insertion sequence volume-exact, the quotient norm is the residue metric, and rank-one χ = deg; the increment is the same | built (fold metric, κ_ω form) | rr/FaltingsRRHorizontalHeadInsertionDirect.lean:`actualRRHorizontalHeadHaar_full_insertion` | — | — · — · F |
| R01 | 406 | the naive Arakelov volume, defined by the log-norm unit convex body | **built** (rev 5, M12): rr/FaltingsRRNaiveVolume.lean:`actualRRNaiveCovolume` | — | define it on H⁰(X,L) ⊗ ℝ | X01 · 1–2k · F |
| R02 | 406 | on ℙ¹ with O(n∞), K totally complex: the naive covolume is ((n!)^n(n+1)/((2π)^{n+1} Π_{i<n}(i!)²))^{[K:ℚ]/2} | missing (rev 5: isolated as the Prop `ActualRRP1NaiveFormula`) | — | compute it on `p1SerreLCICurve` with the monomial basis | R01 · 3–8k · F |
| R03 | 406 | the logarithm of that expression is not quadratic in n (third multiplicative difference 80/81) | **built** (rev 5, M12): `actualRRP1NaiveExpression_log_not_quadratic` | `[src]` FC/P1NaiveVolumeRemark.lean:`p1_naive_four_sample_log_nonquadratic` | build and import | — · <0.3k · F |
| R04 | 406 | hence the naive normalization gives no quadratic RR | **conditional** (rev 5, M12): `actualRRP1_naiveChi_not_quadratic`, under R02 | — | combine R02 and R03 | R02, R03 · <0.5k · F |
| R05 | 406–407 | Corollary: if deg L_K > 0 and (L,L) > 0, then high powers of L have effective positive representatives | missing | — | assemble R06–R10 | R06–R10 · 1–2k · F |
| R06 | 407 | Jensen reduces log-norm negativity to an L¹ bound | missing | — | Jensen's inequality on (X_w, μ_Ar) | G01 · 1–3k · arch |
| R07 | 407 | Minkowski: the 2^rank convex-volume threshold gives a nonzero integral section | partial (rev 5, M12): rr/FaltingsRREffective.lean:`actualRRMinkowski`, `actualRRMinkowski_chi` (abstract); the instance M = H⁰(X,L^n) is open | Mathlib `MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure` | apply it to H⁰(X,L^n), with the volumes of X01 | X01 · 1–3k · F |
| R08 | 407 | eventually H¹(X_K, L^n) = 0, and the arithmetic H¹ becomes torsion | missing | `[src]` RP/DRR/Divisor/CurvePositiveInsertionAgreement.lean | Serre vanishing on X_K; torsion of H¹(X, L^n) | X01 · 3–8k · F |
| R09 | 407 | RR gives the determinant-covolume bound exp(−n²(L,L)/2 + O(n)) | missing | — | from R00, R08 and X01 | R00, R08 · 2–4k · F |
| R10 | 407 | Theorem 2 gives the exp(−εn²) lower bound for the L² unit ball | missing | — | apply T2 to L_w^n | T2 · 1–2k · arch |

### §5 Hodge index and positivity (pp. 407–411)

| ID | p. | statement | status | Lean now | remaining | deps · size · lane |
|---|---|---|---|---|---|---|
| H01 | 407–408 | a positive-square direction D + tF exists when the generic degree is positive | **built** (rev 5, M15): rr/FaltingsHodgeFibre.lean:`faltingsHodge_fibreShift_square`, `faltingsHodge_exists_positive_square` | — | (D + tF_w)² = D² + 2tε_w deg D_K, from `fibre_right` and `fibre_fibre` | A04 · <0.3k · H |
| H02 | 408–409 | Thm 4(a): the pairing is negative semidefinite on the component space of F_v = Σ a_i C_i | **built** (rev 5, M15): `faltingsHodge_fibre_negSemidef`, `faltingsHodge_fibre_pair_nonpos` | `[src]` FC/WeightedFibreHodge.lean:`fibreIntersection_nonpos` | build it; produce the fibre matrix from `actualRRIntersection`: a_i > 0, off-diagonal ≥ 0, (C_i,F_v) = 0, connected incidence | A01, A04, Del (connected fibres) · 2–5k · H |
| H03 | 408–409 | Thm 4(a): the square-zero radical is exactly ℝ·F_v | **conditional** (rev 5, M15): `faltingsHodge_fibre_square_zero_iff`, under Del's typed hypothesis `FaltingsHodgeFibreConnected` | `[src]` RP/Faltings/IntersectionMatrixRadical.lean:`componentIntersection_zero_iff_fibre`; FC/WeightedFibreHodge.lean:`fibreIntersection_zero_iff_multiple_of_full_fibre` | build them; uses connected fibres (Del) | H02 · 1–2k · H |
| H04 | 408–409 | Thm 4(b): fibre spaces at distinct places are orthogonal, and the vertical sum is ≤ 0 | **built** (rev 5, M15): rr/FaltingsHodgeVertical.lean:`faltingsHodge_vertical_negSemidef` | input: `ArakelovPairingSpec.fibre_fibre` | components over p ≠ q do not meet; sum H02 over the places | H02 · 1–3k · H |
| H05 | 409 | the relative Pic^{g−1} has a finite-type open part that contains every E + nD | missing | — | the relative Picard functor of X/B and its finite-type part | A01, Del · 20–60k · H |
| H06 | 409 | the metrized determinant/theta isometry λ(Rp_*ℒ) ≅ O(−Θ) | missing | — | the family version of T1-Θ and D03, over Pic^{g−1} | H05, T1-Θ, D03 · 5–15k · Θ |
| H07 | 409 | theta height: h(E+nD) = n²·ĥ_NT(D) + O(n) | missing | — | the Néron–Tate height on Jac(X_K), normalized by θ; quadraticity | H06, D02 · 10–30k · H |
| H08 | 408–409 | Thm 4(c): if D is orthogonal to every fibre component, then (D,D) = −2[K:ℚ]·ĥ(O(D)) | missing | `[src]` RP/Faltings/RRToHodgeReverse.lean:`hodge_height_identity_of_rr_theta` | build it; instantiate it with R00 and H07 | R00, H07 · 2–5k · H |
| H09 | 408–410 | Thm 4(d): one positive sign and the stated negative index | missing | — | the signature, from H01, H04, H08 and the rank of Jac(K) | H08, H12 · 2–5k · H |
| H10 | 408–410 | negative semidefinite on every fibre-perpendicular hyperplane | missing | `[src]` RRToHodgeReverse:`hodge_index_nonpos_of_vertical_orthogonal_decomposition` | build it; the orthogonal decomposition comes from H02–H04 | H04, H08 · 1–2k · H |
| H11 | 407–410 | the numerical-triviality quotient is torsion in Jac(K) | missing | — | height zero ⇔ torsion | H08, H12 · 5–15k · H |
| H12 | 408–410 | that quotient is finite, by finiteness of the Mordell–Weil torsion | missing | — | Jac(K)_tors is finite (reduction mod p) | H05 · 10–30k · H |
| C01 | 410 | vertical components: genus and adjunction; no exceptional (−1)-curves on the semistable model | missing | `[src]` RP/Mumford/SemistableBookkeeping.lean (node lengths) | import from the semistability owner | Del · Del · Del |
| C02 | 410 | section adjunction (S,S) + (ω,S) = 0, including the metric at ∞ | partial (rev 5, M13): rr/FaltingsCanonicalSectionAdjunction.lean:`frrCanonicalSection_adjunction`, under `FrrCanonicalUnitFrameDiscriminant`; δ(S) = 0 waits for R00 | `actualRRHorizontalConstant_trace_intersection` | b_S = 0 for a section (O_E = O_K), from A07; κ_ω = (·,ω̂), from R00 | A07, R00 · <1k · K |
| C03 | 410 | ((2g−2)S − ω)² ≤ 0 for the degree-zero divisor of the source | missing | — | apply H10 | H10, C02 · 1–2k · H |
| C04 | 410 | Thm 5(b) for horizontal sections: (ω,S) ≥ (ω,ω)/(4g(g−1)) | missing | `[src]` RRToHodgeReverse:`canonical_section_bound_of_rr_theta` | build it; derive from C02 and C03 | C03 · 1–2k · H |
| C05 | 410 | Thm 5(b) for vertical and arbitrary effective D: (ω,D) ≥ (ω,ω)·deg D/(4g(g−1)) | missing | — | vertical D via C01; horizontal D by base change to sections | C04, C01, A05, X03 · 3–8k · H |
| C06 | 410 | Thm 5(a): (ω,ω) ≥ 0 | missing | `[src]` FC/CanonicalSquareNonnegativeReverse.lean:`canonical_square_nonneg_of_rational_effective_bounds` | build it; its inputs are R05 and C05 | R05, C05 · 1–3k · H |
| C07 | 411 | Remark: an upper bound for (ω,ω) in terms of K, g and the bad places would imply Mordell | missing | — | the conditional Parshin–Szpiro implication | C06, N03 · ≥50k (research) · H |

### §6 Noether's formula (pp. 411–416)

| ID | p. | statement | status | Lean now | remaining | deps · size · lane |
|---|---|---|---|---|---|---|
| N01 | 411 | classical family Noether: 12·deg p_*ω = (ω,ω) + δ | missing | `[src]` RP/DRR/Noether/{Boundary,Comparison,PoweredComparison}.lean; Deligne `drr_curve` (codex/mumford-branch) | import from the Deligne session | — · 0.5k adapter · Del |
| N02 | 411 | λ(p_*ω)^{⊗13} ≅ λ(p_*ω^{⊗2}) ⊗ O(Δ) on the stack of stable curves, with Δ = Δ₀ ∪ … ∪ Δ_{[g/2]} | **hypothesis** (rev 5, M16): d4 `FaltingsMumfordInput`, rr/FaltingsIfaceMumford.lean | `[src]` RP/Mumford/GlobalMumford.lean | g ≥ 2: d4 `FaltingsMumfordInput`, a permanent hypothesis. g = 0, 1: import the Deligne session's proofs | — · 0.3–1k · Del (the d4 file is N's) |
| N03 | 412 [p✓] | Thm 6: χ(ω_X) = (1/12)((ω,ω) + δ), δ = Σ_v δ_v; δ_v = log q_v·#(singular points of F_v) for finite v; δ_v = ε_v·(an invariant of X_v) at ∞ | **conditional** (rev 5, M16): rr/FaltingsNoetherTheorem6.lean:`faltingsNoether_theorem6`, with the paper's inputs as hypotheses | `[src]` FC/NoetherReverse.lean:`noether_chiOmega_of_node_comparison` (conditional) | M7: 13χ(ω̂) − χ(ω̂²) = δ, from N02 and N11; χ(ω̂) = χ(Ô) and χ(ω̂²) = (ω,ω) + χ(Ô), from R00. The invariant is the Mumford norm defect −log‖s‖_w | N02, N04, N11, R00 · 1–2k · N |
| N04 | 412 | finite δ_v = log q_v · (number of nodes) | missing | `[src]` RP/DRR/Noether/Boundary.lean, RP/Mumford/SemistableBookkeeping.lean | global node gluing (semistability owner); then import | — · Del · Del |
| N05 | 412 | for g > 1, compactifying A_g(ℂ) adds an analytic subset of codimension g | **Del-proved** (rev 5; reported by the Deligne session, in no ref of this clone). Consumed as `FaltingsModuliKoecherBounded` (rr/FaltingsIfaceModuli.lean, built) | — | the boundary of A_g; nothing in the tree | — · ≥30k (research) · **Deligne** |
| N06 | 412 | an analytic isomorphism of line bundles on A_g, or on its finite covers, is a constant times an algebraic one | **Del-proved** (rev 5; reported). Consumed as `FaltingsModuliUnitConstant` (rr/FaltingsIfaceModuli.lean, built) | — | GAGA on the compactification, plus Hartogs extension across the boundary from N05 | N05 · 10–30k · **Deligne** |
| N07 | 412–413 | the degree-2^{2g} covers Q → A_g (symmetric theta divisor) and P → M_g (theta characteristic), and the cartesian square over ℤ[1/2] | missing | — | the moduli functors and the Jacobian map | N05, D01 · 10–30k · **Deligne** |
| N08 | 413 | Siegel θ, the translated norm, and the det(Im τ) metric identities | partial | RP/Theta/Analytic/*:`riemannTheta`, `thetaChar`, `riemannTheta_add_period` | ‖θ‖ = det(Y)^{1/4}e^{−π ᵗyY⁻¹y}abs(θ) on Siegel space, and its identities in τ | D02 · 3–8k · Θ |
| N09 | 414 | the theta isometry transforms under the symplectic group up to μ₄ | missing | — | the theta multiplier and the modular transformation (D01's inversion formula) | N08, D01 · 5–15k · Θ |
| N10 | 414 | the determinant–theta norm anomaly exp(δ(X)/8) | missing | — | the family form of D04 | D04, N08 · 2–5k · Θ |
| N11 | 414–415 | family RR and the metrized relation between λ(ω)^{13} and λ(ω²) | missing | — | the Theorem-1 metrics on λ(p_*ω) and λ(p_*ω²), normalized by T1-N, make N02 an isometry for some metric on O(Δ); this uses H¹(X,ω) ≅ O_K (A06) | N02, T1-i, T1-N, A06 · 3–8k · N |
| N12 | 415–416 | the boundary coefficients c_i equal 1, by nodal degeneration | missing | — | one-node degenerations (N13) along each Δ_i | N13, N07, N04 · 10–30k · **Deligne** |
| N13 | 415–416 | one-node geometry Y² = Z² = −1, Y·Z = 1; generic spin cohomology vanishes | missing | Prop `SpinThetaVanishing` (RP/Theta/Core/Statements.lean; a statement only) | the node geometry is imported (Del); the spin part comes from theta T10–T11 | D01, Del · 5–15k · Θ |
| N14 | 416 | the archimedean Noether defect equals §3's δ(X) up to a universal constant | **conditional** (rev 5): rr/FaltingsIfaceModuli.lean:`faltingsNoether_delta`, from d8 `FaltingsModuliInput` and N03 | — | compare N03's Mumford defect with D04 through N05–N13 (rev 2's M9) | N03, N06, N07, N09, N10, N12, D04 · 5–15k · N |

### §7 Elliptic curves (pp. 416–419), from S7-A–S7-C (rev 4)

Notation (p.416): X ≅ C/⟨1,τ⟩, τ = a + ib ∈ H, and z is the coordinate on C. The rows are copied from the
assertions register (E01–E09) and checked against the PDF.

| ID | p. | statement | status | Lean now | remaining | deps · size · lane |
|---|---|---|---|---|---|---|
| E01 | 416–417 [p✓] | uniformization X ≅ C/⟨1,τ⟩, with τ determined up to SL(2,ℤ). η(τ) = e^{πiτ/12}Π_{n≥1}(1 − e^{2πinτ}), ‖η‖(a+ib) = b^{1/4}·abs(η), ‖Δ‖ = ‖η‖^24, and both norms are SL(2,ℤ)-invariant. θ(τ,z) = Σ_n e^{πin²τ}e^{2πinz}, ‖θ‖(a+ib, x+iy) = b^{1/4}e^{−πy²/b}·abs(θ) | partial (rev 5, M20a): the modular half is built, RP/Faltings/Elliptic/ModularEta.lean:`faltingsEllipticEta_neg_inv`, ModularThetaNorm.lean. The uniformization half (M20d) is open | RP/Theta/Analytic/GenusOne.lean:`riemannTheta_jacobiTheta₂`; ThetaMetric.lean:`thetaNorm` (equals ‖θ‖ at g = 1); Inversion.lean:`riemannTheta_inversion_unique`; Mathlib `ModularForm.eta`, `ModularForm.eta_ne_zero`, `jacobiTheta₂` | **modular half (M20a):** define ‖η‖ and ‖Δ‖. Prove η(τ+1) = e^{πi/12}η(τ) and η(−1/τ) = √(−iτ)·η(τ), from `logDeriv_eta_eq_E2` and `G2_S_transform` (absent from Mathlib), hence SL(2,ℤ)-invariance of ‖η‖. Prove ‖θ‖ is invariant under the theta transformation. **Uniformization half (M20d):** an elliptic X_w is biholomorphic to C/⟨1,τ⟩ via the period map of the unit form (Abel–Jacobi at g = 1, from D01), and μ_Ar becomes dx dy/b | D01 (g = 1 Abel–Jacobi), G01 · 6–16k · E |
| E02 | 416–417 [p✓] | Δ(τ) = η(τ)^24 is the unique (normalized) cusp form of weight 12 for SL(2,ℤ) | **built** (rev 5, M20a): RP/Faltings/Elliptic/ModularDelta.lean (Δ = η²⁴, dim S₁₂ = 1) | — (Mathlib has `CuspForm` and `ModularFormClass.levelOne_weight_zero_const`; no Δ and no dim S₁₂ = 1) | build Δ := η^24 as a `CuspForm Γ(1) 12` (from E01's η transformations and its q-expansion). Uniqueness: for f ∈ S₁₂, f/Δ is weight-0 level-one holomorphic and bounded at the cusp (η ≠ 0, and Δ has q-order exactly 1), hence constant by `levelOne_weight_zero_const` | E01 (modular half) · 3–8k · E |
| E03 | 417 [p✓] | Lemma (a): for z₁, z₂ ∈ C, g(z₁,z₂) = g(z₁−z₂, 0) = log‖θ‖(τ, z₁−z₂+(1+τ)/2) − log‖η‖(τ) | partial (rev 5, M20b): the torus form is built, RP/Faltings/Elliptic/TorusGreen.lean:`faltingsEllipticTorusGreen`. The identification is M20d | — | **torus form (M20b):** the explicit g_τ has curvature equal to the flat measure dx dy/b, a log singularity at 0 (θ has a simple zero at (1+τ)/2), and is symmetric. It is the Green function up to a constant c (kernel of the Laplacian = constants), and E07 gives c = −log‖η‖. **Identification (M20d):** g_τ equals G03's `complexFibreMultiplicativeGreen` (log) on an elliptic X_w (decision 11) | E06, E07, E01; closes with G03 · 4–10k · E |
| E04 | 417–419 [p✓] | Lemma (b): ‖dz/√b‖ = (2π)^{−1}·‖η‖(τ)^{−2}. The proof is log‖dz‖ = lim_{z→0}(log abs(z) − g(0,z)), using E06(b) | missing, *in progress* (rev 5: torus form in RP/Faltings/Elliptic/TorusDelta.lean, no `.olean` yet) | — (definition built: rr/FaltingsIfaceOmegaMetric.lean:`ArakelovOmegaMetric.residueMetric`, `arakelovOmegaResidue_tendsto`) | the limit, from E03 and ∂θ/∂z(τ,(1+τ)/2) (E06(b)). Identify the result with `residueMetric` at an elliptic X_w (M20d). Admissibility (M4) is not needed | E03, E06; closes with G05's definition · 2–5k · E |
| E05 | 417–419 [p✓] | Lemma (c): δ(X) = −log‖Δ‖(τ) − 8·log(2π), via δ(X) = 8(c + log‖dz/√b‖) | missing, *in progress* (rev 5: TorusDelta.lean:`faltingsEllipticTorusDelta_eq`, no `.olean` yet) | — | at g = 1, p.417's ‖θ‖(τ, z+(1+τ)/2) = exp(−δ/8)·‖dz/√b‖·G(0,z) is D04's defining formula. E supplies the g = 1 instance of d5 `FaltingsDeltaSpec`. Independence of P and Q is translation invariance. The equality with D04's construction lands in M8c (rule (f)3) | E03, E04, D04 (g = 1 case, via d5), G01 · 1–3k · E |
| E06 | 417–418 [p✓] | proof identities: (a) [exp(πiτ/4)·θ(τ,0)θ(τ,1/2)θ(τ,τ/2)]^8 = 2^8·Δ(τ); (b) (exp(πiτ/4)·∂θ/∂z(τ,(1+τ)/2))^8 = (2π)^8·Δ(τ), both because the left-hand sides are cusp forms of weight 12. φ_{n,m}(x+iy) = exp(2πim(x − ya/b) + 2πiny/b) is an orthonormal basis of L²(X) of eigenfunctions of Δ = −(b/2π)(∂_x² + ∂_y²), with λ_{n,m} = (2π/b)·abs(n − mτ)². AUDIT: p.417 prints 2πiny | **built** (rev 5, M20a): RP/Faltings/Elliptic/ModularThetaNull.lean (a), (b); ModularEigen.lean, ModularEigenMeasure.lean (eigenfunctions, orthonormality, y/b) | inputs built: RP/Theta/Analytic/ThetaParseval.lean:`fourierChar`, `integral_fourierChar`, `integral_tsum_fourier_mul`; Mathlib `jacobiTheta₂_functional_equation`, `jacobiTheta_S_smul` | (a), (b): SL(2,ℤ) transformation of the three theta-nulls and of θ′ at the odd characteristic; holomorphy and vanishing at the cusp; then E02 and comparison of the leading q-coefficients. Eigenbasis: pull `fourierChar` back along x + iy ↦ (x − ya/b, y/b); completeness on the torus; compute the eigenvalue | E01, E02 · 6–15k · E |
| E07 | 418 [p✓] | g(0,z) = −Σ_m Σ′_n b·exp(−2πim(x − ya/b) − 2πiny/b) / (2π·abs(n − mτ)²). The series converges, not absolutely, for z off the lattice, and Σ′ omits n = 0 when m = 0. With the summation limit M → ∞ over abs(m) ≤ 2M: g(0,1/2) + g(0,τ/2) + g(0,(1+τ)/2) = log 2, hence c = −(1/24)·log‖Δ‖(τ) = −log‖η‖(τ) | missing, *in progress* (rev 5: half periods in TorusDelta.lean:`faltingsEllipticTorusGreen_halfPeriods`, no `.olean`; the L² expansion is open) | — | L² expansion of g_τ in the explicit basis (Parseval; G02 is not needed); the printed order of summation and its conditional convergence; the computation Σ_{n} → ∫dx/(π(x²+b²)) and Σ_{M<m≤2M} 1/m → log 2; then combine with E06(a) | E06, E01 · 5–12k · E |
| E08 | 419 [p✓] | Theorem 7(a): ⟨ω_X, ω_X⟩ = 0 for a semistable genus-1 X over B = Spec R. Proof: each F_v is non-singular or an n-gon of (−2)-lines, so ω_X ⊥ every fibre component; ω_X is trivial on the generic fibre, hence equivalent to fibre components | missing | inputs built: `frrCanonical_everyLineIsDivisorial`, `frrCanonical_omegaCartier` (a divisor K with O(K) ≅ ω); `ArakelovPairingSpec.actual` (`fibre_right`) | K is vertical plus Σ c_w F_w (the generic fibre of ω is trivial; A02). (ω, C) = 0 by adjunction on the (−2)-curves (C01); (ω, F_w) = ε_w·deg ω_K = 0 | A01, A02, A04, A06, C01 · 2–5k · E |
| E09 | 419 [p✓] | Theorem 7(b): χ(ω_X) = (1/12)·Σ_{v∈S} δ_v, with δ_v = log(q_v)·(number of singular points of F_v) for v ∈ S_f, and δ_v = −ε_v·log((2π)^12·‖Δ‖(τ_v)) for v ∈ S_∞ when X_v = C/⟨1,τ_v⟩ (ε_v = 1, 2). Proof: on M̄₁ the differential (2π)^12·Δ(τ)·dz^{⊗12} gives O(Δ) ≅ π_*(ω_X)^{⊗12} (Tate curves); the L² norm of ω gives the volumes | missing | `[src]` RP/Mumford/WeierstrassDiscriminant.lean:`weierstrass_sectionOrd`, `weierstrass_mumford_trivialization` (inputs only); Mathlib `PeriodPair.g₂`, `PeriodPair.g₃`, `WeierstrassCurve.exists_isMinimal` | decision 12. Steps: (1) g₂³ − 27g₃² = (2π)^12·Δ(τ) on ⟨1,τ⟩, by E02. (2) Pull N02 at g = 1 back along the classifying map, with ord_v of the section = number of nodes (N04). (3) ‖(2π)^12 Δ dz^{12}‖ = (2π)^12·‖Δ‖(τ) for the L² metric on Γ(Ω¹) (T1-N), with ‖dz‖²_{L²} = b. (4) χ(ω) = deg of λ(RΓ(ω)) with H¹(X,ω) ≅ O_K (A06) and X02 | E01, E02, X02, T1-N, A06, N02 (g = 1, Del), N04 · 6–15k · E |

### §8 Zeta functions (pp. 419–424), from S8-A–S8-D (rev 4)

Setting (pp. 419–420): X is a semistable regular curve of genus g over B = Spec R. L is an Arakelov divisor with
⟨L,D⟩ ≥ 0 for every effective D. The fibre components perpendicular to L are (−2)-lines, and r = deg L > 0. This
is the divisor Dirichlet series (decision 9). The "Lean now" column cites the main declaration of each `[src]`
file. Every `[src]` file proves an abstract or conditional form; none is attached to the original X.

| ID | p. | statement | status | Lean now | remaining | deps · size · lane |
|---|---|---|---|---|---|---|
| Z01 | 419–420 [p✓] | setup: ⟨L,D⟩ ≥ 0 for effective D; the fibre components ⊥ L are projective lines with self-intersection −2; r = deg L > 0. Printed: "(This implies g > 1, and we may then choose ω_X for L.)" **FLAG** | **built** as an interface (rev 5, M21b): d10 `FaltingsZetaSetup` (rr/FaltingsIfaceZeta.lean), with `1 ≤ g` a named field; the FLAG stands | — | d8 `FaltingsZetaSetup` as Prop fields over A01/A04 objects. The printed implication: escalate (decision 10); keep `1 ≤ g` as a separately named field; optionally a Lean counterexample on P¹_ℤ (`faltingsRiemannRoch_P1` setting) | A01, A04, C01 · 1–5k · Z |
| Z02 | 420 [p✓] | ζ(L,d,s) = Σ exp(−s⟨L,D⟩) over positive finite Arakelov divisors D = D_f ≥ 0 of degree d, modulo the −2-curves | **built** (rev 5, M21b): rr/FaltingsZetaSetupQuotient.lean | — | define the effective-divisor monoid modulo (−2)-curves; local finiteness of {D : ⟨L,D⟩ ≤ T} in each class; well-definedness of the weight on the quotient | Z01, A01 · 2–5k · Z |
| Z03 | 420 [p✓] | degree-0 E modulo rational equivalence (Arakelov), the infinite fibres F_v and the −2-curves: the quotient group is finitely generated | missing | — | the quotient contains Jac(X_K)(K) up to finite vertical groups, so this is **Mordell–Weil** (absent from Mathlib and from the tree): weak MW plus descent with the Néron–Tate height of H07/H08 | H05, H07, H08, H11, H12 · ≥40k (research) · H |
| Z04 | 420 [p✓] | in one class: D = D₀ + E + (f) − Σ_{v∈S∞} λ_v F_v + C, with f a nonzero section of O(D₀+E) regular off the −2-curves and C a sum of fibre components ⊥ L. The f's form a lattice in Π_{v∈S∞} Γ(X, O(D₀+E)) ⊗_R K_v, and D ↔ f up to K-units | partial (rev 5: the abstract or conditional form is built and is not yet attached to X) | built: FC/DivisorZetaGeometricH0UnitOrbit.lean:`originalCurveIntegralH0_torsionFree`, `originalCurveH0UnitOrbitCechEquiv`; FC/DivisorZetaCyclicSectionUnitCriterion.lean:`originalCurveH0UnitOrbitsEquivCyclicSubmodules`; FC/DivisorZetaUnitOrbitSectionSeries.lean | build and port; effective Cartier zero divisor of a section ↔ unit orbit; the (−2)-correction C | Z02, A02, T3-D · 3–8k · Z |
| Z05 | 420–421 [p✓] | for finite D₀, E: λ_v = −∫_{X_v} log‖f‖_v dμ_v, and ⟨L,D⟩ = ⟨L,D₀+E⟩ + r·Σ_v ε_v ∫ log‖f‖_v dμ_v | partial (rev 5: the abstract or conditional form is built and is not yet attached to X) | built: FC/DivisorZetaActualUnitEpstein.lean:`arithmetic_fixed_class_log_height_well_defined`, `arithmeticUnitOrbit_Epstein_term_of_Green`; FC/DivisorZetaWeightedUnitBalance.lean:`numberField_exists_weighted_all_place_balancing_unit`; FC/DivisorZetaUnitBalancedL2.lean | build; derive λ_v from the F_w part of div̂ f (A02) and ∫log G·μ = 0 (G03); ⟨L,F_v⟩ = ε_v·r (`fibre_right`) | Z04, A02, A04, G01, G03 · 2–5k · Z |
| Z06 | 421 [p✓] | Σ_{0≠f mod K-units} exp(−sr Σ ε_v ∫ log‖f‖_v dμ_v) is related to Σ_{f≠0}(Σ ε_v ∫‖f‖²dμ_v)^{−sr[K:ℚ]/2}, which converges for Re(s) > s₀ = (1/r)·dim_K Γ(X ⊗_B K, O(D₀+E)) | partial (rev 5: the abstract or conditional form is built and is not yet attached to X) | built: FC/DivisorZetaFixedClassFromUnitOrbits.lean:`fixedClass_unitOrbitSeries_summable_of_Green`; FC/DivisorZetaComplexHalfPlaneFromUnitOrbits.lean; FC/DivisorZetaFixedClassLattice.lean; FC/DivisorZetaGreenEpsteinComparison.lean; FC/DivisorZetaGreenL2Upper.lean; FC/DivisorZetaBalancedUnitOrbits.lean; FC/DivisorZetaDirichletUnitRadius.lean | build; discharge their Green and L² hypotheses with G01, G03 and Z05 on the actual H⁰ lattice of Z04 | Z05, G01, G03 · 2–6k · Z |
| Z07 | 421 [p✓] | the fixed-class series continues meromorphically to Re(s) > s₀ − ε, with a simple pole at s₀ (positive residue) | partial (rev 5: the abstract or conditional form is built and is not yet attached to X) | built: FC/DivisorZetaIdealClassResidue.lean:`idealClassDirichletZeta_positive_residue`; …IdealClassArithmeticScaling, …RankOnePoleTest (rank one only); …ActualLatticeMellin, …LatticeThetaTail, …ThetaMellinEntireTail, …ThetaTailContinuity, …ActualEpsteinRegularTail, …MellinPoleCoefficient, …MellinRescaledPole, …MellinToGreenReverse, …ResidueFromSummableGreenError, …DiagonalThetaPoisson, …RankTwoThetaFubini, …FiniteUnitOrbitFactor, …NumberFieldUnitDivergence, …FullLatticeUnitDivergence; built: RP/Theta/Analytic/PoissonMulti.lean:`tsum_eq_tsum_fourierTransform`; `[src]` RP/Lattice/Poisson.lean | **lattice half (M21a):** for a lattice Λ ⊂ Π_v Γ_v with the unit action and the homogeneous weight f ↦ exp(Σ ε_v ∫log‖f‖_v), count orbits {weight ≤ T} with a power-saving error. Use the fundamental cone (`fundamentalCone`, `volume_normLeOne`), the pattern of `tendsto_norm_le_and_mk_eq_div_atTop` and a Lipschitz-boundary count, then `LSeries` analysis for the pole. The unquotiented sum diverges (`originalUnitInvariantGreen_fullSectionSeries_diverges`), so units must be quotiented. **Closing (M21c):** instantiate with Z04–Z06 | Z06 (closing) · 15–40k (research-scale) · Z |
| Z08 | 421 [p✓] | summing only over f in a K*-stable algebraic subvariety of Γ(X⊗K, O(D₀+E)) of dimension m converges for Re(s) > m/r | missing | — | count lattice points of bounded weight on the cone over a projective K-subvariety of dimension m − 1 (a finite projection to m coordinates; degree bound) | Z07 (lattice half) · 5–15k · Z |
| Z09 | 421 [p✓] | representatives: the E's may be taken as a group and ⊥ the −2-curves up to a finite subgroup, giving only "harmless" bounded terms (left to the reader) | partial (rev 5: the abstract or conditional form is built and is not yet attached to X) | built: FC/DivisorZetaFiniteIndexCosetGaussian.lean:`class_gaussian_summable_on_finitely_many_cosets` | build; produce the finite-index subgroup and representatives from Z03; bound the coset terms | Z03 · 1–3k · Z |
| Z10 | 421–422 [p✓] | the whole sum converges exactly where the subsums do, with the same singular behaviour, because the minimum λ = Σ ε_v ∫log‖f‖_v dμ_v ≥ (1/2gd)(−⟨E,E⟩ + terms linear in E), ⟨E,E⟩ is negative definite and Σexp(−‖x‖²) converges fast | partial (rev 5: the abstract or conditional form is built and is not yet attached to X) | built: FC/DivisorZetaClassGaussianSummable.lean:`class_gaussian_summable_on_discrete_ZLattice`; …ClassGaussianLower, …CoerciveGaussian, …HaarBallPacking, …GeometricShellCount, …JensenLatticeSeparation, …UniformSectionPacking:`class_series_uniform_gaussian_of_shell_bounds`, …DyadicShell, …DyadicPoleFactor, …DyadicSectionPartition, …GlobalPole, …GlobalPoleFromPacking | build; identify the class lattice (Z03) with −⟨E,E⟩ positive definite (H08, H09); uniform constants over classes | Z03, Z09, Z12, H08, H09 · 3–8k · Z |
| Z11 | 422 [p✓] | for effective D of degree d containing no −2-curves: ⟨D,D⟩ + d⟨D,ω_X⟩ ≥ 0, by reduction to D = E₁ + … + E_d sections, with ⟨E_j,E_j⟩ = −⟨E_j,ω⟩ and ⟨E_j − E_k, E_j − E_k⟩ ≤ 0 | partial (rev 5: the abstract or conditional form is built and is not yet attached to X) | built: FC/EffectiveDivisorQuadraticBound.lean:`effective_section_sum_quadratic_nonneg` | build; base change to make the components sections (A05, X03); section adjunction (C02); Hodge index for E_j − E_k (C03) | C02, C03, A05, X03 · 1–3k · Z |
| Z12 | 422 [p✓] | applied to D = D₀ + E + Σλ_v F_v + C + (f): ⟨D₀+E, D₀+E⟩ + 2gd·λ + d⟨ω_X, D₀+E⟩ ≥ 0, since C ⊥ everything and ⟨C,C⟩ ≤ 0 | partial (rev 5: the abstract or conditional form is built and is not yet attached to X) | built: FC/ReverseDivisorClassExpansion.lean:`divisor_class_expansion_le_of_actual_components`, `divisor_zeta_gaussian_of_actual_vertical_components`; `[src]` (still no `.olean`): FC/ReverseNoetherToOriginalFibreGaussian.lean, FC/ReverseNoetherRRHodgeZetaGlue.lean | build; feed the actual pairing (A04), ⟨F_v, ω⟩ = ε_v(2g−2), and C² ≤ 0 (H02) | Z11, Z05, H02 · 1–3k · Z |
| Z13 | 422 [p✓] | **Theorem 8:** ζ(L,d,s) converges absolutely for Re(s) > s₀ = (1/r)·sup{dim_K Γ(X ⊗_B K, O(D)) : deg D = d}, and lim_{s→s₀}(s − s₀)ζ(L,d,s) exists and is positive | partial (rev 5: the abstract or conditional form is built and is not yet attached to X) | built: FC/DivisorZetaGlobalPoleFromPacking.lean:`global_positive_divisor_pole_of_uniform_section_packing`; FC/DivisorZetaGlobalPole.lean:`divisorZeta_global_positive_residue_of_classwise` | assemble Z06, Z07, Z10 and Z12; the sup is attained and classes below it have a smaller abscissa (Z08); positivity of the limit | Z06, Z07, Z08, Z10, Z12 · 2–5k · Z |
| Z14 | 422–423 [p✓] | Dirichlet densities of sets of divisors (defined from Theorem 8). The sum over divisors that are sums of two positive-degree divisors is majorized by Σ_{j=1}^{d−1} ζ(L,j,s)·ζ(L,d−j,s) | partial (rev 5: the abstract or conditional form is built and is not yet attached to X) | built: FC/DivisorZetaReducibleConvolution.lean:`reducible_tsum_le_degree_convolution` | build; instantiate on the effective monoid modulo −2-curves with ⟨L, A+B⟩ = ⟨L,A⟩ + ⟨L,B⟩ | Z02, Z13 · 1–3k · Z |
| Z15 | 422–423 [p✓] | **Corollary:** if divisors of degree d exist and d ≥ 2g, the degree-d divisors that are sums of two divisors of positive degree have density zero. The majorant converges for Re(s) > (1/r)(d − g), and ζ(L,d,s) has its pole at (1/r)(d + 1 − g) | partial (rev 5: the abstract or conditional form is built and is not yet attached to X) | built: FC/ReducibleDivisorPoleGap.lean:`h0max_proper_summand_bound`, `reducible_subseries_density_zero_of_convolution` | build; h⁰ on X_K: RR and Serre vanishing for deg ≥ 2g − 1 (R08), Clifford for 0 < j < d (absent; new) | Z13, Z14, R08 · 3–8k · Z |
| Z16 | 423 [p✓] | there are infinitely many irreducible divisors of degree d ≥ 2g (if any exist). ζ(L,d,s) = ζ(L,0,s)·Σ_{deg D = d, D flat over B} exp(−s⟨L,D⟩), and the irreducible flat series ζ̃(L,d,s) has a singularity at s = (d + 1 − g)/r | partial (rev 5: the abstract or conditional form is built and is not yet attached to X) | built: FC/IrreducibleDivisorPoleReverse.lean:`irreducible_series_positive_pole_of_factorization`, `infinitely_many_irreducibles_of_positive_pole` | build; vertical/flat factorization of effective divisors; ζ(L,0,s) finite and nonzero at the pole | Z15 · 1–3k · Z |
| Z17 | 423 [p✓] | setting for Theorem 9: a covering φ: X′ → X over K of degree m, with g′ − 1 ≥ m(g − 1); L′ = φ*L of degree r·m, both satisfying Z01; d′ ≥ 2g′, d ≥ 2g; for E = φ(E′), [E′:E] = d′/d | partial (rev 5: the abstract or conditional form is built and is not yet attached to X) | built: FC/ClosedPointResidueDegree.lean:`closed_point_residue_degree_tower` | d9 `FaltingsCoverSetup`; φ on regular semistable models; pullback and pushforward of Arakelov divisors with the projection formula (A05); residue-field degree d′ = μd | Z01, A05 · 5–15k · Z |
| Z18 | 423 [p✓] | **Theorem 9(a):** for a fixed divisor D of degree d′ ≥ 2g′ on X′, the irreducible E′ of degree d′ linearly equivalent to D with [E′:φ(E′)] > 1 have density zero among all such E′. Proof: their sections f lie on a proper algebraic subset; then Z08 | partial (rev 5: the abstract or conditional form is built and is not yet attached to X) | built: FC/QuadraticBadImageLocus.lean:`quadratic_bad_image_locus_proper` (t ↦ t², degree 2 only); FC/DivisorZetaBadImageDensity.lean:`theorem9a_fixedClass_of_bad_locus_summable` | build; properness and K*-stability of the bad locus in Γ(X′_K, O(D)) in general (dimension count); then Z08 and Z13 on X′ | Z08, Z13, Z17 · 5–15k · Z |
| Z19 | 423–424 [p✓] | **Theorem 9(b):** the irreducible E of degree d ≥ 2g on X for which some E′ has φ(E′) = E and [E′:E] < √m have Dirichlet density zero. ⟨L′,E′⟩ − μ⟨L,E⟩ is bounded for μ = [E′:E], so these terms are dominated by ζ(L′, μd, s/μ), which converges for Re(s) > μ(μd + 1 − g′)/(rm) | partial (rev 5: the abstract or conditional form is built and is not yet attached to X) | built: FC/DivisorZetaCoverDensity.lean:`theorem9b_fixedResidueDegree_conditional`; …AllResidueDegrees:`theorem9b_all_small_residue_degrees_conditional`; …InfiniteResiduePartition, …SelectedLiftDegrees, …CoverPushforward, …Monotonic, …FiniteUnion | build; boundedness from φ_*E′ = μE and the projection formula; one lift per E (`selectedLowResidueDegree`); finitely many μ < √m | Z13, Z16, Z17, Z20 · 3–8k · Z |
| Z20 | 424 [p✓] | the exponent comparison: positive density would need d(1 − μ²/m) ≤ (g − 1) − (μ/m)(g′ − 1), whose right side is ≤ (1 − μ)(g − 1) ≤ 0 | partial (rev 5: the abstract or conditional form is built and is not yet attached to X) | built: FC/DivisorZetaCoverDensity.lean:`arithmeticDivisorCoverPole_separated`; FC/DivisorZetaAllResidueDegrees.lean:`smallResidueDegrees_strict_pole_separation` | build; the inequality from g′ − 1 ≥ m(g − 1) and 1 ≤ μ < √m (non-strict hypothesis suffices) | Z17 (statement only) · <1k · Z |
| Z21 | 424 [p✓] | Remark: the behaviour in (b) differs from the corresponding results for curves over a finite field or for number fields | partial (rev 5: the abstract or conditional form is built and is not yet attached to X) | built: FC/FiniteFieldSquareCoverContrast.lean:`finite_field_square_cover_positive_point_fraction` | first pin the exact claim, as for D05. Proposed: finite-field case from the `[src]` point count; number-field case: primes splitting completely in ℚ(ζ_n) have positive density (Mathlib `Nat.infinite_setOf_prime_and_modEq` gives infinitude; density needs the L-series step). General Chebotarev is out of reach and not claimed | — · 3–8k · Z |

## Rev 8 recount (2026-11-12): final theorem per Faltings result, remaining hypotheses, axioms

Scope as decided: §2–§7, Theorems 1–7 with the Corollary to Theorem 3, Theorem 5(a)(b), Theorem 6, Theorem 7(a)(b).
**Theorem 8, its Corollary and Theorem 9 (§8) are OUT OF SCOPE (decision 13)** and are not recounted.
Every theorem named below was checked to exist and `#print axioms` was run on it in a scratch file against the
built `.olean`s (scratch deleted). **Every one prints `[propext, Classical.choice, Quot.sound]`** (no `sorryAx`,
no custom axiom). Hypothesis classes: **paper** = a hypothesis or definition of Faltings' statement (or a standing
setting hypothesis: `hGI`, genus, connectedness, minimality, semistability bundled in `FaltingsModuliSurface`);
**cite** = a named classical citation (table below); **open** = a named Prop that is neither, i.e. not done.

### Rev 8.0 — decision: the canonical metric on λ(O) is Faltings' residue-Serre metric (`_serre`)

`faltingsLambdaNu0` (rr/FaltingsLambdaNormalization.lean) puts the Dolbeault-L² metric on `H¹(X_w, O)`; Faltings'
metric (p. 394, p. 401) is the residue-Serre dual of `‖ω‖² = (i/2)∫ω∧ω̄`, which is `1/π` times it on every vector
(rr/FaltingsTheorem7bFinal.lean, `faltingsT7b_lambdaNu0_refScalar_mul_dzCoord`, `faltingsT7b_not_hodgeDz_lambdaNu0`;
THETA_PACKAGE_PLAN follow-up 43). **`faltingsLambdaNu0` is therefore off by `π` at genus one, and by `π^{h¹} = π^g`
on the determinant line in genus `g`.** User decision: the corrected metric is the canonical one. Nothing old was
edited; the new names are:
- rr/FaltingsLambdaNu0Canonical.lean (imports only FaltingsLambdaNormalization): `faltingsLambdaNu0Canonical
  := π^{h¹(X_σ,O)} · faltingsLambdaNu0`, `faltingsLambdaNu0SerreFactor` (`_pos`, `_log`), `_apply`,
  `_apply_of_h1_eq_one` (`= π · faltingsLambdaNu0` at `h¹ = 1`), `_smul`, `_pos`.
  Bridge (rr/FaltingsNoetherTheorem6Serre.lean): `faltingsLambdaNu0Canonical_eq_serre` — at the canonical unit
  metric and `h¹ = 1` it IS `faltingsLambdaNu0Serre` of Theorem 7(b).
  *Honest caveat:* Faltings' normalisation is PROVED in Lean only at genus one (`faltingsT7b_hodgeDz_serre`, under the
  citation `FaltingsGagaSerreBase`). For `g ≥ 2` the factor `π^g` is the same per-vector computation (the comparison
  `H¹(O) → H⁰(Ω¹)^∨` is `1/π` times an isometry), stated in prose, not proved.
- rr/FaltingsLambdaNu0Shift.lean, the shift lemma (any `ν0`, any `P`, `A`): if `ν0' = c_w · ν0` with constants
  `c_w > 0`, then `χ_{ν0'}(D) = χ_{ν0}(D) − Σ_w ε_w log c_w` for every Arakelov divisor `D`
  (`actualRRGreenHaarChi_zero_const_mul_nu0` at `D = 0` for any curve; `actualRRGreenHaarChi_const_mul_nu0` for all
  `D` via `RR.riemannRoch`; `actualRRGreenHaarChi_uniform_const_mul_nu0`: one `c` gives `−[K:ℚ]·log c`). Since
  `χ(D) = deg λ(RΓ(O(D)))`, this is the shift of every λ-degree (a larger metric lowers the degree).
- rr/FaltingsNoetherTheorem6Serre.lean, the `_serre` chain: `faltingsCanonicalNu0Serre` (`= π^{h¹}·faltingsCanonicalNu0`,
  `_eq`), `faltingsCanonicalNormalizationSerre`, `faltingsCanonicalLambdaLineSerre`, `…LambdaOmegaSerre`,
  `…LambdaOmega2Serre`, `faltingsCanonicalLambdaNormalizationSerre`, `faltingsCanonicalLambdaLineSerre_degree`,
  `faltingsCanonical_h1_eq_genus` (`h¹(X_w,O) = g` under GAGA), **`faltingsTheorem3_canonical_serre`**,
  **`faltingsNoether_theorem6_printed_serre`**, **`faltingsNoether_theorem6_lambda_closed_serre`**, and the shift:
  `faltingsModuliChi_serre_eq` (`χ_Serre(D) = χ(D) − Σ_w ε_w h¹(X_w,O) log π`), `faltingsModuliChi_serre_eq_genus`
  (`= χ(D) − [K:ℚ]·g·log π`), `faltingsModuliPairing_serre_eq`, `faltingsModuliDelta_serre_eq`,
  `faltingsModuliMinimal_serre_iff` (pairing, δ(X_w), minimality do not see ν0), **`faltingsNoether_theorem6_serre_shift`**
  (Noether's formula for χ with constant `c` ⇔ form for `χ_Serre` with constant `c − 12·g·log π`) and
  **`faltingsNoether_theorem6_lambda_closed_serre_shift`** (from the EXISTING inputs of
  `faltingsNoether_theorem6_lambda_closed`, `χ_Serre(ω̂)` satisfies Noether's formula with that shifted constant).
  So the form of Theorem 6 is unchanged; Faltings' `a(g)` is the old constant minus `12 g log π` (χ drops by
  `g log π` per place, weighted by `ε_w`; the user's "log π per place" is the genus-one case).
  Other consumers of `faltingsLambdaNu0`/`faltingsCanonicalNu0`: rr/FaltingsLambdaT1N.lean and
  rr/FaltingsLambdaFoldSystem.lean mention it only in prose (their theorems take a free `ν0`); Theorem 7(b) already
  uses `faltingsLambdaNu0Serre`; rr/FaltingsLambdaOmegaDetH0.lean (lattice of `λ(RΓ(ω̂))`, not a paper theorem) was
  not re-derived. The Delta/Riemann/Lambda intermediate Theorem-6 files are subsumed by the two `_serre` theorems.

### Rev 8.1 — table of results

| Faltings | final Lean theorem (file) | paper / setting hypotheses | named citations | open | axioms |
|---|---|---|---|---|---|
| **Thm 1** existence + uniqueness on `X_w` (p. 395) | `Noether.xSigmaArakelov_exists_system`, `Noether.xSigmaArakelov_system_unique` (rr/FaltingsLambdaXSigmaGreen.lean); (iii) is the definition `IsSystem` | `hGI`, `g(X_w) > 0`, connectedness, `A = μ_Ar` | — | — | std |
| Thm 1 (i) isometries `O(D) ≅ O(D')` | `Noether.xSigma_T1i` (rr/FaltingsLambdaTheorem1.lean) | a shift isometry `e`, `N` pair-shaped, equal `picToJac` classes | — (class equality is Abel) | (i) for arbitrary isometries is reduced to (ii) | std |
| Thm 1 (ii) `λ(D) ≅ λ(D − div f)` isometric for every `f` | `Noether.xSigmaT1iiGeneral_of_pairGenerated` (rr/FaltingsLambdaT1iiFinal.lean) | — | `XSigmaAbelPrincipal`, `XSigmaPrincipalPairGenerated` | — | std |
| Thm 1: the arithmetic λ-metric (fold) is the Theorem-1 system | `RiemannRochConstruction.actualRRGreenLambdaNorm_gaga_scalar_base` (rr/FaltingsLambdaBridgeBase.lean); `Noether.xSigmaArakelov_foldReach_eq_system` | normalisation `h0` at `O` | `FaltingsGagaCanonicalBase` | — | std |
| Thm 1 normalisation T1-N (p. 401) | **`Lambda.faltingsLambdaNu0Canonical_serreDual_sq`** (rev 8.5, every genus, rr/FaltingsLambdaNu0CanonicalNorm.lean): for `ω_1..ω_g ∈ H⁰(Ω¹)` and a Serre-dual basis `α` of `H¹(O)` (`e1(α_j)(ω_k) = δ_jk`), `ν0_can(1 ⊗ (α_1∧…∧α_g)^∨)² = det(⟨ω_j,ω_k⟩_{L²})`; `_eq_sqrt` (`= √det`, det real ≥ 0), `_of_orthonormal` (`= 1` for L²-ON `ω`), `_serreDualBasis_sq` (any basis `ω`, its Serre-dual basis `faltingsLambdaSerreDualBasis`); `faltingsLambdaNu0_serreDual_eq` (old ν0 = `π^{-g}·√det`); g = 1 coordinate form: `Elliptic.faltingsT7b_hodgeDz_serre` | canonical unit metric `Hc` | `FaltingsGagaSerreBase` | — (H06, Theorem 1 in families: see Rev 8.3) | std |
| **Thm 2** (p. 398) | `Noether.faltingsTheorem2_T1iiFinal_ONB` (rr/FaltingsTheorem2ONB.lean) | `ε > 0`, a Theorem-1 system `ν`, `A = μ_Ar`, one place | `XSigmaJacobiRepresentationDiv`, `XSigmaAbelPrincipal`, `XSigmaPrincipalPairGenerated` | — | std |
| **Thm 3** (RR, p. 403) | `Noether.faltingsTheorem3_canonical_serre` (new, rr/FaltingsNoetherTheorem6Serre.lean): `χ(D) = ((D,D) − (D,ω̂))/2 + χ(O)`; divisor-level κ_ω form with no citation: `RR.riemannRoch` (rr/FaltingsRRPublicNames.lean) | genus `g ≥ 1`, `X : FaltingsModuliSurface` (regular, dim ≤ 2, smooth generic fibre, `hGI`; semistable is bundled but unused), `A = μ_Ar`, `ω̂ = K̂` | `ArakelovGagaH1Unit` (every `w`) | — (line-bundle form = divisor form by `frrCanonical_everyLineIsDivisorial`) | std |
| **Cor. to Thm 3** (p. 405) | `R08.faltingsRRCorollary_closed` (rr/FaltingsRRCorollaryClosed.lean); `…_totallyComplex` without `hreal`; `R08.faltingsRRCorollary_of_R08_actual_closed` (rr/FaltingsZetaHdualClosed.lean, input-structure form) | `deg D > 0`, `(D,D) > 0`, `A = μ_Ar`, genus ≥ 1 at every `w`, `ConnectedSpace X_w` (derivable) | `FaltingsGagaCanonicalBase` (Γb), `FaltingsGagaSectionDictionary`, `FaltingsGagaRealGram` (vacuous if `K` totally complex), `XSigmaJacobiRepresentationDiv`, `XSigmaAbelPrincipal`, `XSigmaPrincipalPairGenerated` | — | std |
| **Thm 4(a)** `(F_v, D) = log Nv · deg D_K` | `HodgeIndex.faltingsHodgeFibreDegreeActual_holds` (rr/FaltingsHodgeFibreDegreeHorizontal.lean) | — | — | — | std |
| **Thm 4(b)** vertical part negative semidefinite | `Hodge.faltingsHodge_fibre_negSemidef`, `Hodge.faltingsHodge_vertical_pair_nonpos` (rr/FaltingsHodgeFibre.lean, rr/FaltingsHodgeVertical.lean; the actual fibre `faltingsHodgeActualFibre` is an instance) | — | — | — | std |
| **Thm 4(c)** `(D,D) = −2[K:ℚ] ĥ(D)` | rev 8.7 (NO index / off-Θ restriction, rr/FaltingsTheorem4Index.lean): **`Theta4Index.faltingsHodge_perp_square_zero_iff_index`** (radical), **`Theta4Index.faltingsHodge_jacobian_negDef_index`** (Gram form), **`Theta4Index.faltingsHodge_theorem4c_index`** (formula with `ĥ` read over `K'`: `(D,D) = −2[K:ℚ]ĥ_{K'}(π^*D)`); inputs: genus `g`, `g(X_w)>0`, `X_w(ℂ)` connected, `FaltingsResolvedBaseChangeOffTheta` (new base-change citation), `FaltingsTheorem4OnThetaInputsAll`, `FaltingsThetaOffThetaShiftsAll`, `FaltingsNormalizationMuArAll`. CAVEAT for all older rows: H05 ⇒ index(X_K) ∣ g−1 (`Theta4Index.not_faltingsHodgeH05_of_index`), so they are vacuous otherwise; rev 8.6: **`Theta4.faltingsHodge_theorem4c_onTheta`** (rr/FaltingsTheorem4OnTheta.lean; + `_perp_square_zero_iff_onTheta`; NO `FaltingsThetaOnTheta`: inputs `T` + H05, H07, Γb, Jacobi/Abel/pair, `FaltingsThetaConcreteWeil`, `FaltingsThetaOffThetaShifts` (classical), hypothesis `FaltingsThetaOffThetaBase T` (some `E₀ ∈ P` off Θ; vacuous if `P(K) ⊂ Θ`)); **`Theta4.faltingsHodge_theorem4c_theta`** (rev 8.4, rr/FaltingsTheorem4Theta.lean; + `_perp_square_zero_iff_theta`; inputs: `T` + H05, H07, H12 (4(d)), Γb, Jacobi/Abel/pair (per place), `FaltingsThetaConcreteWeil` (classical), `FaltingsThetaOnTheta` (Faltings-own residual, on Θ only); rev 8.4); rev 8.3: `HodgeIndex.faltingsHodge_theorem4c_families` (new, rr/FaltingsTheorem4Families.lean; + `_perp_square_zero_iff_families`); old: `HodgeIndex.faltingsHodge_theorem4c` (rr/FaltingsHodgeIndex.lean, takes H06) | `D ⟂` fibres, `deg D = 0` | theta data `T` + H05, H07, **`FaltingsThetaFamilyWeilHeight`** (H06 in bounded form; see Rev 8.3) | — | std |
| Thm 4, last assertion (neg. semidefinite on `deg = 0`) | rev 8.7: **`Theta4Index.faltingsHodge_index_nonpos_index`** (H11: `faltingsHodge_numTrivial_torsion_index`; no index / off-Θ restriction; inputs as in the 4(c) row); rev 8.6: **`Theta4.faltingsHodge_index_nonpos_onTheta`** (H11: `faltingsHodge_numTrivial_torsion_onTheta`; no `FaltingsThetaOnTheta`, + `FaltingsThetaOffThetaShifts`, `FaltingsThetaOffThetaBase`); **`Theta4.faltingsHodge_index_nonpos_theta`** (rev 8.4; H11: `faltingsHodge_numTrivial_torsion_theta`); rev 8.3: `HodgeIndex.faltingsHodge_index_nonpos_families` (new, rr/FaltingsTheorem4Families.lean; actual fibres, vertical split discharged); H11: `faltingsHodge_numTrivial_torsion_families` | — | `T`, H05, H07, `FaltingsThetaFamilyWeilHeight` | — | std |
| **Thm 4(d)** signature | rev 8.7: **`Theta4Index.faltingsHodge_theorem4d_index`** (no index / off-Θ restriction; + H12); rev 8.6: **`Theta4.faltingsHodge_theorem4d_onTheta`** (no `FaltingsThetaOnTheta`, + `FaltingsThetaOffThetaShifts`, `FaltingsThetaOffThetaBase`); **`Theta4.faltingsHodge_theorem4d_theta`** (rev 8.4); rev 8.3: `HodgeIndex.faltingsHodge_theorem4d_families` (new; M5b and the finite set `S` discharged) | `g ≥ 2`, genus | `T`, H05, H07, `FaltingsThetaFamilyWeilHeight`, H12 (Mordell–Weil) | — | std |
| **Thm 5(a)** `(ω̂,ω̂) ≥ 0` | rev 8.8: **`HodgeIndex.faltingsTheorem5a_repaired`** (rr/FaltingsTheorem5Repaired.lean; same conclusion as `_final`: canonical `P`, `A = μ_Ar`, `ω̂ = K̂`, no free variable; Theorem 4 on `X'` from `Theta4Index.faltingsHodge_index_nonpos_index` via `faltingsTheorem5SectionInputs_repaired`). VACUOUS (do not use): `HodgeIndex.faltingsTheorem5a_final` (rr/FaltingsTheorem5Closed.lean) assumes `FaltingsTheorem5ThetaInputsAll`, which is FALSE (`Theta4Index.faltingsTheorem5ThetaInputsAll_forces_index`); old: `faltingsTheorem5a_closed_balance` | `g ≥ 2`, genus `g(X_K) = g`, minimal, `ConnectedSpace X_w` (derivable: `faltingsTheorem5_connectedSpace`) | `FaltingsGagaH1UnitAll`, `FaltingsSemistableBaseChangeSections` (the p. 410 field of `FaltingsArithmeticBaseChange`; the A05/X03 fields are no longer assumed), `FaltingsResolvedBaseChangeOffTheta`, `FaltingsTheorem4OnThetaInputsAll`, `FaltingsThetaOffThetaShiftsAll` (all satisfiable, Rev 8.8 audit), Γb, `FaltingsGagaSectionDictionary`, `FaltingsGagaRealGram`, `XSigmaJacobiRepresentationDiv`, `XSigmaAbelPrincipal`, `XSigmaPrincipalPairGenerated`; `FaltingsNormalizationMuArAll` PROVED at the canonical `N` (`faltingsNormalizationMuArAll_serre`) | — (slot PROVED: `faltingsTheorem5CanonicalSlot_serre`; `FaltingsTheorem5SectionInputs` PROVED from the citations: `faltingsTheorem5SectionInputs_repaired` (`g(X'_w) > 0` from GAGA, `ConnectedSpace X'_w` from `complexRationalPoint_nonempty_of_genus_pos`); `hlowSys` derived via `xSigma_nu_lower_all`) | std |
| **Thm 5(b)** | rev 8.8: **`HodgeIndex.faltingsTheorem5b_repaired`** (rr/FaltingsTheorem5Repaired.lean; canonical objects, no free variable). VACUOUS (do not use): `HodgeIndex.faltingsTheorem5b_final` (false citation `FaltingsTheorem5ThetaInputsAll`); old: `faltingsTheorem5b_of_arithmeticBaseChange` | `g ≥ 2`, genus, minimal, `D` Arakelov-positive | `FaltingsGagaH1UnitAll`, `FaltingsSemistableBaseChangeSections`, `FaltingsResolvedBaseChangeOffTheta`, `FaltingsTheorem4OnThetaInputsAll`, `FaltingsThetaOffThetaShiftsAll` | — | std |
| **Thm 6** (p. 412) | rev 8.9: **`Noether.faltingsNoether_theorem6_serre_of_boundaryCoefficientsOne`** (rr/FaltingsTheorem6Audit.lean; canonical metric, same conclusion as `_closed_serre`, no d4, no minimality). CIRCULAR (Rev 8.9 audit): `…_lambda_closed{,_serre}` and `…_serre_of_moduli` assume d8, which is PROVED equivalent to Theorem 6 (`faltingsModuliInput_iff_chiForm`, `…_iff_printedForm`) | semistable (bundled), genus `g` (`2 ≤ g`) | `ArakelovGagaH1Unit`, N12 `FaltingsModuliBoundaryCoefficientsOne` at the canonical λ-lines (per-place Mumford norm = `exp(-δ-c)`; NOT classical: Faltings pp. 413–416 / Moret-Bailly 1989) | — | std |
| **Thm 7(a)** `(ω,ω) = 0`, g = 1 | `Noether.faltingsTheorem7a_genusOne_unconditional` (rr/FaltingsPrincipalIsoGerm.lean) | minimal, genus 1 | — | — | std |
| **Thm 7(b)** (p. 419) | `Elliptic.faltingsElliptic_theorem7b_complete` (+ `_abel`) (rr/FaltingsTheorem7bComplete.lean), at `ν0 = faltingsLambdaNu0Serre` (= canonical) | genus 1 at every `w`, `eOmegaHat : O(ω̂) ≅ ω` (definition of ω̂), `A = μ_Ar`, `ConnectedSpace` (derivable) | `FaltingsGagaSerreBase` (Γs), `FaltingsEllipticMumfordAnalyticInput` (`M`), `XSigmaT1iiGeneral` (`hT1`; `_abel`: `XSigmaAbelPrincipal` + `XSigmaPrincipalPairGenerated`) | — | std |

("std" = `[propext, Classical.choice, Quot.sound]`.) **Closed modulo citations only:** Theorems 1 (on each fibre; g = 1
normalisation), 2, 3, Corollary to 3, 4(a), 4(b), 4(c), last assertion of 4, 4(d) (rev 8.3: H06 replaced by the citation
`FaltingsThetaFamilyWeilHeight`; rev 8.4: that input replaced by the classical `FaltingsThetaConcreteWeil` + the Faltings-own on-Θ `FaltingsThetaOnTheta`, H06 off Θ proved), 6, 7(a) (unconditional), 7(b). **Closed modulo citations (rev 8.8, rr/FaltingsTheorem5Repaired.lean):** 5(a), 5(b) (`faltingsTheorem5a_repaired`,
`faltingsTheorem5b_repaired`; the rev 8.4 `_final` versions assume the false `FaltingsTheorem5ThetaInputsAll` and are vacuous). **T1-N for g ≥ 2: closed modulo `FaltingsGagaSerreBase` (rev 8.5,
rr/FaltingsLambdaNu0CanonicalNorm.lean: the `π^{h¹}` factor of `faltingsLambdaNu0Canonical` is exactly the Serre/Dolbeault defect, every genus).**

### Rev 8.2 — named classical citations

| citation (Lean) | what it states | classical source | used by |
|---|---|---|---|
| `ArakelovGagaH1Unit` | the algebraic-to-Dolbeault map `H¹(X_w, O) → H¹_∂̄(X_w, O)` is bijective | Serre, GAGA (1956); Forster, *Lectures on Riemann surfaces* §§15–17 | Thm 3, Thm 6 |
| `FaltingsGagaCanonicalBase` (Γb) | GAGA for the fold's line bundles as an isomorphism of δ-functors compatible with Serre duality (residue), with the canonical analytification of the base carriers | Serre, GAGA; Hartshorne App. B; Griffiths–Harris Ch. 2 §2 | Thm 1 bridge, Cor. to Thm 3, Thm 5(a) |
| `FaltingsGagaSerreBase` (Γs) | Γb + GAGA H⁰ sends `1` to `1` + `e1(α)(ω) = ±(2πi)⁻¹ ∫ α_Dol ∧ ω` (residue/Dolbeault compatibility) | Griffiths–Harris Ch. 1 §1, Ch. 2 §2; Forster §17 | Thm 7(b), T1-N (g = 1) |
| `FaltingsGagaSectionDictionary` | a section `s` of `O(D')` is `f · 1_{D'}` with `div f + D' ≥ 0`, and GAGA sends `s ⊗_w 1` to `f` (`log|f|_w ∈ L¹`) | GAGA + Arakelov (1974) | Cor. to Thm 3, Thm 5(a) |
| `FaltingsGagaRealGram` | at a real place the L² Gram matrix of `K`-rational sections is real (`F_∞`-invariance) | complex conjugation on `X_w(ℂ)`; Arakelov (1974) | Cor. to Thm 3 (real `K`), Thm 5(a) |
| `XSigmaAbelPrincipal` | `div f = (ΣP − Q) − (ΣP' − Q')` ⇒ equal Abel–Jacobi classes | Abel's theorem (Griffiths–Harris Ch. 2 §2; Forster §20) | Thm 1(ii), Thm 2, Cor., Thm 7(b) `_abel` |
| `XSigmaJacobiRepresentationDiv` | every `E` with `L(E) = Ω(E) = 0` is linearly equivalent to a general `ΣP' − Q` | Jacobi inversion (Griffiths–Harris Ch. 2 §7; Forster §21) | Thm 2, Cor. |
| `XSigmaPrincipalPairGenerated` | principal divisors are sums of principal divisors `(ΣP − Q) − (ΣP' − Q')`, both general | moving a general effective divisor (Jacobi inversion + Riemann vanishing) | Thm 1(ii), Thm 2, Cor. |
| `XSigmaT1iiGeneral` | `ν(E − div f) = ν(E)` for every `f` (T1-ii) | Faltings p. 396 (ii); follows from the two previous citations (`xSigmaT1iiGeneral_of_pairGenerated`) | Thm 7(b) |
| `FaltingsMumfordInput` (d4) | Mumford's isomorphism `λ₁^{⊗13} ≅ λ₂ ⊗ O(Δ)`: a generic section with `ord_v = #nodes` | Mumford (1977); Moret-Bailly | Thm 6 |
| `FaltingsModuliInput` (d8) | one constant `c`: the archimedean norm defect is `Σ_w ε_w(δ(X_w) + c)` | Faltings p. 416 (moduli of stable curves, N05–N07, N12) | Thm 6 |
| `FaltingsEllipticMumfordAnalyticInput` | the discriminant section of `λ₁^{⊗12}` (ord = #nodes) is `(2πi)¹² Δ(τ) dz^{⊗12}` analytically | Ogg / Tate; Deligne (1985) | Thm 7(b) |
| `FaltingsArithmeticBaseChange` | intersection and χ multiply by `[K':K]` under base change; semistable base change resolves to sections | Hartshorne III.9.3; Lipman (1978); Deligne–Mumford (1969); Liu 10.3 | Thm 5(a)(b) `_final` (vacuous); rev 8.8 `_repaired` use only its field `FaltingsSemistableBaseChangeSections` (A05/X03 fields suspect, Rev 8.8 audit ★) |
| `FaltingsHodgeThetaData` + `FaltingsHodgeH05` | the Picard variety `P` of degree `g − 1` and the sections `n ↦ O(E + nD)` | Grothendieck / Raynaud (Picard functor) | Thm 4(c)(d), last assertion |
| `FaltingsHodgeNeronTate` (H07) | `h_Θ(E + nD) = n² ĥ(D) + O(n)`, `ĥ ≥ 0`, `ĥ = 0` iff torsion, positive definite mod torsion | Néron (1965), Tate; Lang, *Fundamentals of Diophantine Geometry* | Thm 4(c)(d) |
| `FaltingsHodgeMordellWeil` (H12) | `Pic⁰(X_K)` finitely generated (finite torsion, finite rank) | Mordell–Weil | Thm 4(d) |
| `FaltingsThetaFamilyWeilHeight` (H06, bounded form) | `−χ/[K:ℚ]` is a Weil height for `Θ` on `P(K)`: `∃ c B, ∀ E ∈ P, deg E = g − 1 → |χ(E) − (c − [K:ℚ] h_Θ(E))| ≤ B` (implied by H06, `faltingsThetaFamilyWeilHeight_of_isometry`) | Faltings 1984 p. 409 (λ(Rp_*ℒ) ≅ O(−Θ) isometric up to a constant; p. 396–397, 401); Moret-Bailly, *Métriques permises*, Astérisque 127 (1985), exp. II (continuity of the Theorem-1 metric over Pic^{g−1}(X_w)); Knudsen–Mumford (1976) (finite part) | Thm 4(c)(d), last assertion |
| `FaltingsThetaConcreteWeil` (rev 8.4, replaces the classical part of the previous row) | off `Θ` (`H⁰(X_K,O(E)) = H¹ = 0`), the concrete theta height `(log #H¹(X,O(E))_tors − log #H⁰_tors − Σ_w ε_w log ‖θ‖_w(E_w))/[K:ℚ]` is within `O(1)` of `T.thetaHeight` on `P` | **classical**: Knudsen–Mumford (1976) (div of the canonical section of `λ^{−1}` on `P` = `Θ̄` + fibral components); `θ` holomorphic on the Jacobian, `−log‖θ‖` a continuous Weil function for `Θ`; Weil height machine | Thm 4(c)(d), last assertion (rev 8.4 rows) |
| `FaltingsThetaOnTheta` (rev 8.4, residual ingredient 3) | at points of `P` ON `Θ`: `|χ(E) − (c − [K:ℚ] T.thetaHeight(E))| ≤ B` | **Faltings' own** (p. 396–397, 409: the Theorem-1 metric on `λ` is continuous across `Θ` in `L ∈ Pic^{g−1}(X_w)`); Moret-Bailly 1985. Not provable in the tree (no line bundle over the Jacobian); not avoidable (Pic^{g−1}(K) may lie in Θ). Rev 8.6: NOT used by the `…_onTheta` rows (which instead assume `FaltingsThetaOffThetaBase`); with `T` free some on-Θ pin of `T` is logically necessary when `P(K) ⊂ Θ` (doubling `T.neronTate`, `T.thetaHeight` keeps H05, H07, `FaltingsThetaConcreteWeil`) | Thm 4(c)(d), last assertion (rev 8.4 `…_theta` rows only) |
| `FaltingsThetaOffThetaShifts` (rev 8.6) | if `H⁰(X_K,O(E)) = H¹ = 0` and `deg D_K = 0`, then `O(E + nD)` is off `Θ` for infinitely many `n ∈ ℕ` | **classical**, elementary: the Zariski closure `Z` of `{n[D] : n ≥ M}` in `Jac(X_K)` is stable under `+[D]` (Noetherian), so `0 ∈ Z`; `E + Z ⊆ Θ` would put `E` on `Θ` | Thm 4(c)(d), last assertion (rev 8.6 `…_onTheta` rows) |
| `FaltingsThetaOffThetaBase T` (rev 8.6; hypothesis on `X`, not a citation) | some `E₀ ∈ P`, `deg E₀ = g − 1`, with `H⁰(X_K,O(E₀)) = H¹ = 0` (strengthens H05 `exists_base`) | false iff `P(K) ⊂ Θ` (e.g. bielliptic genus 3); then the `…_onTheta` rows are vacuous. Faltings passes to a finite extension | rev 8.6 rows |

Not a citation (open, listed above): `FaltingsHodgeThetaIsometry` (H06, exact form — no longer used by the final Theorem 4
rows, which take its bounded form `FaltingsThetaFamilyWeilHeight`, Rev 8.3), T1-N at `g ≥ 2` (closed in rev 8.5 modulo `FaltingsGagaSerreBase`: `Lambda.faltingsLambdaNu0Canonical_serreDual_sq`; rev 8.4: `FaltingsTheorem5CanonicalSlot`, `FaltingsTheorem5SectionInputs`, `hlowSys` discharged at the canonical normalization, rr/FaltingsTheorem5Closed.lean). New citation-row: `FaltingsGagaH1UnitAll` = `ArakelovGagaH1Unit` quantified over all surfaces (needed on the base-changed `X'`); `FaltingsTheorem5ThetaInputsAll` = Theorem 4's citations quantified over all surfaces.

New compiled files of this revision (roots entries added, lb.sh OK): rr/FaltingsLambdaNu0Canonical.lean,
rr/FaltingsLambdaNu0Shift.lean, rr/FaltingsNoetherTheorem6Serre.lean, rr/FaltingsHodgeTheorem4Closed.lean
(`faltingsModuli_horizontalBalance_unconditional`: `ArakelovPrincipalHorizontalBalance` for every `f`, from the
unconditional M5b; `faltingsHodge_index_nonpos_closed`, `faltingsHodge_theorem4d_closed`, `faltingsTheorem5a_closed_balance`).


### Rev 8.3 — H06 ("Theorem 1 in families") analysed; Theorem 4(c), last assertion, 4(d) closed modulo citations

File rr/FaltingsTheorem4Families.lean (in roots; built; every theorem prints std axioms).
- **What H06 asserts** (p. 409): pulled back along `s_E`, `λ(Rp_*ℒ) ≅ O(−Θ)` (metric `‖θ‖`, up to a constant) gives
  `χ(E) = c − [K:ℚ]·h_Θ(O(E))` for `O(E) ∈ P`, `deg E = g − 1`. The family is `L ∈ Pic^{g−1}(X_w)` on a FIXED `X_w`
  (not a family of curves). Ingredients: (1) archimedean off `Θ`: `ν(E)·‖θ‖(E) = exp(−δ/8)` when `L(E) = Ω(E) = 0`;
  (2) finite places: divisor of the canonical section of `λ^{−1}` on `P` (Knudsen–Mumford); (3) archimedean on `Θ`:
  continuity of the Theorem-1 metric in `L` (Faltings p. 396–397 construction + uniqueness; Moret-Bailly 1985).
- **True as stated?** Yes for the intended `T` (height of `div(can. section of λ^{−1})` on ONE multidegree component of
  `P`): χ at degree `g − 1` ignores infinite coefficients (increment `ε_w t (deg E + 1 − g) = 0`) and `div̂ f`. With
  several multidegree components in `InP`, or with the closure of `Θ_K`, only a bounded error holds (finitely many
  fibral constants), so one exact `c` is too strong. Theorem 4 needs only the bounded form.
- **Proved**: ingredient (1) per fibre, `Noether.xSigma_theorem1_theta_offTheta` (every `E` with `L(E) = Ω(E) = 0`:
  `E − div f = ΣP − Q` general and `ν(E)·‖θ‖(ΣP − Q) = exp(−δ/8)`) and `Noether.xSigma_thetaNorm_linEquiv_invariant`
  (`‖θ‖` is constant on linear-equivalence classes off `Θ`), from D03 + T1-ii and the accepted citations
  `XSigmaJacobiRepresentationDiv`, `XSigmaAbelPrincipal`, `XSigmaPrincipalPairGenerated`.
- **Citation** replacing H06: `FaltingsThetaFamilyWeilHeight T` (bounded form; `faltingsThetaFamilyWeilHeight_of_isometry`:
  H06 ⇒ it). Mechanism: `T.chiTheta c` (same `InP`, `neronTate`; theta height `(c − χ)/[K:ℚ]`) satisfies H06 exactly,
  H05, and H07 (`chiTheta_h07`, quadratic part moved by `≤ B/[K:ℚ]`); conclusions mention only `neronTate`.
- **Final theorems**: `faltingsHodge_theorem4c_families`, `faltingsHodge_perp_square_zero_iff_families`,
  `faltingsHodge_index_nonpos_families`, `faltingsHodge_numTrivial_torsion_families`, `faltingsHodge_theorem4d_families`.
  Hypotheses: paper's (`D ⟂ V`, `deg D = 0`; `g ≥ 2`, genus for 4(d)) + `T`, H05, H07, H12 (4(d)), `FaltingsThetaFamilyWeilHeight`.
- **Remains for a citation-free H06**: ingredients (2), (3), and wiring (1) to `χ` (per-place reading of `χ(E)` for
  `H⁰(X_K,O(E)) = H¹(X_K,O(E)) = 0` via `actualRRGreenLambdaLine_degree` + `actualRRGreenLambdaNorm_gaga_scalar_base`,
  and a concrete `thetaHeight`); `T` stays free data pinned by the hypotheses.

### Rev 8.4 — H06 off Θ proved; `FaltingsThetaFamilyWeilHeight` reduced (rr/FaltingsTheorem4Theta.lean)

File rr/FaltingsTheorem4Theta.lean (root `FaltingsTheorem4Theta`; lb.sh OK; every theorem prints std axioms).
- **(a) ingredient 1 wired into χ** (`Theta4.logMetric_offTheta`, `Theta4.chi_offTheta`): for `D` with
  `H⁰(X_K,O(D)) = H¹(X_K,O(D)) = 0`, `χ(D) = −(log #H¹(X,O(D))_tors − log #H⁰_tors) − Σ_w ε_w log(κ_w exp(−δ_w/8)/‖θ‖_w(D_w))`
  (finite part: rank-0 determinant ideals are trivial, `hqDetIdeal_eq_one`; archimedean part: bridge
  `R08.frc_greenNorm_volumeElement` (Γb), `χ_geom = 0`, Theorem-1 uniqueness `κ_w`, ingredient 1). `‖θ‖_w` on
  `Pic^{g−1}(X_w) ∖ Θ` is the definition `thetaNormAt` (value at a general representative).
- **(b)** concrete theta height `Theta4.thetaHeight` (Knudsen–Mumford finite part + `‖θ‖`); **H06 off Θ is a theorem**:
  `Theta4.faltingsModuliChi_offTheta` (`A = μ_Ar`): `χ(E) = c − [K:ℚ] thetaHeight(E)` exactly, one `c`.
  `Theta4.thetaFamilyWeilHeight_of_citations`: `FaltingsThetaFamilyWeilHeight T` ⇐ that + `FaltingsThetaConcreteWeil`
  (classical) + `FaltingsThetaOnTheta` (Faltings-own, on Θ only).
- **Final rows** (Thm 4(c), radical, last assertion, H11, 4(d)): `Theta4.faltingsHodge_*_theta`; `FaltingsThetaFamilyWeilHeight`
  is no longer a hypothesis. Remaining citations: classical — Γb, Jacobi inversion, Abel, pair generation, H05, H07,
  H12, `FaltingsThetaConcreteWeil`; Faltings-own — `FaltingsThetaOnTheta` (continuity across Θ of the Theorem-1 metric).
- Caveat (unchanged from H05): `exists_base` of H05 needs a K-rational divisor of degree `g − 1`, which can fail when the
  index of `X_K` does not divide `g − 1` (Faltings passes to a finite extension); then the final rows are vacuous.

### Rev 8.5 — T1-N at every genus (rr/FaltingsLambdaNu0CanonicalNorm.lean)
- **Statement** (`Lambda.faltingsLambdaNu0Canonical_serreDual_sq`): given `Γ : FaltingsGagaSerreBase` (the citation already used
  at g = 1), for `ω : Fin h¹(O) → H⁰(X_σ, Ω¹)` and a basis `α` of `H¹(X_σ, O)` with `e1(α_j)(ω_k) = δ_jk`,
  `faltingsLambdaNu0Canonical (detLineVector (1) α)² = det (complexFibreHolomorphicOneFormPairing ω_j ω_k)` (canonical unit
  metric). `detLineVector (1) α = 1 ⊗ (α_1∧…∧α_g)^∨`, so its norm is `det^{+1/2}` (the norm of `α∧` itself is `det^{-1/2}`);
  this is the form of the g = 1 Prop `FaltingsT7bHodgeDz` (`‖1 ⊗ dz‖ = ‖dz‖_{L²}`). Corollaries: `_eq_sqrt`, `_of_orthonormal`
  (`= 1`), `_serreDualBasis_sq` (for every basis `ω`, with `faltingsLambdaSerreDualBasis`), `faltingsLambdaNu0_serreDual_eq`
  (old `ν0` gives `π^{-g}·√det`).
- **Proof**: `serre` gives `e1(c_i)(ω_j) = (ε/π)·⟪v_{ω_j}, c_i,Dol⟫`; Dolbeault-ON `c` is an ONB of `H¹_Dol` (dimension count
  through `e1`); `|det(α→c)| = π^{-g}|det N|`, `|det N|² = det Gram` (Parseval,
  `faltingsLambdaNu0CanonicalNorm_det_mul_star`), `⟪v_ω, v_ψ⟫ = ⟨ψ, ω⟩_{L²}` (`…_complementary_inner`). The factor `π^{h¹}`
  of `faltingsLambdaNu0Canonical` cancels `π^{-g}` exactly. Axioms std. No genus hypothesis.

### Rev 8.6 — Theorem 4 without `FaltingsThetaOnTheta` (rr/FaltingsTheorem4OnTheta.lean)

File rr/FaltingsTheorem4OnTheta.lean (root `FaltingsTheorem4OnTheta`; lb.sh OK; every theorem prints std axioms).
- **Per place, the Theorem-1 metric on Θ is explicit** (`Theta4.nu_onTheta_insertion`; Theorem 1(ii) twice + ingredient 1):
  for every `E` and points `P, Q` with `L(E+P−Q) = Ω(E+P−Q) = 0`,
  `ν(E)·ι(E+P,P)·‖θ‖(E+P−Q) = ι(E+P,Q)·exp(−δ/8)` (`ι` = Arakelov–Green insertion factors).
- **Why `FaltingsThetaOnTheta` cannot simply be deleted**: `T` is free data and off Θ only `FaltingsThetaConcreteWeil` pins
  it. If `P(K) ⊂ Θ` (bielliptic genus 3, `Pic²(K) ⊂ π^*Pic¹(E) ⊂ W₂`), doubling `T.neronTate` and `T.thetaHeight` keeps H05,
  H07 and `FaltingsThetaConcreteWeil` (vacuous) but changes 4(c). A Weil height at a point ON Θ is not a sum of local terms
  (it needs `λ ≅ O(−Θ)` over `Pic^{g−1}` or a move over a finite extension), so the per-place formula does not give a pin.
- **What is proved instead**: Theorem 4 only needs the `n²` coefficient of `χ(E+nD)`, which is `(D,D)/2` for every `E` (built
  RR, `chi_translate`). H06 at INFINITELY many `n` on ONE line suffices (`quadCoeff_zero_of_frequently`), and those `n` can be
  taken off Θ: classical `FaltingsThetaOffThetaShifts` + hypothesis `FaltingsThetaOffThetaBase T`. Then
  `pair_self_of_offThetaBase` ⇒ `(D,D) = −2[K:ℚ]ĥ(D)`; `chiTheta_h07_of_pairSelf` transfers H07 to `T.chiTheta c` for every
  base `E` (on Θ or not), and the closed theorems apply.
- **Final rows** `Theta4.faltingsHodge_{theorem4c, perp_square_zero_iff, index_nonpos, numTrivial_torsion, theorem4d}_onTheta`:
  inputs Γb, per place Jacobi/Abel/pair, `T` + H05, H07 (+ H12), `FaltingsThetaConcreteWeil`, `FaltingsThetaOffThetaShifts`
  (all classical), hypothesis `FaltingsThetaOffThetaBase T`. **No Faltings-own citation.** Trade-off: vacuous when
  `P(K) ⊂ Θ` (in addition to the H05 caveat when `Pic^{g−1}(X_K)(K) = ∅`); there the rev 8.4 `…_theta` rows with
  `FaltingsThetaOnTheta` remain. Removing that case needs base change to a finite extension (`FaltingsArithmeticBaseChange`
  for χ and the pairing, as in Theorem 5) or the line bundle `λ` over `Pic^{g−1}` (Moret-Bailly).

### Rev 8.7 — Theorem 4 without the index restriction (rr/FaltingsTheorem4Index.lean)

File rr/FaltingsTheorem4Index.lean (root `FaltingsTheorem4Index`; lb.sh OK; every theorem prints std axioms).
- **Vacuity, proved**: H05 (`exists_base`) ⇒ index(X_K) ∣ g − 1 (`Theta4Index.faltingsHodgeH05_index_dvd`,
  `not_faltingsHodgeH05_of_index`); every earlier Theorem-4 row (H05 in its inputs) is vacuous when the index does not
  divide `g − 1` (e.g. genus-2 curves of index 2). `FaltingsThetaOffThetaBase` needs a degree-`(g−1)` divisor off Θ
  (`faltingsThetaOffThetaBase_exists`). **`FaltingsTheorem5ThetaInputsAll` is FALSE as stated**: it forces every minimal
  genus-`g` surface to have index ∣ g − 1 (`faltingsTheorem5ThetaInputsAll_forces_index`), so the Theorem-5 finals of
  rr/FaltingsTheorem5Closed.lean assume a false citation (to be repaired with the `…_index` rows; not done here).
- **Fix (Faltings' finite extension)**: core `FaltingsTheorem4Core` (last assertion, 4(c) radical, Gram negativity);
  4(d) from the core (`faltingsHodge_theorem4d_core`); Rev 8.6 rows give the core on `X'` (`faltingsTheorem4Core_onTheta`);
  transfer `faltingsTheorem4Core_of_baseChange` (pairing ×[K':K]; degree preservation PROVED from `π^*F_w = Σ F_{w'}`;
  ⟂V preserved; torsion reflected by the norm); `pair_self_eq_zero_of_torsion` (torsion ⇒ isotropic, index-free).
- **New citation `FaltingsResolvedBaseChangeOffTheta g N`** (bundled with `FaltingsArithmeticBaseChange` as
  `FaltingsArithmeticBaseChangeResolved`): none of the old fields applies (plain fibre product may be singular;
  `semistableSections` needs minimality and gives only ω̂-pairings). Resolved semi-stable model `X'`, `π`, `pb = π^*`,
  `E₀` of degree `g−1` off Θ over `K'`, with genus, `X'_{w'}(ℂ) ≅ X_w(ℂ)`, `π^*F_w`, projection formula, ⟂V, norm.
  Existence of `K'`, `E₀` is in the citation (no closed points of `X_K` are constructed in the tree).
  `FaltingsTheorem4OnThetaInputsAll`: Rev 8.6 citations on every genus-`g` surface WITH such an `E₀` (satisfiable);
  `FaltingsThetaOffThetaShiftsAll`, `FaltingsNormalizationMuArAll` (`A = μ_Ar`).
- **Final rows** `Theta4Index.faltingsHodge_{index_nonpos, perp_square_zero_iff, numTrivial_torsion, jacobian_negDef,
  theorem4d, theorem4c}_index`: no H05/`FaltingsThetaOffThetaBase`/`FaltingsThetaOnTheta` on `X`. 4(c)'s formula is
  stated with `ĥ_{K'} ∘ π^*` (a theta datum on `X` itself cannot be pinned when index ∤ g − 1).

### Rev 8.8 — Theorem 5 repaired; citation audit (rr/FaltingsTheorem5Repaired.lean)

File rr/FaltingsTheorem5Repaired.lean (root `FaltingsTheorem5Repaired`; lb.sh OK; every theorem prints std axioms).
- **Repair.** Theorem 5 uses Theorem 4 at one point only: the first component of `FaltingsTheorem5SectionInputs`
  (the last assertion of Theorem 4, `FaltingsHodgeIndexNonpos N X'`, on the base-changed `X'` of p. 410, consumed by C03).
  `faltingsTheorem5SectionInputs_serre` took it from `faltingsHodge_index_nonpos_families` + the FALSE
  `FaltingsTheorem5ThetaInputsAll`; `faltingsTheorem5SectionInputs_repaired` takes it from
  `Theta4Index.faltingsHodge_index_nonpos_index` (Rev 8.7). Its standing inputs on `X'` are derived: `g(X'_w) > 0` from
  GAGA, `ConnectedSpace X'_w(ℂ)` from `hGI` + `complexRationalPoint_nonempty_of_genus_pos`
  (`faltingsTheorem5_connectedSpace_of_genus`). `FaltingsNormalizationMuArAll` is PROVED at the canonical normalization
  (`faltingsNormalizationMuArAll_serre`), so it is not a hypothesis. The base-change citation is narrowed to the field
  actually used, `FaltingsSemistableBaseChangeSections` (`faltingsTheorem5BaseChange_of_semistableSections`); 5(a) re-runs
  the proof of `faltingsTheorem5a_closed` with it. Finals: **`faltingsTheorem5a_repaired`**, **`faltingsTheorem5b_repaired`**
  (conclusions identical to the `_final` ones). `faltingsTheorem5a_final` / `_b_final` are vacuous and should not be cited.
- **Audit criterion**: a citation is defective if it is unsatisfiable, or is false for some surface/data it quantifies
  over. "OK" below = a satisfiability argument (classical), not a Lean proof unless stated.

| citation (used by) | verdict | argument / counterexample |
|---|---|---|
| `FaltingsTheorem5ThetaInputsAll` (old Thm 5 finals) | **FALSE** | forces index ∣ g−1 on every minimal genus-`g` surface (`faltingsTheorem5ThetaInputsAll_forces_index`); genus-2 curves of index 2. Replaced (this rev) |
| `FaltingsHodgeH05` with `T` on `X` (all Rev ≤ 8.6 Thm 4 rows) | unsatisfiable when index ∤ g−1 | `not_faltingsHodgeH05_of_index` (Rev 8.7); superseded by `…_index` rows |
| `FaltingsThetaOffThetaBase` (Rev 8.6 rows, hypothesis) | false when `Pic^{g−1}(K) ⊂ Θ` | bielliptic genus 3 (Rev 8.6); superseded by `…_index` rows |
| `FaltingsGagaH1UnitAll` (Thm 5; = `ArakelovGagaH1Unit` on every surface, every `w`, any genus) | OK | no free data (bijectivity of the actual comparison map); injectivity and the reduction to surjectivity are proved (`arakelovGagaH1Unit_of_h1Surjective`, rr/FaltingsArakelovSerreDualityClosed.lean); surjectivity is GAGA / Mittag-Leffler for every compact Riemann surface (genus 0: `0 → 0`) |
| `FaltingsNormalizationMuArAll N` (Thm 4 `…_index`) | **PROVED** at canonical `N` | `faltingsNormalizationMuArAll_serre` (`dif_pos`) |
| `FaltingsThetaOffThetaShiftsAll` (Thm 4 `…_index`, Thm 5 repaired) | OK, every surface, every genus | `OffTheta` reads only generic ranks (flat base change, `H^q(X,O(D)) ⊗ K`); `D_K` torsion of order `m`: `n ∈ mℕ` give `O(E+nD) ≅ O(E)`; in general the closure `Z` of `{n[D_K] : n ≥ M}` satisfies `Z + [D] ⊆ Z`, so `Z + [D] = Z` (Noetherian descending chain of closed sets, translation bijective), hence `0 ∈ Z`; `Θ` closed and `E ∉ Θ` give `E + n D ∉ Θ` for some `n ≥ M`. Genus 0/1 checked directly |
| `FaltingsResolvedBaseChangeOffTheta g N` (Thm 4 `…_index`, Thm 5 repaired) | OK at canonical `N` (the only `N` where asserted); inherits caveat (★) | `K'` ⊇ residue field of a closed point and a field of definition of a point of `Pic^{g−1}(K̄) ∖ Θ` (nonempty, `Θ` a divisor); `X(K') ≠ ∅` makes that class a `K'`-divisor `E₀`; `X'` = minimal resolution of `X ×_{O_K} O_{K'}` (A_n singularities, Lipman; semistable); `X'_{w'}(ℂ) = X_w(ℂ)`; `π^*F_w = Σ_{w'|w} F_{w'}`; projection formula for the finite flat part and Green functions transported; `π^*D ⟂ V'` since `(π^*D, V') = (D, π_*V')`; torsion reflected by `N_{K'/K} ∘ π^* = [K':K]`. `pb` is existential but pinned (infinite part, pairing scaling) |
| `FaltingsTheorem4OnThetaInputsAll g N` (Thm 4 `…_index`, Thm 5 repaired) | OK (restricted to surfaces with `E₀` off Θ) | Γb, Jacobi/Abel/pair: as at one surface (below). `T`: `Pt = Div`, `pt = id`, `InP E :⇔ deg E = g−1 ∧ (V,E) = (V,E₀) ∀ vertical V` (one multidegree: H05 `section_mem` holds since `D ⟂ V`), `thetaHeight` = a Weil height for `Θ` on `Pic^{g−1}`, `neronTate` = its quadratic part `ĥ`. H07: Weil height machine (`h_Θ(E+nD) = n²ĥ(D) + O(n)`), Néron–Tate (`ĥ ≥ 0`, `= 0` iff torsion), positive definiteness on `Pic⁰(X_K) ⊗ ℝ` (Mordell–Weil: ℤ-independent mod torsion ⇒ ℝ-independent). `FaltingsThetaConcreteWeil`: on ONE multidegree component the Knudsen–Mumford finite part differs from a Weil height by `O(1)` (on all of `Pic^{g−1}` it would not: adding vertical components changes `#H¹_tors` unboundedly — hence the multidegree restriction in `InP`) and `−log‖θ‖_w` is a continuous Weil function |
| `FaltingsSemistableBaseChangeSections g N` (Thm 5, field of `FaltingsArithmeticBaseChange`) | OK at canonical `N` | crepant minimal resolution (`ω_{X'} = π^*ω_X`, exceptional `(−2)`-curves `⟂ ω`, `X'` minimal); `K'` ⊇ Galois closure of `κ(p)`: strict transform of `p` = `deg p` distinct sections (char 0, reduced); projection formula; `Σ_{w'|w} ε_{w'} = [K':K]ε_w` for the archimedean constants `c_w` of `K̂` |
| `FaltingsArithmeticBaseChange.intersection` / `.haarChi` (A05/X03 on plain fibre products; old Thm 5 finals) | **SUSPECT (★), not used by the repaired Thm 5** | quantified over ALL `P, A, P', A'` with only area measure + normalized Green potential matched; with `K' = K`, `M = actualRRBaseChangeModelSelf`, identity `pointEquiv`, and `P' ≠ P` (`A'` chosen to give the same measure) it asserts that `actualRRIntersection` depends on `(P, A)` only through the area measure. The docstring (rr/FaltingsArithmeticBaseChange.lean) records that the horizontal self-restriction degree reads a Green "pole coefficient" in a chart of `P`; chart-independence is NOT proved. If it fails, the field is false (counterexample shape above). Repaired Thm 5 takes only `semistableSections` |
| (★) also for `FaltingsResolvedBaseChangeOffTheta` | inherited caveat | its pairing-scaling field compares `actualRRIntersection` at `faltingsCanonicalP X'` vs `faltingsCanonicalP X`; true if the pairing is intrinsic (Arakelov), same unverified chart point |
| `FaltingsHodgeMordellWeil` (H12; Thm 4(d)) | OK | `FaltingsHodgePic0 = Div⁰/⟨div̂ f, vertical, Σ r_w F_w⟩ ≅ Pic⁰(X_K) ⊆ Jac(K)`: Mordell–Weil |
| `FrcGagaCitation` Γb, `FaltingsGagaSerreBase` Γs, `FaltingsGagaSectionDictionary`, `FaltingsGagaRealGram` (Thm 1 bridge, T1-N, Cor., Thm 5(a), Thm 7(b)) | OK (per surface) | existential GAGA data + properties of it, at one fixed `X`; satisfied by the canonical GAGA isomorphism (Serre; residue/Dolbeault compatibility); `RealGram`: `F_∞`-invariance at real places, vacuous for totally complex `K` |
| `XSigmaJacobiRepresentationDiv` at `p₀` (Thm 2, Cor., Thm 5(a)) | OK, every `p₀` | `E` with `L(E) = Ω(E) = 0`: for general `Q`, `h⁰(E+Q) = 1` (else `K−E−Q` effective for all `Q`, contradicting `Ω(E) = 0`), the unique `ΣP' ∈ |E+Q|` has distinct non-special points; `ΣP'−Q = E` is off Θ, so `θ ≠ 0`, `det ≠ 0` (general) |
| `XSigmaAbelPrincipal` at `p₀` | OK, every `p₀` | Abel's theorem (base point only shifts `picToJac` by a constant) |
| `XSigmaPrincipalPairGenerated` at `p₀` | OK (classical moving lemma; not re-checked in detail) | a pair-shaped principal divisor is `div` of a function of degree `≤ g+1` with general polar/zero divisors; every `div f` is a sum of such (Riemann–Roch reduction of degree); closure is a submonoid but pair shapes are closed under negation (swap) |
| `XSigmaT1iiGeneral` (Thm 7(b)) | OK | implied by Abel + pair generation (`xSigmaT1iiGeneral_of_pairGenerated`) |
| `ArakelovGagaH1Unit` (Thm 3, Thm 6) | OK | as `FaltingsGagaH1UnitAll` |
| `FaltingsMumfordInput` d4 (Thm 6) | OK (per surface, data) | Mumford isomorphism, section with `ord_v = #nodes` (Mumford 1977, Moret-Bailly) |
| `FaltingsModuliInput` d8 (Thm 6; ∀ surfaces of genus `g`, one `c`) | OK; transparency remark | by `FaltingsMumfordInput.infiniteDelta_sum_eq` the free `lam1, lam2, M` drop out of the summed statement: d8 says `13χ(ω̂) − χ(2ω̂) − Σ_v log q_v·#nodes_v = Σ_w ε_w(δ(X_w) + c)` whenever d4 data exist — this is Noether's formula (Faltings p. 416, Moret-Bailly) in summed form, i.e. essentially the content of Theorem 6 itself; true for every regular surface with reduced nodal fibres (a blow-up changes `(ω,ω)` by `−log q_v` and `#nodes` by `+1`, consistent); `two_le` makes it unsatisfiable for `g < 2` (Theorem 6 is a `g ≥ 2` statement) |
| `FaltingsEllipticMumfordAnalyticInput` (Thm 7(b)) | OK (per surface) | `Δ(τ)` / Ogg–Tate, at one `X` of genus 1 |

**Net result.** Defective: `FaltingsTheorem5ThetaInputsAll` (false; replaced), H05/`FaltingsThetaOffThetaBase` on `X`
(already superseded in Rev 8.7). Suspect (unverified chart-independence, ★): the A05/X03 fields of
`FaltingsArithmeticBaseChange` (no longer assumed by any final Theorem-1–7 row after this revision) and, as an inherited
caveat, the pairing-scaling field of `FaltingsResolvedBaseChangeOffTheta`. All other citations of the final rows: satisfiable
by the arguments above; `FaltingsNormalizationMuArAll` proved at the canonical `N`.

### Rev 8.9 Theorem 6 audit (rr/FaltingsTheorem6Audit.lean)

File rr/FaltingsTheorem6Audit.lean (root `FaltingsTheorem6Audit`; lb.sh OK; every theorem prints
`[propext, Classical.choice, Quot.sound]`). Question: does d8 `FaltingsModuliInput` (with d4
`FaltingsMumfordInput`, GAGA H¹) carry the whole content of Theorem 6? **Answer: yes. d8 is
Theorem 6, proved in Lean below; the Rev 8.8 verdict "OK; transparency remark" is withdrawn.**

**What d4 asserts.** `FaltingsMumfordInput C λ₁ λ₂ μ` = a scalar `s ∈ K^×` with `s = ±μ` (μ is a
free parameter) and `ord_v(s) = #nodes_v` in the lattice of `λ₁^{13} ⊗ λ₂^∨`. At free lines this
is empty: **`faltingsMumfordInput_fabricated`** builds, for any curve with finitely many singular
fibres (proved for every surface, `faltingsNoetherNodeCount_support_finite`) and any reals
`d₁, d₂`, lines of degrees `d₁, d₂` and a d4 input (lattices `𝒪_K`, `∏ v^{#nodes_v}`, `s = 1`,
metric at one place). At the canonical λ-lines d4 is only the ideal-class part of Mumford's
isomorphism (`[λ₁^{13} λ₂^{-1}] = [Σ #nodes_v · v]` in `Cl(𝒪_K)`); μ being free, it pins no
archimedean norm. Conversely a d4 input forces finitely many singular fibres
(`faltingsMumfordInput_nodeSupport_finite`).

**What d8 asserts — Lean equivalences.**
- `FaltingsNoetherChiForm g N`: `∃ c, ∀ K X` of genus `g`,
  `13 χ(ω̂) − χ(ω̂+ω̂) = Σᶠ_v δ_v + Σ_w ε_w (δ(X_w) + c)` (no line, no section).
- **`faltingsModuliInput_iff_chiForm`** (every `N`): `FaltingsModuliInput g N ↔ 2 ≤ g ∧ FaltingsNoetherChiForm g N`.
  The universally quantified `λ₁, λ₂, μ, M` drop out (`infiniteDelta_sum_eq` / fabricated input).
- `FaltingsNoetherPrintedForm g N` = Theorem 6 as printed, `χ(ω̂) = (1/12)((ω̂,ω̂) + Σδ_v + Σε_w(δ+c))`.
  `faltingsNoetherChiForm_iff_printedForm` / **`faltingsModuliInput_iff_printedForm`**: given
  `χ(2ω̂) = χ(ω̂) + (ω̂,ω̂)` on genus-`g` surfaces (Theorem 3), **d8 ⟺ `2 ≤ g` ∧ Theorem 6 as printed**.
- `faltingsCanonicalSerre_chi_two_omega`: that identity holds at the canonical (Serre)
  normalization for genus `g ≥ 1` and GAGA (from `faltingsTheorem3_canonical_serre`).
- **`faltingsNoether_theorem6_serre_of_moduli`**: d8 alone (canonical Serre `N`) ⇒ Theorem 6 +
  p.402 δ-formula for every `X` of genus `g` with GAGA: **no Mumford input, no minimality**. So the
  `M` and `FaltingsModuliMinimal` hypotheses of `…_lambda_closed{,_serre}` are redundant, and the
  only non-RR content of those rows is d8 = the theorem itself. Theorem 6 "follows" from d8 by
  unfolding + Riemann–Roch.
- **`faltingsModuliBoundaryCoefficientsOneSummed_iff`**: (degrees of the λ-fields = χ's) the
  summed N12 row ⟺ d8 ∧ (ideal-class part of Mumford). So summed N12 is also circular.

**Faltings' actual proof (pp. 411–416) vs. the tree.** Correction to the brief: δ(X) is NOT
defined by the Mumford norm. It is defined analytically (§3, p.402: `‖θ‖(P₁+…+P_g−Q) =
exp(−δ/8)·‖det ω_i(P_j)‖ / ∏ G(P_i,P_j) ∏ G(P_i,Q)^{…}`; in the tree `faltingsDelta`, and the p.402
formula is proved at the canonical choices). Theorem 6's content beyond Riemann–Roch is that
`−log ‖μ‖_w − δ(X_w)` is a universal constant, μ = Mumford's isomorphism. Ingredients and status:

| ingredient | classical source | in the tree |
|---|---|---|
| (i) Mumford iso `λ₁^{13} ≅ λ₂ ⊗ O(Δ)` over `M̄_g/ℤ` | Mumford 1977; Moret-Bailly | NOT proved. Only d4 (class part, free scalar) / N12's `ord` clause; no moduli stack in the tree |
| (ii) finite part: `div μ = Δ`, multiplicity 1 at each node (`c_j = 1`, p.415 `Y²=Z²=−1`, `Y·Z=1`) | Deligne–Mumford; Faltings p.415 | assumed (d4 `ord`, N12 `ord`); finiteness of singular fibres PROVED; node geometry N13: rr/FaltingsModuliNodeGeometryDischarge.lean |
| (iii) λ-lines with Faltings' metric = Hodge side; `deg λ(D) = χ(D)`; Serre duality; Theorem 3 | Faltings Thm 1, 3 | PROVED: built λ-lines (`actualRRGreenLambdaLine_degree`), canonical ν0 (`faltingsLambdaNu0Canonical`), `faltingsTheorem3_canonical_serre` (GAGA) |
| (iv) `log‖μ‖ + δ` constant on `M_g(ℂ)`: curvature, boundary growth, Koecher/Hartogs on `A_g` (N05), unit-constant (N06), level-2 covers (N07) | Faltings pp. 413–416 (his own argument); Moret-Bailly 1989 | NOT proved; N05/N06/N07 are only stated as shapes; no `M_g`, `A_g`, Satake. Lives in d8 / N12's archimedean clause |

**Restructuring.** The non-circular replacement, as far as the tree allows, is the per-place N12
row `FaltingsModuliBoundaryCoefficientsOne` at the canonical λ-lines (a section of
`λ(ω̂)^{13} ⊗ λ(2ω̂)^{-1}` with divisor Δ and `−log‖s‖_w = δ(X_w) + c`). It mentions neither `χ` nor
the Arakelov pairing, and it is strictly stronger than d8 (per place, plus the class condition).
**`faltingsNoether_theorem6_serre_of_boundaryCoefficientsOne`** (`2 ≤ g`, N12) gives the same
conclusion as `_closed_serre` (formula + p.402) for every `X` of genus `g` with GAGA, no d4, no
minimality; the passage N12 → Noether uses only the project's (iii) and the product formula.
**Honest assessment:** N12 is not a classical (pre-Faltings) input; its archimedean clause is
(iv) applied to (i), i.e. the analytic heart of Theorem 6, citable as Faltings 1984 pp. 413–416 or
Moret-Bailly, *La formule de Noether pour les surfaces arithmétiques*, Invent. Math. 98 (1989).
Satisfiable (witness `±μ`) provided the built λ-lines are Faltings' metrized determinants with
their integral structure. What remains for an honest proof of Theorem 6: (i) and (iv) — a moduli
space of stable curves over ℤ (or a substitute family argument), Mumford's isomorphism with its
boundary divisor, the curvature of Faltings' metric and of `δ`, and the Koecher/Hartogs
constancy. None is within reach of the current tree. Recommendation: cite Theorem 6 rows as
"conditional on N12 (Faltings/Moret-Bailly norm comparison)", never as "closed modulo classical d8".

**Decision 14 (user, 2026-11-13).** N12 (`FaltingsModuliBoundaryCoefficientsOne`, per place, canonical λ-lines) is
accepted as a *cited* input, labelled **Faltings' own argument** (Faltings 1984 pp. 413–416; Moret-Bailly,
Invent. Math. 98 (1989)), not classical background. The final form of Theorem 6 is
`faltingsNoether_theorem6_serre_of_boundaryCoefficientsOne` (hypotheses: `2 ≤ g`, genus, GAGA, N12). The d8-based
rows (`faltingsNoether_theorem6_lambda_closed{,_serre}`) are circular and are not to be cited as results.

## Rev 7 recount and priorities (2026-10-31)

Read-only recount on HEAD `386f4d49b` (57 commits after `372b41891`). Nothing was compiled and git was not touched.
The status words and checks are those of rev 6:
- every cited file is under `RequestProject/**` or is a `FaltingsRR` root;
- its `.olean` is newer than the source;
- grep finds no `sorry`/`admit`/`axiom`.

All 196 `.lean` files added or changed since rev 6 pass these checks (59 rr roots, 137 under RP). Several rr headers still say
"SOURCE ONLY / UNCOMPILED" (FaltingsC01VerticalAdjunction, FaltingsZetaHorizontalDegreePos, FaltingsZetaGenericSections,
FaltingsZetaH0NegativeDegree, FaltingsZetaDivisorSectionsReverse, FaltingsZetaProductInequality,
FaltingsZetaGenericCurveFactsReduction). All of them are roots with fresh `.olean`s, so the headers are stale. Still
without `.olean`: rr/FaltingsLambdaWordIndependence.lean (T1-W) and rr/FaltingsArakelovAlgebraicMeromorphicLocalForm.lean
(the `…LocalFormAtPoints` reduction of A02). rr/FaltingsRRM5ceGreenSections.lean is not a root and has no `.olean`.

Rules applied, as in rev 6:
- Standing setting hypotheses are not open Props: `hGI`, g ≥ 1, d10 `FaltingsZetaSetup`, and the new
  `FaltingsModuliMinimal` (numerical minimality, (D, K) ≥ 0 for vertical D).
- A theorem whose inputs are named Props, or data structures that do not occur in its conclusion, is **conditional**.
- A row stays **partial** if the theorem's conclusion is about hypothesis data (for example the Theorem-1 volume field of
  `FaltingsT2VolumeData`, or τ of `FaltingsEllipticTorusModel`), or if a free predicate replaces the paper's object (the
  `bad`/`exceptional` sets of Theorem 9, where φ does not occur).

**Counts, rev 7 (108 in-scope rows; HEAD `386f4d49b`).**

| status | §2 | §3 | §4 | §5 | §6 | §7 | §8 | total |
|---|---|---|---|---|---|---|---|---|
| built | 3 | 6 | 8 | 5 | 0 | 5 | 4 | **31** |
| conditional | 2 | 2 | 1 | 0 | 2 | 2 | 3 | **12** |
| hypothesis | 0 | 0 | 0 | 0 | 1 | 0 | 0 | **1** |
| Del-proved | 0 | 0 | 0 | 0 | 3 | 0 | 0 | **3** |
| partial | 2 | 9 | 7 | 1 | 3 | 2 | 13 | **37** |
| missing | 0 | 3 | 2 | 13 | 5 | 0 | 1 | **24** |

**Rows whose status changed since rev 6 (22).**

| row | rev 6 → rev 7 | evidence |
|---|---|---|
| D02 | partial → **built** | RP/Theta/Analytic/ThetaCurvature.lean:`laplacian_log_thetaNorm_line` (curvature of ‖θ‖ is translation-invariant); the norm and the integral were already built |
| D04 | partial → **conditional** | rr/FaltingsDeltaXSigmaSpec.lean:`faltingsDeltaSpecXSigma` (d5 instance at μ_Ar, via RP/Theta/Surface/FaltingsDelta{QStep,PStep,Generic}.lean:`faltingsRatio_constant`), given `RiemannClassical` and `RiemannVanishingMult`. `detNormXSigma_indep` and `resNorm_mul_deriv_eq_residue` are in rr/FaltingsDeltaXSigmaBasis.lean |
| T1-Θ | missing → partial | RP/Theta/Analytic/ThetaCurvaturePullback.lean:`laplacian_log_thetaNorm_comp` and RP/Theta/Surface/AbelJacobiCurvature.lean:`laplacian_log_thetaNormJac_abelJacobi` (p.397 for one factor); RP/Theta/Analytic/DiagonalLaplacian.lean. No isometry on X^r |
| T2 | missing → partial | rr/FaltingsTheorem2.lean:`faltingsTheorem2`. It holds for any `S : FaltingsT2VolumeData`, whose field `theorem1` (★) and the bound `c ≤ v` are Theorem-1 outputs. The volume in the conclusion is S's |
| T2-a | missing → partial | rr/FaltingsTheorem2Volume.lean:`faltingsT2_volume_formula`, from (★); the Andreief identity is unconditional (rr/FaltingsTheorem2Andreief.lean:`faltingsT2_andreief`) |
| T1-N | missing → partial | rr/FaltingsLambdaNormalization.lean:`faltingsLambdaNu0`, `faltingsLambdaNu0_eq_of_orthonormal` (Hodge metric on λ(O), given `ArakelovGagaH1Unit`). The identification with the L² metric on Λ^g Γ(Ω¹) is in prose only |
| R05 | missing → partial | rr/FaltingsRRCorollary.lean:`faltingsRRCorollary`, from the data `FaltingsRRCorollaryInput` ((★), the lattice, covolume, R08). The docstring says it is effectively for totally complex K only |
| R06 | missing → **built** | rr/FaltingsRRCorollaryJensen.lean:`faltingsRRCor_jensen`, `faltingsRRCor_logNorm_nonpos` |
| R09 | missing → partial | rr/FaltingsRRCorollaryChi.lean:`faltingsRRCor_chi_nsmul`, `faltingsRRCor_chi_lower` (the χ half, from `RR.riemannRoch`). The covolume half is an input field |
| R10 | missing → partial | rr/FaltingsRRCorollaryMinkowski.lean:`faltingsRRCor_pi_closedBall` together with `faltingsTheorem2` (inherits T2's (★)) |
| C01 | missing → **built** | rr/FaltingsDeligneA02C01Imports.lean:`faltingsC01_vertical`: the adjunction identity, p_a(D) − 1 = ((D,D)+(D,K))/(2 log q_v), and, under minimality, no exceptional or (−1)-curve. It uses rr/FaltingsC01VerticalAdjunction.lean and Deligne's RP/Deligne/FRR/C01{Core,Pairing}.lean |
| N09 | missing → partial | RP/Theta/Support/ThetaModularMain.lean:`thetaNormLatticeIsometry` (Sp(2g,ℤ) law of ‖θ‖ up to a characteristic shift, at the level of norms) and `thetaNormPic_change_marking` (Jorgenson import). No line-bundle μ₄ statement |
| E01 | partial → **built** | RP/Faltings/Support/EllipticUniformization.lean:`nonempty_faltingsEllipticFibreUniformization` (X_σ ≅ ℂ/⟨1,τ⟩ at μ_Ar, μ_Ar flat). Caveat: uniqueness of τ up to SL(2,ℤ) is not stated, only the SL(2,ℤ)-invariance of ‖Δ‖ |
| E03 | partial → **built** | RP/Faltings/Elliptic/FibreTorusGreen.lean (Green = exp g_τ given U), with U now constructed (E01) and `FaltingsEllipticFibreUniformization.green_eq` |
| E07 | partial → **built** | rr/FaltingsEllipticGreenExpansionClose.lean:`faltingsEllipticPrintedGreenExpansion_holds` (Jorgenson RP/Faltings/Support/GreenExpansion*.lean) |
| E08 | missing → **conditional** | rr/FaltingsDeligneA02C01Imports.lean:`faltingsTheorem7a_of_section` (rr/FaltingsTheorem7a.lean), given M5b (`ArakelovPrincipalHorizontalBalance` for all f) and a rational section of ω on X_K (`heff`) |
| E09 | missing → **conditional** | rr/FaltingsEllipticTheorem7bGenusOne.lean:`faltingsElliptic_theorem7b_genusOne` (τ_w definite), given `M : FaltingsEllipticMumfordInput`, `Ar` (T1-N metric and Deligne `section_eq`) and `hlam1`. `faltingsEllipticDiscriminantIdentity_proof` is in |
| Z13 | partial → **conditional** | rr/FaltingsZetaTheorem8.lean:`faltingsZeta_theorem8`, given `FaltingsZetaTheorem8Inputs` (decomposition Z03–Z05, fundamental region Z07, envelope Z10) |
| Z14 | partial → **built** | rr/FaltingsZetaCorollary.lean:`faltingsZeta_reducible_le_convolution`, on the actual effective monoid |
| Z15 | partial → **conditional** | rr/FaltingsZetaCorollary.lean:`faltingsZeta_corollary`, given `FaltingsZetaGenericCurveFacts` and the Theorem 8 inputs. The curve facts reduce to `hdual` and `hmul` (rr/FaltingsZetaZ15Imports.lean:`faltingsZetaZ15_genericCurveFacts`) |
| Z16 | partial → **conditional** | rr/FaltingsDeligneA02C01Imports.lean:`faltingsZeta_irreducible_pole_closed`, `…_infinitely_many_irreducible_closed` (`hpos` discharged by rr/FaltingsZetaHorizontalDegreePos.lean), given Z15's inputs and `FaltingsZetaVerticalConvergence` |
| Z20 | partial → **built** | rr/FaltingsZetaTheorem9.lean:`faltingsZeta_cover_abscissa_lt` (with the Clifford branch), used on the actual surfaces in `faltingsZeta_theorem9b` |

Rows that progressed but keep their rev 6 status:
- **G05, conditional.** The Bergman identity is proved
  (rr/FaltingsArakelovAdmissibleOmegaFinal2.lean:`arakelovGreenBergmanIdentity_holds`), so
  `arakelovOmegaResidueMetric_omegaAdmissible_of_gagaOnly` needs only `ArakelovGagaH1UnitFinrank`. Its surjectivity half
  reduces to Mittag-Leffler connecting data (rr/FaltingsArakelovGagaConnecting.lean).
- **A02, conditional.** `arakelovPrincipalFiniteNormFormula_holds` (rr/FaltingsArakelovPrincipalNormFormula.lean) is
  proved. `arakelovPrincipal_pair_eq_zero_of_logAbsCurrent` leaves only `ArakelovPrincipalLogAbsCurrent` and `hS`. The A02
  horizontal half `faltingsA02_exists_principal` holds given a section `heff`.
- **N03 and N14, conditional.** rr/FaltingsNoetherTheorem6Delta.lean:`faltingsNoether_theorem6_delta` is Theorem 6 as
  printed, with the concrete δ and detNorm (no δ or detNorm hypothesis). Its hypotheses are listed below.
- **D01, partial.** Marking independence and the Riemann degree theorem (layer R6) are imported (RP/Theta/Support/*).
  `RiemannClassical` is still an interface, and T6 still assumes `PrimitiveEmbeddable`.
- **E04 and E05, partial.** E04 still lacks the identification with `residueMetric`. For E05, `FaltingsEllipticTorusData`
  still needs its `theta` and `det` fields for the concrete norms.
- **Z08, partial.** The algebraic half is closed (rr/FaltingsDeligneFRR3Imports.lean:`faltingsZetaSubvarietyFiniteProjection_holds`).
  The step from a subvariety of Γ(X_K, O(D)) to the real projection data (`FaltingsZetaBadLocusProjection`) is not made.
- **Z18 and Z19, partial.** `faltingsZeta_theorem9a` and `faltingsZeta_theorem9b` (rr/FaltingsZetaTheorem9.lean) are
  assembled on the actual surfaces. But `bad` and `exceptional` are free predicates and no covering φ occurs (Z17).
- **A05 and X03, partial.** The Props are restated at the actual pairing and χ, and the old free versions are refuted
  (rr/FaltingsRRBaseChange.lean). They are not proved.
- **R08, missing.** `serre` is reduced to all-D duality, and h⁰(D) = 0 for deg D < 0 is proved
  (`faltingsZetaZ15_h0_eq_zero_of_degree_neg`). The torsion of the arithmetic H¹ is untouched.
- **N12, missing.** The summed shape (rr/FaltingsIfaceModuliSummed.lean) is unchanged and unproved.
- **T1-W, partial.** rr/FaltingsLambdaWordIndependence.lean still has no `.olean`.
- **§5 Hodge index.** No rr/FaltingsHodgeIndex* or rr/FaltingsTheorem5* file exists, so H05–H12 and C03–C07 stay missing.

**Remaining work, grouped by what blocks it.** Hypotheses are read from the signatures of:
- `faltingsNoether_theorem6_delta` (T6δ);
- `faltingsTheorem7a_of_section` (T7a);
- `faltingsElliptic_theorem7b_genusOne` (T7b);
- `faltingsZeta_theorem8` (T8), `faltingsZeta_corollary` (Cor), `faltingsZeta_irreducible_pole_closed` (Z16);
- `faltingsZeta_theorem9a` and `faltingsZeta_theorem9b` (T9a, T9b).

Sizes are rough.

*(a) Ours, lane stopped or not started.*

| hypothesis | headline results blocked | size |
|---|---|---|
| `ArakelovOmegaRelGreenAdmissible`, `ArakelovOmegaRelGreenContinuous` (M5ce-close; Poincaré–Lelong and continuity for the Green metric of O(ω_rel)) | T6δ (2 hypotheses); R00 (κ_ω = (·, ω̂)) | 3–10k. Same engine as the next row |
| `ArakelovPrincipalLogAbsCurrent` (via `ArakelovPrincipalLogAbsLocalForm`; the `…AtPoints` file has no `.olean`) and the in-support row `hS` (M5b) | T7a (`hM5b`); makes A02 built; prerequisite of Z04/Z05, hence of T8, Cor, Z16, T9 | 3–10k + 2–5k |
| `ArakelovGagaH1Unit` (bijective H¹ comparison; the finrank form also needs `ArakelovAlgebraicSerreDualityRank`) | T6δ (at every w); G05 (finrank form); the T1-N normalization | 5–15k (injectivity, plus Mittag-Leffler surjectivity via rr/FaltingsArakelovGagaConnecting.lean) |
| `hlam1`, `hlam2`: λ-line degrees = χ(ω̂), χ(2ω̂) (N11: X02 with the Theorem-1 metric, T1-N; needs the A06 trace from Deligne) | T6δ; T7b (`hlam1`) | 3–8k |
| `Ar.metric` (λ₁ ⊗_w ℂ ≅ Γ(Ω¹) carries the L² metric; T1-N at g = 1) | T7b | 1–3k |
| `FaltingsZetaVerticalConvergence` (Euler product of the vertical classes at s₀) | Z16 | 1–2k |
| `FaltingsZetaBadLocusProjection` (Z08 bridge: algebraic bad locus to real projection data), plus a real covering φ | T9a | 3–8k |
| Z17 data (`exceptional`, `lift`, `recover`, `restr`, `restr'`, `hbase`, `hcover`, `hpull`, `hμdeg`, `hImage`), `hHurwitz`, `hdegL'` | T9b | 5–15k (Deligne FRR3 pullback pieces are in) |
| `FaltingsZetaTheorem8Inputs`: `IsDecomposition` (Z03–Z05), `FaltingsZetaH0FundamentalRegion` (Z07), `UniformEnvelope` (Z10, which needs H08/H09 and Z03 Mordell–Weil) | T8, Cor, Z16, T9a, T9b | Z04/Z05 3–8k after A02; Z07 15–40k; Z10 3–8k on top of Hodge index; Z03 ≥40k (research) |
| (★) Theorem-1 volume identity and `c ≤ v` (T1-iii, T1-Θ, D02); M5f `FaltingsLambdaMetric.word_independent` (T1-W) and T1-i | Theorem 2, R05 (and so C06 / Theorem 5(a)); R00 for admissible L̂ (and so H08) | 15–40k |
| §5 Hodge index (H05–H12) and Theorem 5 (C02–C06). Nothing is built; C02 needs `FrrCanonicalUnitFrameDiscriminant` (A07, 2–5k) | Hodge index 4(c,d), Theorem 5(a,b); Z10, and so T8 | 55–170k (H05 relative Pic, H07 theta height, H12 torsion) + 6–16k |

*(b) Deligne session (running).*

| hypothesis | headline results blocked | size |
|---|---|---|
| A06 all-D duality `hdual`, h¹(D) = h⁰(κ − D) (and the trace H¹(X, ω) ≅ O_K) | Cor, Z16, T9b (via `FaltingsZetaGenericCurveFacts`); T7a (`heff`, a section of ω_K at g = 1: a 1–2k adapter on our side once A06 lands); T6δ and T7b (`hlam*`, through N11) | Del |
| (iv-b)/(v) rational-place data for `hmul` (Clifford product inequality); `hfin` and the closed point (iv-a) are proved | Cor, Z16, T9b | Del |
| E09: `FaltingsEllipticMumfordInput` (a Tate section of λ₁^{⊗12} with ord_v = #nodes) and `Ar.section_eq` | T7b | Del (fallback: Ogg/Tate, classical-by-decision) |
| summed N12 `FaltingsModuliBoundaryCoefficientsOneSummed` + `hdeg1`, `hdeg2` | would discharge d8 (`hmod`) of T6δ | Del (d8 itself is classical-by-decision) |

*(c) Jorgenson session (running).*

| hypothesis | headline results blocked | size |
|---|---|---|
| `RiemannClassical` (`hRC`), `RiemannVanishingMult` (`hRV`) at every place | T6δ (the δ(X_w) formula and `faltingsCanonicalThetaNorm`); D04 | Jorgenson |
| D05 (separating-node degeneration of δ) | no headline result | Jorgenson |

*(d) Classical by decision.*

| hypothesis | headline results blocked |
|---|---|
| d4 `FaltingsMumfordInput` (Mumford, g ≥ 2) | T6δ |
| d8 `FaltingsModuliInput` (`hmod`, the archimedean defect δ(X_w) + c) | T6δ, N14 |
| Ogg/Tate at g = 1, if the Deligne E09 import does not land | T7b |

So T6δ's open inputs are:
- ours: M5ce-close (2), GAGA H¹, λ-degrees;
- Jorgenson: `hRC`, `hRV`;
- classical: d4, d8.

T7a's open inputs are M5b (ours) and `heff` (Deligne A06). T7b's are M and `section_eq` (Deligne E09), `Ar.metric` and
`hlam1` (ours, with the A06 trace). Theorems 8 and 9 rest on `FaltingsZetaTheorem8Inputs` (ours, research-scale through
Z03/Z07/Z10), on the curve facts (Deligne) and on the Z17 and Z08 data (ours). Theorem 5 and Hodge 4(c,d) have nothing
built.

**Recommended priority order for our side** (headline hypotheses removed per unit of work):
1. **One Poincaré–Lelong engine for algebraic local frames, then M5ce-close and M5b (≈ 6–15k).**
   M5ce-close's docstring says its two Props are the O(D) analogue of M5b's `ArakelovPrincipalLogAbsCurrent`, and
   `…LogAbsContinuous` is already proved. Restart the log|f| local form first (`…LocalFormAtPoints` needs only its
   `.olean`), then do the O(ω_rel) frames, then `hS`. This removes 2 hypotheses of T6δ and `hM5b` of T7a, makes A02
   built, and unblocks Z04/Z05.
2. **GAGA H¹ (≈ 5–15k).** Prove `ArakelovGagaH1Unit`: injectivity, plus surjectivity through
   `ComplexFibreGagaConnectingData`. This removes a T6δ hypothesis, makes G05 built and grounds T1-N. Ask Deligne for
   `ArakelovAlgebraicSerreDualityRank` alongside A06.
3. **N11 and T1-N metric identification (≈ 4–10k).** Switch X02 to the Theorem-1 metric with ν0 = `faltingsLambdaNu0`,
   and prove `Ar.metric`. Then `hlam1`/`hlam2` reduce to Deligne's A06 trace. This feeds both T6δ and T7b.
   After 1–3, T6δ depends only on Jorgenson (`hRC`, `hRV`), Deligne (A06 trace) and d4/d8.
4. **Small closers (≈ 3–6k).**
   - The `heff` adapter for T7a, as soon as Deligne's A06 lands; T7a is then unconditional.
   - `FaltingsZetaVerticalConvergence` (Z16).
5. **Theorem 9 data (≈ 8–23k).** Build a real covering φ on the models (Z17 data, `hHurwitz`, `hdegL'`) and the Z08 bridge
   `FaltingsZetaBadLocusProjection`. This makes T9a/T9b faithful, conditional on T8 inputs and the curve facts.
6. **Theorem 8 inputs (research-scale).** Z04/Z05 after step 1, then the Z07 fundamental region, then Z10. Z03
   (Mordell–Weil) and Z10's Hodge-index input tie this to §5.
7. **M5f, T1-i, T1-Θ, (★) and the §5 Hodge index / Theorem 5 (≥ 70k).** This is the only route to Theorem 2, R05,
   Hodge 4(c,d) and Theorem 5. It has the lowest return per unit of work and should restart after 1–4. A07
   (`FrrCanonicalUnitFrameDiscriminant`, 2–5k) is a cheap first step toward C02.

## Rev 6 recount (2026-10-31)

Read-only recount on HEAD `372b41891` (66 commits after `abf06906a`). Nothing was compiled and git was not touched.
Every status uses the rev 5 status words. For each cited file I checked four things:
- it is under `RequestProject/**`, or it is in the `FaltingsRR` `roots` of lakefile.toml;
- its `.olean` in `.lake/build/lib/lean` is newer than the source;
- grep finds no `sorry` in code (the only hit, in Arch/ComplexFibreMittagLefflerCore.lean, is in a docstring);
- grep finds no `axiom` declaration.

The audit files (`*Audit.lean`) contain `#print axioms` but no `#guard_msgs`, and their outputs are not saved. So
"standard axioms only" rests on the absence of `axiom` declarations, not on an audit transcript. Geometric
irreducibility of X_K (`hGI`) and g ≥ 1 are treated as standing hypotheses of the paper's setting, not as open
Props. No rr/FaltingsHodgeIndex* or rr/FaltingsTheorem5* file exists in this worktree, so the §5 Hodge-index work
(in progress elsewhere) is not counted.

**Counts, rev 6 (108 in-scope rows; HEAD `372b41891`).**

| status | §2 | §3 | §4 | §5 | §6 | §7 | §8 | total |
|---|---|---|---|---|---|---|---|---|
| built | 3 | 5 | 7 | 4 | 0 | 2 | 2 | **23** |
| conditional | 2 | 1 | 1 | 0 | 2 | 0 | 0 | **6** |
| hypothesis | 0 | 0 | 0 | 0 | 1 | 0 | 0 | **1** |
| Del-proved | 0 | 0 | 0 | 0 | 3 | 0 | 0 | **3** |
| partial | 2 | 7 | 4 | 1 | 2 | 5 | 18 | **39** |
| missing | 0 | 7 | 6 | 14 | 6 | 2 | 1 | **36** |

**Rows whose status changed since rev 5 (9).**

| row | rev 5 → rev 6 | evidence |
|---|---|---|
| G01 | conditional → **built** | rr/FaltingsArakelovBasePointFree.lean:`complexFibreHolomorphicOneFormsBasePointFree_of_geomIrred` discharges `hbpf` from `hGI` and g ≥ 1, via `complexFibreCanonicalBasePointFreeness_holds` (Arch/ComplexFibreMittagLeffler.lean, MDol). Both files have fresh `.olean`s, and rr/FaltingsArakelovAdmissibleOmegaFinal.lean:`arakelovMuAr` uses it |
| T2-b | partial → **built** | rr/FaltingsArakelovVolumeClaimProof.lean:`arakelovMJR` proves the C⁰ estimate, `ArakelovGreenJointRegularity` and `ArakelovSmoothingClaim` for `arakelovSmoothingKernels` (MJR). The spectral step `arakelovGreenSmoothing_offDiagonal_le` was already built; it is stated in operator form ⟪v_k, 𝒢 v_l⟫ |
| H03 | conditional → **built** | rr/FaltingsHodgeFibreConnectedDischarge.lean:`faltingsHodgeFibreConnected_of_geometricallyIrreducible` (Deligne fibre-chain adapter, root, fresh) discharges the `hconn` of `faltingsHodge_fibre_square_zero_iff`. The composition is one term application and is not stated as its own theorem |
| N07 | missing → **Del-proved** | rr/FaltingsNoetherDeligneImports.lean:`faltingsModuliThetaCharacteristics` closes d8's N07 shape by `exact` from RP/Deligne/Noether/ThetaCharIface.lean, which was imported byte-identically and has a fresh `.olean`. Caveat: the consumed shape is the *pointwise* count (2^{2g} characteristics, 2^{g−1}(2^g+1) even). It does not give the covers or the cartesian square |
| N13 | missing → partial | rr/FaltingsModuliNodeGeometryDischarge.lean:`faltingsModuliNodeGeometry_proof` proves Y² = Z² = −log q_v and Y·Z = log q_v for the actual pairing (root, fresh). The spin half (`SpinThetaVanishing`, theta T10–T11) is still open |
| E04 | missing → partial | RP/Faltings/Elliptic/TorusDelta.lean:`faltingsEllipticDzNorm_div_sqrt` (torus form, fresh). The identification with G05's `residueMetric` (M20d) is open |
| E05 | missing → partial | TorusDelta.lean:`faltingsEllipticTorusDelta_eq` (torus form). rr/FaltingsEllipticDelta.lean:`faltingsEllipticDeltaSpec` and `faltingsElliptic_faltingsDelta_eq` hold given the data structure `FaltingsEllipticTorusModel`. That structure is a data hypothesis, not a Prop, and its existence is M20d, so the row is kept at partial |
| E07 | missing → partial | TorusDelta.lean:`faltingsEllipticTorusGreen_halfPeriods` (= log 2); TorusGreenNormalization.lean:`faltingsEllipticTorusGreen_integral_eq_zero` (c = −log‖η‖, by a non-printed route). The printed expansion is only the named statement `FaltingsEllipticPrintedGreenExpansion` |
| Z08 | missing → partial | rr/FaltingsZetaFixedClassSubvariety.lean:`faltingsZeta_subvariety_summable` (lattice half). It assumes `FaltingsZetaSubvarietyFiniteProjection` (Noether normalization) and representative bounds, and it is not attached to X |

Rows that progressed but keep their rev 5 status (the weaker status was kept where there was doubt):
- **G05, conditional.** Diagonal regularization is now unconditional
  (rr/FaltingsArakelovAdmissibleOmegaFinal.lean:`arakelovGreenDiagonalRegularization_holds`), and `hbpf` and frame-chart
  compatibility are discharged. Two Props remain. rr/FaltingsArakelovAdmissibleOmegaBergmanProof.lean, the proof
  of the Bergman identity, has **no `.olean`** yet.
- **A02, conditional.** `ArakelovPrincipalLogAbsContinuous` is proved (`arakelovPrincipalLogAbsContinuous_holds`), and
  the archimedean product formula is built (rr/FaltingsArakelovPrincipalArch.lean).
- **R00, partial.** M5ce now proves κ_ω(D) = (D, K̂) and χ(D + div̂ f) = χ(D), conditionally:
  rr/FaltingsRRM5ceCanonical.lean, and rr/FaltingsRRM5ceClose.lean:`actualRRLineBundleCanonicalPairing_eq_pair_muAr`.
  M5g is built and unconditional (rr/FaltingsRRPartitionIndependenceFull.lean). No statement of Theorem 3 for
  admissible L̂ with the Theorem-1 metric exists yet (T1-i and T1-N are missing).
- **A04, built.** Its rev 5 caveat (P-independence waiting for M5g) is resolved.
- **D01, partial.** The following are built on X_σ:
  - Hodge decomposition (`hodgeDecompositionExistsSmooth_xSigma`);
  - L1, L2′ and L3 (`loopArea_xSigma`, `loopIntersectionUnimodular_xSigma`);
  - T6a (`nonempty_nondegChainMarking_xSigma`, RP/Theta/Surface/CupUnimodular.lean);
  - analytic RR for g ≥ 1 (RP/Archimedean/ComplexFibreAnalyticRRGeneral.lean:`complexFibreAnalyticRiemannRoch_of_genus_pos`).

  T6 itself (`exists_symplecticMarking_xSigma`) still assumes L6 `PrimitiveEmbeddable`. T8 and T10 are open.
- **E03, partial.** RP/Faltings/Elliptic/FibreTorusGreen.lean identifies `complexFibreMultiplicativeGreen` with
  exp g_τ, given the data structure `FaltingsEllipticFibreUniformization` (M20d). E01's uniformization half is
  open for the same reason.
- **T1-W, partial.** rr/FaltingsLambdaWordCore.lean and rr/FaltingsLambdaWordMoves.lean are built.
  rr/FaltingsLambdaWordIndependence.lean (`FaltingsLambdaMetric.word_independent`) has **no `.olean`**.
- **N12, missing.** rr/FaltingsIfaceModuliSummed.lean (`FaltingsModuliBoundaryCoefficientsOneSummed`, summed N12 ⇒ d8)
  and rr/FaltingsModuliBoundaryCoefficientsOneContent.lean are built. They restate N12 and do not prove it. The
  content file shows that N12 has no content until the canonical λ-lines are defined.
- **N01 and N04, missing.** RP/DRR/Noether/{Boundary,Comparison,PoweredComparison}.lean and
  RP/Mumford/SemistableBookkeeping.lean now have `.olean`s. Their docstrings exclude global node gluing and the
  Mumford section, so they cover the local model only.
- **H08, H10 and C04, missing.** RP/Faltings/RRToHodgeReverse.lean is now built. Its theorems are on the abstract
  `RRVariation` interface, and its docstring says it is "NOT yet a proof about the actual Arakelov divisor group".
  The §8 convention of rev 5 would call this partial; the weaker status is kept.
- **Z07 and Z21, partial.** The Z07 lattice half and the count with error term are built
  (rr/FaltingsZetaFixedClassLattice.lean, …LatticeCount.lean), under `FaltingsZetaUnitOrbitCount` and
  `FaltingsZetaUnitFundamentalRegion`. For Z21, rr/FaltingsZetaTheorem9Remark.lean proves the number-field
  contrast. The finite-field contrast is a point count only.

**Open Props of the conditional rows.**
- **A02:**
  - `ArakelovPrincipalLogAbsCurrent`. Built reduction: `ArakelovPrincipalLogAbsLocalForm`. The further reduction to
    `ArakelovPrincipalLogAbsLocalFormAtPoints` is in a file without an `.olean`.
  - `ArakelovPrincipalFiniteNormFormula`.
  - The in-support row hypothesis `hS` of `arakelovPrincipal_pair_eq_zero_of_current_normFormula`: `arakelovPrincipalRow … = 0`.
- **A07:** `FrrCanonicalUnitFrameDiscriminant`.
- **G05:**
  - `ArakelovGreenBergmanIdentity` (MBerg).
  - `ArakelovGagaH1UnitFinrank` (GAGA H¹). It reduces to `ArakelovOmegaH0AlgebraicRank`, or alternatively to
    `ArakelovGagaH1UnitSurjective`.
- **R04:** `ActualRRP1NaiveFormula` (R02).
- **N03 (`faltingsNoether_theorem6`):**
  - `hκ`, i.e. κ_ω = (·, ω̂). This is M5ce-close, open via `ArakelovOmegaRelGreenAdmissible`,
    `ArakelovOmegaRelGreenContinuous` and G05's two Props.
  - `M : FaltingsMumfordInput`. This is d4, a hypothesis by decision 5.
  - `hlam1` and `hlam2`, the λ-line degrees (N11, X02, T1-N).
- **N14:**
  - d8 `FaltingsModuliInput`. It reduces to `FaltingsModuliBoundaryCoefficientsOneSummed` (N12) plus the
    λ-degree hypotheses `hdeg1` and `hdeg2`.
  - The N03 inputs above.

**Counts, rev 5 (108 in-scope rows; checked by `ls`/`grep` on HEAD `abf06906a`).**

| status | §2 | §3 | §4 | §5 | §6 | §7 | §8 | total |
|---|---|---|---|---|---|---|---|---|
| built | 3 | 3 | 7 | 3 | 0 | 2 | 2 | **20** |
| conditional | 2 | 2 | 1 | 1 | 2 | 0 | 0 | **8** |
| hypothesis | 0 | 0 | 0 | 0 | 1 | 0 | 0 | **1** |
| Del-proved | 0 | 0 | 0 | 0 | 2 | 0 | 0 | **2** |
| partial | 2 | 8 | 4 | 1 | 1 | 2 | 17 | **35** |
| missing | 0 | 7 | 6 | 14 | 8 | 5 | 2 | **42** |

Rev 4 counts were built 6, partial 20, hypothesis 0, missing 82.

- Rows in progress elsewhere: E04, E05 and E07 (TorusDelta.lean). M5g (`hcore`, `hlog`) still affects A04 and R00.
- The text below is rev 4's and is kept for reference.
- Rows in progress (rev 4): G01 (M3) and A02 (M5b). M5g also affects A04 and R00.
- 33 of the missing rows have a `[src]` file to build and import:
  - rev 3 (15): T1-Θ, T2, R03, R08, H02, H03, H08, H10, C01, C04, C06, N01, N02, N03 and N04;
  - rev 4 (18): E09 (an input only), Z04, Z05, Z06, Z07, Z09, Z10, Z11, Z12, Z13, Z14, Z15, Z16, Z17, Z18, Z19,
    Z20 and Z21.
- Z01 is FLAG (decision 10). Z03 is owned by H (Mordell–Weil is a heights concept).

## 3. Owners and lanes (one owner per concept; file sets are disjoint)

| lane | concepts owned | files owned | name prefix |
|---|---|---|---|
| F | divisors and fibre divisors, values of the pairing, base change, Haar χ, the RR increments, the naive volume, the finite side of the RR corollary | rr/FaltingsRR*.lean except `*PartitionIndependence*` and `*ResidueDuality*`. New files: rr/FaltingsRR{FibreDivisor,HaarChi,BaseChange,NaiveVolume,Effective}*.lean | `actualRR…`, `ArithCoh.Faltings.RR.*` |
| K | the canonical divisor K, adjunction, the different b_E | rr/FaltingsCanonicalCartier*.lean, rr/FaltingsRRResidueDuality*.lean | `frrCanonical…` |
| arch | μ_Ar, the Laplacian, G, admissible metrics, the residue metric, the analysis for Theorem 2, Jensen | Arch/ComplexFibre{Arakelov,Bergman,Green}*.lean; rr/FaltingsRRPartitionIndependence*.lean; rr/FaltingsIface{OmegaMetric,Admissible}.lean; rr/FaltingsArakelov{Admissible,Volume}*.lean | `arakelov…` |
| Λ | the λ metric (Theorem 1 (i)–(iii), uniqueness, word independence, normalization), principal divisors (M5b), RR as in the paper | rr/FaltingsLambda*.lean, rr/FaltingsIfaceLambdaMetric.lean, rr/FaltingsArakelovPrincipal*.lean | `faltingsLambda…`; `arakelovPrincipal…` is reserved to M5b |
| Θ | periods, θ, the Jacobian, Θ = W_{g−1}, spin, the θ-metric, δ(X), Siegel θ | RP/Theta/** | `ArithCoh.Theta.*` |
| H | Hodge index, heights, positivity (§5); rev 4: Mordell–Weil finite generation (Z03) | rr/FaltingsHodge*.lean (Z03 in rr/FaltingsHodgeMordellWeil*.lean); the `[src]` §5 files are built where they are | `faltingsHodge…` |
| E (rev 4) | genus-one modular forms (‖η‖, η transformations, Δ as the weight-12 cusp form, theta-null identities), the explicit torus Green function, ‖dz‖ and δ at g = 1 (including the g = 1 instance of d5), Theorem 7 | RP/Faltings/Elliptic/** (new directory: Modular*.lean in M20a, Torus*.lean in M20b); rr/FaltingsElliptic*.lean (Omega* in M20c; Uniformization*, Noether* in M20d) | `faltingsElliptic…`, `ArithCoh.Faltings.Elliptic.*` |
| Z (rev 4) | the §8 divisor zeta ζ(L,d,s) (never the spectral heat zeta), unit-orbit lattice series, the fixed-class pole, class sums, Theorem 8, densities, Theorem 9, interfaces d8–d9 | the §8 `[src]` files listed in §1 (FC/DivisorZeta*.lean and nine others), built where they are (M21a); RP/Lattice/Poisson.lean (built only if PoissonMulti is insufficient); new rr/FaltingsIfaceZeta.lean and rr/FaltingsZeta{Setup,FixedClass,Cover,Theorem8,Density,Theorem9}*.lean | `faltingsZeta…`; existing `divisorZeta…`, `arithmetic…`, `theorem9…` names in the `[src]` files are kept (re-export rule) |
| N | Noether (N03, N11, N14), moduli (N05–N07, N12), interfaces d1, d4 and d5 | rr/FaltingsNoether*.lean, rr/FaltingsModuli*.lean, rr/FaltingsIface{Pairing,Mumford,Delta}.lean | `faltingsNoether…`, `faltingsModuli…`, `faltingsDelta…`, `mumfordNormDefect` |
| Del (external) | the Mumford isomorphism (all g; a permanent hypothesis for g ≥ 2), semistability, node charts, δ_p, connected fibres, LCI relative duality. Rev 4: N02 at g = 1 and RP/Mumford/WeierstrassDiscriminant.lean feed E09 | their branch; we import | their names, kept stable (`drr_curve`) |
| Jorgenson (external) | `FiniteHolAtlas`, chart chains, `differentialSpace` | RP/Jorgenson/** | theirs |
| Dol (rev 5) | Mittag-Leffler on X_σ, base-point-freeness of the canonical system, analytic RR on X_σ (theta T9 for X_σ) | Arch/ComplexFibreMittagLeffler*.lean, Arch/ComplexFibreAnalyticRR*.lean | `complexFibre…` (arch prefix) |
| PE (external, rev 5) | planar elliptic regularity: `weylLemmaPlane`, `abs_le_of_laplacian_bound`, mollifiers | RP/Analysis/PlanarElliptic/** (foundation worker) | `ArithCoh.PlanarElliptic.*` |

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
- **d5 at g = 1** (rev 4): E writes the g = 1 instance of `FaltingsDeltaSpec` in rr/FaltingsEllipticDelta.lean
  (M20b, after M16). It carries E05. When M8c lands, the equality with D04's instance at g = 1 is proved
  (rule (f)3).
- **d8** `FaltingsZetaSetup` (rr/FaltingsIfaceZeta.lean, Z lane, M21b). It is Z01 as Prop fields over the A01/A04
  objects: `pos : ∀ D effective, 0 ≤ pair L D`; `minus2` (each fibre component C with pair L C = 0 is a ℙ¹ with
  C² = −2); `deg_pos : 0 < deg L`; and `one_le_genus`, a separately named field pending decision 10. No field may
  mention ζ, its abscissa or its pole (rule (f)3).
- **d9** `FaltingsCoverSetup` (same file, Z lane, M21f). It is Z17: φ, m = deg φ, the genus inequality
  g′ − 1 ≥ m(g − 1), and d8 for both L and L′ = φ*L.

## 5. Milestones (ordered; each covers the rows listed)

### Rev 5 (supersedes the rev 4 order; the rev 4 table below is kept for row coverage)

**Done.** Each was checked by `.olean` plus grep on HEAD `abf06906a`.
- M0, M1, M2.
- M3: G01, modulo `ComplexFibreCanonicalBasePointFreeness`.
- M12: A01, X01, R01, R03 and R07 (abstract); rank-one parts of A05 and X03; R04 under R02.
- M13: finite parts of A07 and C02.
- M14: A03, G04, G02; the T2-b kernels.
- M15: H01, H02, H04; H03 under Del connectedness.
- M16: d4, d5, the N03 statement, and the d8 shapes.
- M20a: E02, E06, and the modular half of E01.
- M21b: Z01 as d10, and Z02.
- The build half of M21a: all 52 FC/DivisorZeta*.lean files and 7 other §8 `[src]` files now have `.olean`s.
- Lane Θ:
  - T0–T4;
  - T7, the Abel–Jacobi map (`abelJacobi_contMDiff`);
  - θ inversion for every g;
  - D02's metric and integral;
  - the genus link `complexFibreAnalyticGenus_eq_theta_genus`;
  - T5 reduced to `HarmonicPeriodsExist` (Theta/Surface/HodgeRank.lean).

**Conditional (built from named Props).**
- M4 (G05): its Props are `hbpf`, DiagonalRegularization, BergmanIdentity, FrameChartCompatible and
  GenusComparison.
- M5b (A02): its Prop is `ArakelovPrincipalLocalStructure`.

**Del-proved, import pending.** N05 and N06 are reported proved by the Deligne session. They enter through
`FaltingsModuliKoecherBounded` and `FaltingsModuliUnitConstant`.

**In progress elsewhere (do not restart).**
- M5g: rr/FaltingsRRPartitionIndependenceFull.lean.
- M4's frame–chart Prop: rr/FaltingsArakelovAdmissibleOmegaFrameChart.lean.
- H2-global Stokes: RP/Theta/Surface/Stokes.lean.
- M20b: RP/Faltings/Elliptic/TorusDelta.lean.
- The planar elliptic lane: RP/Analysis/PlanarElliptic/**.
- `ArakelovOmegaGenusComparison`: rr/FaltingsArakelovAdmissibleOmegaGenus.lean (seen while writing rev 5). It is
  reduced to GAGA in degree one for O, and that is its only open step. This is MGAGA's content, so MGAGA stays with
  that worker.
- THETA H1: RP/Theta/Surface/L2Forms.lean (seen while writing rev 5). The rev 5 route does not need H1, so this work
  is now optional. It can serve D4 (collar forms in L²).

**Removed or demoted in rev 5.**
- **Weyl's lemma** (THETA H3, `WeylLemmaPlane`) is no longer a milestone. It is not needed: the rev 5 routes use the
  built weak-∂̄ regularity (§1a row 3). It is also already proved (`weylLemmaPlane`, built), so nothing is lost.
- **The C⁰ / Sobolev estimate** (`ArakelovScalarC0Estimate`) is no longer a milestone. It is not needed as a
  separate result: it becomes a lemma of at most 1k lines inside MJR.
  - The route used is S (§1b): the G02 spectral gap plus the built planar bound `abs_le_of_laplacian_bound`.
  - The heat-kernel route H (Duhamel with the kernel envelope) is the alternative. It becomes available once the
    heat stream is built.
- **Building the 327-file heat stream** (§1a rows 7–9) is off the critical path for §2–§8. No register row needs
  the heat semigroup, the heat trace or the ζ-determinant (decision 9). It is optional and owned by the spectral and
  Jorgenson side.
- **The abstract-atlas T5**, through the AtlasPort Laplacian stack, is demoted. The X_σ route is primary.
- **THETA H1, H2 (global E, E\*) and H4** are replaced by the Dolbeault steps D1–D5 (THETA_PACKAGE_PLAN.md).

**Next milestones: the 8 to start now, in parallel.** Their files are disjoint from each other and from the
in-progress files above.

| # | milestone | lane | closes | after | files owned (new unless noted) | size |
|---|---|---|---|---|---|---|
| 1 | **MJR** Green joint regularity | arch-A | `ArakelovScalarC0Estimate` (internal lemma), `ArakelovGreenJointRegularity`, `ArakelovSmoothingClaim`; hence T2-b | — | rr/FaltingsArakelovVolume{C0Bound,JointRegularityProof,ClaimProof}*.lean | 4–10k |
| 2 | **MDR** diagonal regularization | arch-B | `ArakelovGreenDiagonalRegularization` | MJR. Until MJR lands, JointRegularity is a hypothesis | rr/FaltingsArakelovAdmissibleOmegaRegularity*.lean | 2–5k |
| 3 | **MBerg** Bergman identity | arch-C | `ArakelovGreenBergmanIdentity`; the two-point ∂∂̄ input [A2] of T1-Θ | its Prop already takes the regular part H as data | rr/FaltingsArakelovAdmissibleOmegaBergman*.lean | 3–8k |
| 4 | **MDol** Mittag-Leffler and analytic RR on X_σ | Dol (new; arch prefix) | `ComplexFibreCanonicalBasePointFreeness` (G01, and M4's `hbpf`); theta T9 on X_σ | — | Arch/ComplexFibreMittagLeffler*.lean, Arch/ComplexFibreAnalyticRR*.lean | 4–12k |
| 5 | **MT5D** card κ ≤ genus via Dolbeault | Θ | `HarmonicPeriodsExist` for every marking of X_σ (THETA D2–D5), including H5 = `DeRhamPeriodsExist` | for D4, the global Stokes in Stokes.lean (in progress) | RP/Theta/Surface/{Dolbeault,PoincareDual}*.lean | 5–12k |
| 6 | **M8b-T6** existence of markings (research-scale) | Θ | T6 on X_σ | — | RP/Theta/Surface/MarkingExistence*.lean | 10–30k+ |
| 7 | **M5b-close** | Λ | `ArakelovPrincipalLocalStructure`, so A02 becomes built | — | rr/FaltingsArakelovPrincipalLocal*.lean | 2–6k |
| 8 | **M5f** per-place word independence | Λ | T1-W, T1-iii | — | rr/FaltingsLambda*.lean | 5–20k |
| — | **MGAGA** (already in progress elsewhere; not one of the 8) | K | `ArakelovOmegaGenusComparison` (GAGA in degree one); H⁰ GAGA for ω (input of M5d) | — | rr/FaltingsArakelovAdmissibleOmegaGenus.lean (existing) | 5–15k |

**After these.**
- M4-close assembles G05 once MDR, MBerg, MDol, MGAGA and FrameChart land (≤ 0.3k, in
  rr/FaltingsArakelovAdmissibleOmega.lean).
- The rev 4 milestones follow in their rev 4 order, with these changes: M8b = T6 + T8 + T10 + T11, with T9 coming
  from MDol; M14 is complete once MJR lands; M3 is complete once MDol lands.

**Critical path (rev 5).**
- **Overall:**
  1. M8b-T6 (markings, research) ∥ MT5D;
  2. T8 (Abel and Jacobi inversion, using MDol's RR and the Dolbeault H¹);
  3. T10 (Riemann vanishing, Θ = W_{g−1} + κ, `ThetaPullbackDegree`);
  4. M8c (T1-Θ, which needs MBerg; T1-i, which needs M5f; D03; D04);
  5. M7 (N11 and the printed N03, which need M5ce and M5d);
  6. M9 (N14). It needs M9θ (N08–N10) and Del's N07 and N12. N05 and N06 are done (Del).
- **Analytic chain:** MJR → MDR → MBerg → M4-close (also needing MDol, MGAGA and FrameChart) → M5ce (with M5b-close
  and M5g) → M7.
  - About 15–40k remain here, against 45–115k on the theta chain, so it is near-critical.
  - MBerg also feeds M8c.
  - Neither Weyl's lemma nor a C⁰ estimate is a node on either chain.
- **§5** (M18 → M19, M22) is gated by M5ce and M8c, as in rev 4. M15 is done.
- **§7:** M20b is in progress. M20c needs M12 (done), M5b-close and MDel. M20d stays on the theta path (D01 at
  g = 1).
- **§8:** the build half of M21a is done. Z07's lattice half and Z03 (Mordell–Weil) remain the research items.
  M21c needs M5b-close and M3 (done). Nothing in §8 feeds §2–§7.

### Rev 4 milestone text (kept; read with the rev 5 block above)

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
| M14 admissibility, spectrum, smoothing | arch | A03 (d6), G04, G02, T2-b. **Rev 5: done, except the T2-b Claim, which moves to MJR** | — | 10–30k |
| M5f per-place word independence | Λ | T1-W, T1-iii | — | 5–20k |
| M8a theta T2–T5, inversion, O(Θ) metric | Θ | D01 (analytic half), D02 | Jorgenson hash | 13–33k |
| M15 fibre algebra | H | H01, H02, H03, H04 | A01 (M12), with a typed hypothesis until then | 4–10k |
| M16 Noether interfaces | N | N02 (d4), d5, and the statement of N03 with its inputs as hypotheses | — | 1–3k |
| M9m-probe moduli feasibility (1 week, then commit) | N | N05, N06 | — | ≥40k |
| MDel imports, as Del delivers | Del → us | A06, C01, N01, N04, N02 (g = 0, 1), node geometry for N13 | Del | 1–3k adapters |
| *Rev 4, wave 1: also start now, with files disjoint from the above and from each other* | | | | |
| M20a genus-one modular package | E | E02, E06, E01 (modular half) | — (imports built RP/Theta/Analytic/{GenusOne,ThetaMetric,Inversion,ThetaParseval}) | 12–31k |
| M21a zeta lattice analysis and `[src]` build | Z | Z07 (lattice half), Z08, Z21; build and port the §8 `[src]` files and their Verification audits | — | 20–60k |
| M21b zeta setup | Z | Z01 (d8; FLAG escalated, decision 10), Z02 | A01 (M12), held as a typed hypothesis until then | 3–10k |
| **Wave 2: after M3** | | | | |
| M4 residue admissibility | arch | G05. **Rev 5: conditional and built; it closes through MJR, MDR, MBerg, MDol, MGAGA and FrameChart, then M4-close** | M3, M14 | 30–80k (rev 5: 15–40k remain) |
| *Rev 4, wave 2: each after the milestones named* | | | | |
| M20b torus Green, ‖dz‖ and δ at g = 1 | E | E07, E03 (torus form), E04 (torus form), E05 (d5 at g = 1) | M20a, M16 | 11–27k |
| M20c Theorem 7(a) | E | E08 | M12, M5b, MDel (A06, C01) | 2–5k |
| M21f finite covers | Z | Z17 (d9), Z20 | M12 (A05), M21b | 5–16k |
| **Wave 3** | | | | |
| M8b theta T6–T11 | Θ | D01 (complete), N13 (spin part) | M8a | 45–115k |
| M8c Theorem 1 and δ | Θ + Λ | T1-Θ (Θ), T1-i, T1-ii, T1-U (Λ), D03, D04, D05 (Θ) | M8b, M5f, M3 | 28–83k |
| M5d normalization | Λ | T1-N | M5f, MDel (A06) | 1–3k |
| M5ce RR as in the paper | Λ | R00 and X02. The numeric part needs M4, M5b and M5g. The restatement for admissible L̂ needs M8c and M5d | see left | 1–3k |
| M21c fixed-class zeta on X (rev 4) | Z | Z04, Z05, Z06, and Z07 closing | M21a, M21b, M5b, M3 | 10–27k |
| **Wave 4** | | | | |
| M7 Noether as printed | N | N11, N03 (discharging the M16 hypotheses; Mumford stays a hypothesis) | M5ce, M5d, M8c, MDel | 4–10k |
| M17 Theorem 2 and the RR corollary | arch + F | T2-a, T2, R06, R10 (arch); R08, R09, R05 (F) | M8c, M5ce, M14 | 14–36k |
| M9θ Siegel θ | Θ | N08, N09, N10 | M8c | 10–28k |
| M9m moduli | **Deligne session** | N05, N06, N07, N12. **Rev 5: N05 and N06 are Del-proved (reported); N07 and N12 remain** | probe, M8b, MDel | 60–120k |
| M18 heights and Theorem 5 | H + Θ | H05, H06 (Θ), H07, H08, H09, H10, H11, H12, C03, C04, C05, C06 | M5ce, M8c, M15, M17, d7 | 61–177k |
| M20d Theorem 7(b) and the elliptic identifications (rev 4) | E | E01 (uniformization half), E09; closes E03, E04 and E05 (decision 11) | M20b, M8b (D01 at g = 1), M3, M5ce (X02), M5d (T1-N), MDel (N02 at g = 1, N04, A06, and a build of RP/Mumford/WeierstrassDiscriminant.lean) | 10–26k |
| **Wave 5** | | | | |
| M9 archimedean identification | N | N14 | M7, M9θ, M9m | 5–15k |
| M19 Mordell remark | H | C07 | M18, M7 | ≥50k |
| M22 Mordell–Weil (rev 4) | H | Z03 | M18 (H05, H07, H08, H11, H12) | ≥40k |
| **Wave 6 (rev 4)** | | | | |
| M21d class sum and Theorem 8 | Z | Z09, Z10, Z11, Z12, Z13 | M21c, M22, M18 (H08, H09, C02, C03), M15 (H02), M12 (A05, X03) | 8–22k |
| **Wave 7 (rev 4)** | | | | |
| M21e densities and Theorem 9 | Z | Z14, Z15, Z16, Z18, Z19 | M21d, M21f, M17 (R08) | 13–37k |

**Coverage.** Every one of the 108 rows appears above, either as done or in exactly one milestone. C02 has its
finite part in M13 and closes with R00 (M5ce). N13 is split between the theta spin part (M8b) and the node geometry
(MDel). Rev 4 splits:
- E01: modular half in M20a, uniformization half in M20d.
- E03, E04 and E05: proved in torus form in M20b, closed by their identification theorems in M20d (decision 11).
- Z07: lattice half in M21a, closed in M21c.

All other E and Z rows sit in exactly one of M20a–M20d, M21a–M21f or M22.

**Critical path (rev 4; superseded by the rev 5 block above).**
- **Overall:** M8a → M8b → M8c → M7 → M9, i.e. theta, then Theorem 1(i) and δ(X), then the printed Theorem 6, then
  N14.
- **N14 also waits on the moduli chain** M9m (N05 → N06 → N07 → N12). This chain has no foundation in the tree, so
  its probe runs in wave 1.
- **The analytic chain** M3 → M4 → M5ce is near-critical. It merges at M7.
- **Printed Theorem 6 (N03) also needs T1-i.** Theorem 6 says δ_v is an invariant of X_v, and the per-place norm is
  canonical only after T1-i. So theta lies on N03's path as well.
- **§5** (M15 → M18 → M19) does not feed N03. It is in scope, gated by M5ce and M8c.
- **§7 (rev 4)** does not feed N03 and is not fed by it.
  - The analytic part M20a → M20b can run from today. It needs only the built theta files, Mathlib and d5.
  - Theorem 7 waits on the shared trunk: M20d needs M8b (Abel–Jacobi at g = 1), M5ce, M5d and Del's N02 at g = 1.
    So its critical path is the theta path M8a → M8b → M20d.
  - E08 (M20c) needs only M12, M5b and MDel.
- **§8 (rev 4)** has its longest chain through §5: M18 → M22 (Mordell–Weil) → M21d (Theorem 8) → M21e (Theorem 9).
  - Z03 (Mordell–Weil) and Z07 (the unit-reduced higher-rank pole) are the two research-scale items. Z07's lattice
    half starts now (M21a).
  - Nothing in §8 feeds §2–§7.

**Totals.** About 0.49–1.15M new lines: rev 3's 0.35–0.85M, plus §7 at 35–89k and §8 at about 100–212k (Z03
alone is ≥40k). The research-scale items are T6 (markings), N05–N07 and N12, H05, H12, C07, and in rev 4 Z03 and
Z07. For comparison, the closure of the current RR is 280k lines.

## 6. Out of scope

Nothing since rev 4. Rev 3 listed §7 (E01–E09) and §8 (Z01–Z21) here as out of scope. They are now register rows
in §2 (subsections §7 and §8) with milestones M20a–M20d, M21a–M21f and M22. Faltings' separate paper *Arakelov
geometry on degenerating curves* is not in scope.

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
- **§7 and §8 (rev 4).** Rev 2 and rev 3 only listed them; all 30 rows are now in scope. Rev 4 also corrects
  S8-D's genus hypothesis to p.423's g′ − 1 ≥ m(g − 1), and flags p.417's φ_{n,m} exponent (E06) and p.420's
  "r > 0 ⇒ g > 1" (Z01).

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
- Rev 4 prefixes:
  - E lane: `faltingsElliptic…` and `ArithCoh.Faltings.Elliptic.*`.
  - Z lane: `faltingsZeta…`. The names already in the §8 `[src]` files are kept unchanged when they are built.
  - A grep on 2026-10-31 found neither prefix in use.
- No Z declaration may reuse a name, or a name stem, from the spectral-zeta files Arch/*Zeta*.lean (decision 9).
