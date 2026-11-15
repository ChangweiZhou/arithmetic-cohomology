# Mumford branch status

Full Deligne paper ACTIVE. Latest checked WHOLE actual negative CrossEffect
cube five-model square,EVERY vector,canonical L/unit/negative factor fixed:
`verification/codex-deligne-cross-effect-cube-model-coherence-20261030/receipt.json`.
Full graded/iteration/cover/base-change/L-unit-model/arbitrary-line coherence,
Ic²/9.8/9.9,independent Mumford12,derivedRΓ/Serre and SAME-map metrics OPEN.


Full Deligne paper ACTIVE. Latest checked actual CrossEffect cube carrier
attachment/native-Hom square/pure normalization:
`verification/codex-deligne-actual-cross-effect-cube-20261030/receipt.json`.
Whole cube model/graded/cover-base-change coherence,Ic²/9.8/9.9,independent
Mumford12,derivedRΓ/Serre and exact-map metrics remain OPEN. Current numbered
obligations are in `docs/DELIGNE_NUMBERED_PAPER_LEDGER.md`.


Updated 2026-10-28 for `codex/mumford-branch` (newest entry first; the 2026-10-12 snapshot below is unchanged). Reviewed source snapshot:
[`e1f60e2f`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/e1f60e2fdc3fb9a2dc5c557792760e54d27316d8).
This page is the branch's current navigation and proof-boundary summary;
dated reports remain historical evidence.

## Faltings talk §3, M4b (2026-11-15): both Arakelov estimates proved; the disk bound is unconditional

Receipt: `verification/faltings-talk-M4b-2026-11-15/RECEIPT.txt`. Modules:
`RequestProject/FaltingsTalk/{DiskJacobian,DiskBergmanPoint,DiskBergmanRadial,DiskChartForm,DiskChartMeasure,DiskBergmanStep,DiskBergmanProof}.lean`.

- `diskBergmanBound : DiskBergmanBound P hbpf` (talk §3, Fourier/Bergman step), unconditional.
- Reusable layer: `lintegral_image_holomorphic` (holomorphic change of variables) and
  `diskTransport` (repo partition chart integrals = Lebesgue integrals in an embedded-disk coordinate);
  `diskForm` (holomorphic forms in the disk coordinate); `bergman_pointwise`; `canonDensity_real_univ`.
- `diskGreenRotationBound : DiskGreenRotationBound P A hConnected` for every smooth density `A`
  (`DiskRadialProfile`, `DiskChartSmooth`, `DiskGreenTest`, `DiskGreenSign`, `DiskRotationProof`):
  weak Green identity + Dirichlet positivity tested on the smooth `g_μ(x,·) − τ(z)`, `τ` a smooth
  subharmonic radial profile; no Green symmetry or singular arc-measure energy is used.
- Unconditional: `embeddedDisk_logNorm_ge'` (`log‖dz‖_Ar(x) ≥ ½log(g/(g+2)) + (1/g)log(2/(g+2))`)
  and `embeddedDisk_logNorm_gt_talk'` (`> −2(1+log g)/g`). Only `MaximalEmbeddedDiskExists` remains
  a named Prop in M4.

## Faltings (2021) graph layer, G3 (2026-11-15): Theorem 7 algebra and the p.83 examples

Receipt: `verification/faltings2021-G3-2026-11-15/RECEIPT.txt`. Modules:
`RequestProject/Faltings/Degenerating/Graph/{Theorem7,Continuity,ContinuityRHS,Examples}.lean`.

- p.82 second display = Theorem 7's graph part (proved); the first display's `2Σ(2-w_e)s_e`
  exceeds it by `Σ(2-w_e)s_e`. Lower bound of p.83 under `K ≥ 0`. Degree-1 homogeneity and
  continuity on `s > 0`.
- Separating example: `g_Γ(A₁,A₂) = +s g₁g₂/g²` (paper prints `-`), `c = s g₁g₂/g²`,
  `g(K,K) = -s(g₁-g₂)²/g²`, `rhs7 = 4sg₁g₂/g`. Loop example: `rhs7 = (4g-1)s/(3g)`.
- Legacy `Degenerating/{Setup,GraphGreen,DeltaAsymptotics_Defs,DefectBridge,MetricDefectBridge_*}`
  rebased on the constructed graph objects: no free `w_e`, `μ₀`, Green function or principal part.
  `Theorem7Data`/`LogLogDominated` remain the only (analytic) hypotheses.

## Faltings (2021) graph layer, G2 (2026-11-15): Lemma 6 and midpoints

Receipt: `verification/faltings2021-G2-2026-11-15/RECEIPT.txt`. Modules:
`RequestProject/Faltings/Degenerating/Graph/{Resistance,Lemma6,TwoVertex,Subdivision,SubdivisionGreen,SubdivisionWeights}.lean`.

- Lemma 6: `c(Γ) ≥ 0` and `g_Γ(K,A) = -g_Γ(A,A) - c(Γ)` proved with no extra hypothesis (via
  `Δ[g(v,v)] = K - (2g-2)μ′`). `g_Γ(K,K) ≥ -c(Γ)(2g-2)²/(2g-1)` proved under `K(v) ≥ 0`, and
  FALSE without it (genus-0 leaf counterexample).
- p.83 `g(A_e-B_e,A_e-B_e) = -s_e(1-w_e)`; p.82 midpoint identity; edge subdivision
  (half-edges have weight `w_e/2`, genus unchanged, `g'(M,M) = ½(g(A,A)+g(B,B)) - s_e w_e/4`).

## Faltings (2021) graph layer, G1 (2026-11-15): Lemma 2, Corollary 3, w_e, μ′, g_Γ

Receipt: `verification/faltings2021-G1-2026-11-15/RECEIPT.txt`. Modules:
`RequestProject/Faltings/Degenerating/Graph/{Basic,Projection,Weights,Rank,Green,MinPrinciple,Measure,Cor3,Cor3Remark}.lean`.

- Arbitrary finite connected graph (loops, multi-edges), genera `g_v`, lengths `s_e > 0`.
- Proved: Lemma 2 (`|(P_s x)_a| ≤ 2Σ|x_e|`), Corollary 3 and both readings of its Remark,
  `w_e := (P_s 1_e)_e` with Foster `Σ w_e = rank X`, `0 ≤ w_e ≤ 1`, `w_e = 0 ↔ bridge`,
  degree-0 homogeneity, the paper's dual-norm form; `μ′` is a probability measure; `g_Γ`
  symmetric, degree-1 homogeneous, minimum principle, `g(A,A) ≤ 0`, Thomson characterization.
- Fixed: deleted sign-flipped unused `Lemma6Data`; `s_e = -log|t_e|` doc; separating-node
  `greenKK` value.

## Faltings talk §5, M6 (2026-11-15): Frey's modular degree conjecture (Prop, NOT proved)

Receipt: `verification/faltings-talk-M6-2026-11-15/RECEIPT.txt`.

- `FreyModularDegreeConjecture m`: `deg ≤ C_ε N^{2+ε}`, for an abstract assignment `m` of
  conductor (with `N ∣ Δ`) and degree to integral Weierstrass models. Mathlib has no conductor and
  no modularity.
- The predicate is not constant: `frey_of_deg_one` and `not_frey_example`.
- B1–B3 and R1–R3 are documented only. No bridge implication is stated, because it would only
  restate the conjecture.

## Faltings talk §4, M5 (2026-11-15): X₀(N) at prime N ≡ 1 mod 12, conditional package

Receipt: `verification/faltings-talk-M5-2026-11-15/RECEIPT.txt`.

- `X0NArakelovModel Nrm N` is a typed package on an actual `FaltingsModuliSurface ℚ`. Its
  fields: the Deligne–Rapoport fibre at `N` (`C₀ + C_∞`, crossing `ssCount·log N`), irreducible
  fibres off `N`, how the cusps meet the fibre, the Ogg divisor of `Δ(Nz)/Δ(z)`, and
  Atkin–Lehner `(0,ω̂) = (∞,ω̂)`.
- Proved: `12·ssCount = N−1` (consistency), and `s(0−∞)+C₀ ⟂` every vertical prime. Also proved:
  **Manin–Drinfeld**, derived rather than assumed. Then `(D',D') = 0` via the repo's Theorem 4(c),
  which gives `(0−∞)² = −12 log N/(N−1)` and
  `(0,∞) = ((0,0)+(∞,∞))/2 + 6 log N/(N−1) = −(∞,ω̂) + 6 log N/(N−1)`.
- Cited Prop: `AbbesUllmoOmegaSqAsymptotic` (Abbes–Ullmo / Michel–Ullmo, from memory, verify).
  It is not attributed to the talk.

## Faltings talk §3, M4 (2026-11-15): embedded-disk lower bound for log‖dz‖_Ar

Receipt: `verification/faltings-talk-M4-2026-11-15/RECEIPT.txt`.

- `EmbeddedUnitDisk x`: an actual chart of `X_σ` onto `{|z|<1}` with `z(x)=0`, holomorphic
  both ways against every frame chart. Disks exist (`exists_embeddedUnitDisk`).
- `diskLogNorm` is the Arakelov log norm of the disk's `dz`. `diskResidue_tendsto` proves
  `|z(q)|/G_A(x,q) → exp(diskLogNorm)`.
- Exact bound in repo conventions: `log‖dz‖_Ar(x) ≥ ½log(g/(g+2)) + (1/g)log(2/(g+2))`
  (`embeddedDisk_logNorm_ge`). It is strictly stronger than the talk's `−2(1+log g)/g`
  (`embeddedDisk_logNorm_gt_talk`).
- CONDITIONAL on two named Props: `DiskGreenRotationBound` (Riesz formula plus energy
  positivity of the arc measure) and `DiskBergmanBound` (Fourier/Bergman step). The
  optimization in `r` is proved. `MaximalEmbeddedDiskExists` is a named Prop; uniqueness is
  not stated (only the nested case is clear).

## Faltings talk §2, M3 (2026-11-15): ω² is MAXIMAL at the Arakelov density

Receipt: `verification/faltings-talk-M3-2026-11-15/RECEIPT.txt`.

- New: `twistPair`, the Gillet–Soulé extension of the repo pairing `actualRRIntersection` by
  smooth archimedean metric twists. It reduces to the repo pairing with no twist and to its
  fibre rule on constant twists.
- `ω_ν² := twistPair K̂ K̂ f f`. `omegaTwist_metric` shows the twist `f` is the residue metric of `ν`.
- `omegaSq_change`: `ω_ν² − ω̂² = −4g Σ_w ε_w E_w`, where `E_w = (2/π)‖∂̄φ_w‖² ≥ 0`.
- `omegaSq_le`: this is a MAXIMUM.
- `omegaSq_eq_iff`: equality holds iff `ν = μ_can` at every place.
- First variation `8g Σ ε_w ∫ψ(μ_can − ν)`: `omegaSq_hasDerivAt`. It vanishes in every direction
  only at `μ_can` (`firstVariation_eq_zero_iff`). The needed families exist (`omegaSq_hasDerivAt_exists`).
- No named Prop. The hypotheses are `g(X_w) > 0` and `X_w` nonempty.

## Faltings talk §2, M2 (2026-11-15): curvature of ω for a general density

Receipt: `verification/faltings-talk-M2-2026-11-15/RECEIPT.txt`.

- `omegaResidue_curvature` (unconditional, d6 framed weak form, analytic genus):
  `c₁(ω, ‖·‖_{A'}) = 2g·μ_can − 2·μ_{A'}/V'` for every area density `A'`.
- `densityPoisson_exists`: the talk's `φ` exists for any two densities, so M1 is non-vacuous.

## Faltings talk §2, M1 (2026-11-15): change of density for the Green function and ω

New folder `RequestProject/FaltingsTalk/` (receipt `verification/faltings-talk-M1-2026-11-15/RECEIPT.txt`).
For any two area densities `A, A'` on one complex fibre, and `φ` solving the talk's
`∂∂̄φ/(πi) = ν − μ` (`DensityPoisson`), all of the following are proved with no new hypothesis.

- The talk's `g_μ` is the repo's `Re u_A = −log G_A`.
- `normalizedLogPotential_change`: `g_ν = g_μ − φ(x) − φ(y) + ∫φ(μ+ν)`, including at the pole.
- The ω residue metric: `‖·‖_ν = ‖·‖_μ · e^{−2φ + c}`.
- The repo's point-pair intersection `actualRRPrimeGreenIntersection` changes by `−(φ(x)+φ(y)) + c` per pair.
- Degree-0 archimedean self-intersections are unchanged.
- The talk's rule as written (`+φ(x)+φ(y) − ∫φμ`) forces `ν = μ`: `talkGreenRule_forces_equal_density`.
- Read for `log G` with `∫φν = 0`, the talk's rule holds.

## Merge 2026-11-14: jorgenson/branch (7d496ee33) merged into this branch

This branch now also carries Jorgenson's tree (`RequestProject/Jorgenson/**`, `docs/Jorgenson/**`,
their `Verification/*Audit.lean` and receipts). Receipt: `verification/merge-jorgenson-2026-11-14/RECEIPT.txt`.

- Conflicts (10): the shared algebraic files keep ours, including the `*Core` split; every name in
  their versions is already available in ours. `AuditTheta7` and `README.md` keep ours, which is a superset of theirs.
  This page is the union: their page follows below as "# Jorgenson branch status".
- All 54 vendored files are byte-identical. The lakefile is unchanged.
- The 24 consumer patches are now real modules (`Archimedean/{XSigma,}AnalyticPaperJ*`,
  `Theta/SpinRefine/*`), and `docs/consumer_patches/jorgenson/` was removed.
- One import fix: `Theta/Surface/ChordOpen` now imports `Mathlib.Logic.Equiv.Bool`.
- Checklist (a) `J_eq_refined_surfacePaperJ` and (b) `spinCocycle_spinAtlasOfSpinData` are proved in
  `Verification/JorgensonMergeChecklistAudit.lean`. Items (c) and (d) remain on Jorgenson's side.
- Built, with standard axioms only: our 3 finals, the 6 FRR finals, and Jorgenson's
  `jorgenson_theorem_3_13_M0v13` (cited hypothesis: `CitedDeligne`). `lake build FaltingsRR` passes.

## Merge 2026-11-13: Faltings-RR (gifted-allen aba26801d) and codex/faltings (339be6407) merged into this branch

This branch now carries Deligne/DRR, Mumford and Faltings–RR. The `rr/` tree (lake lib `FaltingsRR`) is byte-identical to
gifted-allen `aba26801d`, plus F's 5 unbuilt rr files. Receipt: `verification/merge-faltings-2026-11-13/RECEIPT.txt`.

- Built with standard axioms [propext, Classical.choice, Quot.sound]:
  - `drr_curve`, `A06.T3.h1OmegaDualTarget_of_relativeDuality`, `A06.arakelovAlgebraicSerreDualityRank_proof`;
  - FRR's `frrZ_hdual`, `faltingsElliptic_theorem7b_complete`, `faltingsRRCorollary_closed`,
    `faltingsHodge_theorem4d_index`, `faltingsTheorem5a_repaired`, `faltingsNoether_theorem6_serre_of_boundaryCoefficientsOne`.
- `lakefile.toml`: FaltingsRR roots = G's roots + 453 rr modules that are imported inside the build closure. Lake only resolves
  roots of a roots-only lib, so without these a clean build fails; this was pre-existing on G.
- Ownership changes:
  - `SheafCoh.rres`/`rres_apply` are now owned by `rr/FaltingsRRSectionRestrictionCompatibility`;
    `BaseLinear/CechLinearCore` imports it.
  - 20 other duplicate definers were reduced to one owner (the receipt lists them).
- Shared PNSerreDuality/FullCechCohomology facades import rr "compatibility" owners (G's de-dup); RequestProject depends on
  the FaltingsRR lib there.
- Do not add umbrella `import Mathlib` to shared infra in the FRR closure: it breaks
  `rr/FaltingsOriginalPositiveTensorLifts` (instance-head-sensitive conversion).

## Claude worker wF1, 2026-10-31: Z15W, (R3) steps 3–5 cores + chart-model adapter (row Z15 `hdual`)

Proved (standard axioms; receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_Z15W_R3_chart.txt`, audit
`Verification/DeligneZ15R3ChartAudit.lean`, 13 declarations), Mathlib + our tree only:
`ZR3ChartBase.lean` (`frrR3ChartAdd/_smul/_res`, `frrR3ChartLin : Γ(F,W) ≃ₗ[R] L_W(φ)`, **`frrR3ChartGen : K ⊗_R Γ(F,W) ≃ₗ[K] K·L_W(φ)`**,
`_tmul`, **`_natural`**), `ZR3Fibres.lean` (quasicoherence on affine opens, `Spec φ` sections algebra, `baseSec = appLE`),
`ZR3ChartInter.lean` (**`V₀ ⊓ V₁` affine**, `Wᵢ = X_σ ×_X Vᵢ`). FRR-side adapters (`docs/consumer_patches/FaltingsZetaR3{Rectangle,
Fibres,Geom,Model}.lean`) type-check against a mock carrying FRR's signatures verbatim (bodies of `tensorModuleEquiv`,
`_tmul`, `_restrict_curve`, `baseLinearSectionRestriction(_apply)`, `affineSectionRestrictionAlgHom` sorried in the scratch
mock only); NOT compiled against FRR (coordinator: no closure build). Our copies of FRR's compiled hdual adapters mirrored
from gifted-allen ff2042f6a. Remaining: the 10-line instantiation `FrrZChartModel` from `frrR3ChartSections` (see
docs/FALTINGS_FRR_ROWS.md § wF1 handoff session 17).

## Claude worker wF1, 2026-10-31: Z15V, (R4) composed: places of the charts (G2), κ, `I₀ᵛ ∩ x⁻²I₁ᵛ` by orders (row Z15 `hdual`)

Proved (standard axioms; receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_Z15V_chart_dual.txt`, audit
`Verification/DeligneZ15ChartDualAudit.lean`), `Deligne/FRR/{ZKAffinePlaces,ZKAffinePlacesEquiv,ZKChartPlacesK,ZKChartKappa,ZKChartLatticeK,
ZKChartKappaK,ZKChartDualK}.lean` (+ `ZKChartDedekind` restated; Mathlib + our tree): **`frrZ_stalk_isLocalization`** (`O_{X,q} = A_{A∩𝔪_q}`
for `q` horizontal in an affine `W`), **`frrZChartPlaceEquiv`** (`{q ∈ W horizontal, dim O_{X,q} = 1} ≃ HeightOneSpectrum A`),
**`frrZChartPlace_ord`** (a presentation `z = wϖᵏ` in `O_{X,q}` has `zdOrd (π q) z = k`), `frrZKPlaceEquiv0/1`, **`frrZKA0/A1_isDedekindDomain`**,
**`frrZKKappa`** (`κ : RR.Prime C →₀ ℤ`, independent of `d`), **`frrZK_lattice_fractionalIdeal`**, **`frrZK_chart0_dual`/`frrZK_chart1_dual`**,
**`frrZK_dual_places_iff`** (`z ∈ I₀(d)ᵛ ∩ x⁻²I₁(d)ᵛ ↔ (κ − d) + div z ≥ 0` at all horizontal primes). FRR's order facts enter as named
hypotheses (`hdmem`, `hdnormal`, `hc0/hch/hcv`, `hpres`, `hdvr`, `hDφ`), each an existing FRR/adapter lemma; adapter
`docs/consumer_patches/FaltingsZetaDualOrdersK.lean` (uncompiled) instantiates them and states `frrZ_hD0`; `FaltingsZetaH1ChartSections.lean`
(uncompiled) does (R3) steps 1, 2, 6 (`frrZ_hdual_of_chartSections`). `hdual` still needs the chart model `FrrZChartModel` ((R3) steps 3–5).

## Claude worker wF1, 2026-10-31: Z15U, chart places and the geometric inputs G0, G1, G3, G4 and (R3) step 2 (row Z15 `hdual`)

Proved (standard axioms; receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_Z15U_chart_places.txt`, audit
`Verification/DeligneZ15ChartPlacesAudit.lean`), `Deligne/FRR/{ZKChartCover,ZKChartDedekind,ZKPlaceDVR,ZKChartOrders,ZKChartNormal}.lean`
(Mathlib + A06 + our tree, no FRR closure): **`frrZK_complexH1Equiv`** ((R3) step 2: `HR(X_σ, complexLine L, 1) ≃ₗ[ℂ] coker(cech2 r₀ r₁)` for
any `ChartSections` model on `Wᵢ = complexFibreToGeneric⁻¹ Uᵢ`, affine; `complexLine L` quasicoherent), **`frrZK_horizontal_mem_chart`**
((G4)), **`zd_chart_isDedekindDomain`**, `zd_chart0/1_isDedekindDomain`, **`zd_chart0_places`/`zd_chart1_places`** ((G0): the per-chart
`K[X]`-algebra structures are local; output `∃ κᵢ` finitely supported with the `e₀`/`e₁` of `zd_dual_places_iff`), **`zd_ord_nonneg_iff`**
(`B_v = {ord_v ≥ 0}`), **`zd_ord_eq_of_dvr`** ((G2) algebra: a DVR `O ⊆ F` with `O ∖ 0 = {ord_v ≥ 0}` has order `zdOrd v`),
**`frrZ_mem_ratOn_iff_ord`**, **`frrZ_mem_span_ratOn_iff_ord`** ((G1): `f ∈ K·L_W(φ) ↔ D + div f ≥ 0` at the horizontal points of `W`, from
FRR's stalk/normality/local-equation facts as hypotheses), **`frrZ_chart_isIntegrallyClosed`** (`K·germ Γ(W)` normal), **`zdFracOf`** ((G3)).
`hdual` still open: (G2) geometric (`Uᵢ ≃ HeightOneSpectrum Aᵢ`, `O_{X,q} = (Aᵢ)_{π q}`), the FRR-surface adapter, (R3) steps 1, 3–5;
docs/FALTINGS_FRR_ROWS.md § wF1 handoff (session 16).
## Claude worker wF3, 2026-10-31: § Lambda, `λ(RΓ(ω̂)) = det H⁰` and `H¹(X, ω^{⊗2}) = 0` (rows N11 / X02)

Proved (standard axioms; receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_LAM_lambda_detH0.txt`, audit
`Verification/DeligneLambdaAudit.lean`), in `Deligne/FRR/{LambdaDetAlgebra,LambdaLine,LambdaH1Omega,LambdaH1OmegaSq}.lean`
(these import A06 and do not edit it):
- **`frrLambdaH1OmegaEquiv`**: `H¹(X, ω) ≅ 𝓞_K` via the trace, from the named input `RelativeDualityTrace` and
  A06's rank one.
- **`frrLambda_omega_lattice`**: FRR's λ-lattice of `L ≅ ω` is `𝔡(H⁰)·(det_{b₁}(1⊗g))⁻¹`.
- **`frrLambda_line_eq_reframe`**: the line is the det-H⁰ line, reframed.
- **`frrLambda_h1_subsingleton`** and **`frrLambda_omegaSq_lattice`**: `H¹(X, F) = 0` and λ-lattice = `𝔡(H⁰)`.
  These come from the new named classical inputs `FrrLambdaTopBaseChange` and `FrrLambdaFibreH1Vanishing`, since
  `RelativeDualityTrace` does not imply `H¹(ω^{⊗2}) = 0`.

Item 1 also needs the premise `hCF` (`H¹(X,𝒪)` torsion-free). That premise belongs to `RelativeDualityTrace` itself
and is OPEN. FRR-name adapter (uncompiled): `docs/consumer_patches/FaltingsLambdaOmegaDetH0.lean`. Details are in
docs/FALTINGS_FRR_ROWS.md § Lambda.

## Claude worker wF1, 2026-10-31: Z15T, base change of the two-chart cokernel (row Z15 `hdual`, (R3) step 6)

Proved (standard axioms; receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_Z15T_coker_base_change.txt`, audit
`Verification/DeligneZ15CokerBaseChangeAudit.lean`), `Deligne/FRR/ZKCokerBaseChange.lean`: **`zd_finrank_coker_baseChange`**
(dim_L (L⊗N)/im(L⊗f) = dim_K N/im f), `zdCokerBaseChangeEquiv`, **`zd_finrank_coker_congr`**, **`zd_finrank_coker_cech2`**,
**`zd_range_cech2_incl`**. Adapter `FaltingsZetaDualLatticeK.lean` (uncompiled): `frrZI0_le_I01`, `frrZI1_le_I01`,
**`frrZ_h1_lattice_baseChange`**. `hdual` still open: exact list in docs/FALTINGS_FRR_ROWS.md § wF1 handoff (session 15).

## Claude worker wF1, 2026-10-31: Z15S, the dual lattice by orders and the divisor κ (row Z15 `hdual`, (R4) algebra)

Proved (standard axioms; receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_Z15S_dual_orders.txt`, audit
`Verification/DeligneZ15DualOrdersAudit.lean`), `Deligne/FRR/{ZKCountMem,ZKDualCount,ZKDualOrders}.lean` (Mathlib + Z15R only):
**`zd_mem_iff_count`** (z ∈ J ↔ count_v J ≤ ord_v z for all v, Dedekind), `zdDivIdeal`, **`zd_mem_zdDivIdeal_iff`**,
**`zd_isIntegrallyClosed_of_iInf`** (B = ⋂ integrally closed O_q), **`zd_isIntegralClosure`**, **`zd_isDedekindDomain`** (chart ring
finite over K[x] and normal ⇒ integral closure ⇒ Dedekind), `zd_trDual0_coe`/`zd_trDual1_mem` (zdTrDual0/1 = Mathlib traceDual over
K[x], resp. x⁻²·traceDual over K[y]), **`zd_trDual0_mem_iff`/`zd_trDual1_mem_iff`** (Iᵛ = Bᵛ·I⁻¹ by counts, `dual_eq_mul_inv`),
`zd_count_of_places`, **`zd_trDual0_places`/`zd_trDual1_places`** (along a bijection U ≃ HeightOneSpectrum B), **`zdKappa`**
(κ : Q →₀ ℤ, chart exponents of B₀ᵛ and x⁻²B₁ᵛ, min on the overlap, 0 off the charts), **`zd_dual_places_iff`**
(z ∈ I₀ᵛ ∩ x⁻²I₁ᵛ ↔ 0 ≤ (κ − d) + ord z at every horizontal place). FRR shape check: `frrZetaFacts_of_dual` takes any κ;
deg κ = 2g − 2 is NOT needed. Remaining geometric inputs (G0)–(G4): docs/FALTINGS_FRR_ROWS.md § wF1 handoff (session 15).
## Claude worker wF2, 2026-10-31: R08 / X01, the covolume of the H⁰ lattice (`FaltingsR08LevelCore.covolume_eq`)

Proved (standard axioms; receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_R08_covolume_chi.txt`, audit
`Verification/DeligneR08Audit.lean`), `Deligne/FRR/R08{Jacobian,PiCovolume,SteinitzFrame,DetIdeal,Covolume,Coordinates,HaarChi,RealPlace}.lean`:
**`frrR08_covolume_eq_absNorm_detIdeal`** (`covol(M ⊂ (K⊗ℝ)^r, 2^{r₂r}vol) = N(det M)·√|d_K|^r` for every finitely generated
full `M ⊂ K^r`; Steinitz frame from FRR3C, `|det_ℝ F| = |N(det F)|`), **`frrR08HaarChiExpr_eq_detDegree`** (FRR's
`originalPointNormHaarChi`, `H¹` torsion: `χ' = deĝ(det H⁰) + log #H⁰_tors − log #H¹`), **`frrR08_covolume_eq_exp_haarChiExpr`**
(`covol(H⁰) = #H⁰_tors·exp(−χ' − log #H¹ + rk·log covol O_K)`), **`frrR08_not_isZLattice_euclidean_of_isReal`** (real place, `rk > 0`:
H⁰ is never a full lattice in FRR's `InfinitePlace K → ℂ^rk`). Adapter `docs/consumer_patches/FaltingsR08CovolumeChi.lean` (uncompiled,
mock-checked `Verification/DeligneR08AdapterMock.lean`): `R08.frrR08_greenHaarChi_eq_detDegree`, `R08.frrR08_covolume_eq_exp_greenHaarChi`
on FRR's actual `actualRRGreenHaarChi (n • D)`. OPEN (rows doc § R08): `covolume_eq` in the `FaltingsT2VolumeData` coordinates
(totally complex `K`, X02/T1-N metric identification, frame change), and `H⁰` torsion free.

## Claude worker wF1, 2026-10-31: Z15R, basis-free forms of the comparisons hD1, hD0 (row Z15 `hdual`, (R3)(a), (R4)(a))

Proved (standard axioms; receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_Z15R_lattice_coh.txt`, audit
`Verification/DeligneZ15LatticeCohAudit.lean`), `Deligne/FRR/{ZKLatticeH1,ZKLatticeH0}.lean`: **`frrZK_lat01_eq`** (Σ K[x^±]b0 =
K·Γ(V0 ⊓ V1, O(D))), **`frrZK_h1_finrank_eq`** (lattice H¹ = dim I01/(I0 + I1)), `zd_ker_cech_equiv`, `zdTrDual0/1`,
**`zd_h0_dual_finrank`** (dual lattice H⁰ = dim I0ᵛ ∩ x⁻²I1ᵛ, trace duals). Adapter `FaltingsZetaDualLatticeK.lean`:
**`frrZ_hdual_of_lattice_comparisons`** (hypotheses now basis-free: (R3) faltingsZetaH1 d = dim_K I01/(I0+I1), (R4)
faltingsZetaH0 (κ − d) = dim_K I0ᵛ ∩ x⁻²I1ᵛ). Exact remaining steps: docs/FALTINGS_FRR_ROWS.md § Z15 session 14 handoff.

## Claude worker wF1, 2026-10-31: Z15Q, the chart lattices I0, I1 of O(D) and hglue (row Z15 `hdual`, input (R2))

Proved (standard axioms; receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_Z15Q_lattice_chart.txt`, audit
`Verification/DeligneZ15LatticeChartAudit.lean`), `Deligne/FRR/{ZChartSectionsOn,ZRatOnBasicOpen,ZKLatticeFG,ZKLatticeChart,ZKLatticeGlue,
ZKTranscendental}.lean`: **`frrZChartRatOnEquiv`** (Γ(W, chartModule V g) ≃+ L_W(φ) for any open W ∋ η), **`frrZRatOn_basicOpen_iff`**
(L_{D(x0)}(φ) = ⋃ x0⁻ⁿ L_W(φ), W affine), **`frrZRatOn_exists_ne_zero`**, **`frrZK_lattice_fg`**, **`frrZK_lattice_span_top`**,
**`frrZK_lattice0`/`frrZK_lattice1`** (I_i = K·Γ(V_i, O(D)) = zdLat a_i over K[x], K[y], spanning K(X) over K(x)), **`frrZK_hglue`**,
**`frrZK_exists_transcendental_of_stalk`**. Uncompiled FRR-name adapter `docs/consumer_patches/FaltingsZetaDualLatticeK.lean`:
**`frrZ_hdual_of_comparisons`** (FRR's `hdual` with (R1'), (R2) discharged; remaining inputs: the comparisons (R3) hD1, (R4) hD0).

## Claude worker wF1, 2026-10-31: Z15P, Γ(X_K, ι⁻¹V) = K ⊗ Γ(X, V) and the chart field K(X)/K(x) (row Z15 `hdual`, input (R1'))

Proved (standard axioms; receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_Z15P_K_pushout.txt`, audit
`Verification/DeligneZ15KPushoutAudit.lean`), `Deligne/FRR/{ZKTensor,ZKPushout,ZKSecField,ZKFieldTower,ZKChartField,ZKChartGeneric}.lean`
(FRR's `complexFibreAffine_isPushout` redone for X_K under new names; no A06 file edited): **`frrZKSectionAlgEquiv`**
(K ⊗[𝓞K] Γ(X, V) ≃ₐ[K] Γ(X_K, ι⁻¹V), V affine), **`frrZK_isPushout`**; **`frrZKSecToF`** (Γ(X_K, ι⁻¹V) ↪ K(X), image K·germ Γ(X, V));
for A06's chart of X_K: **`frrZKA0_finite`/`frrZKA1_finite`** (A_i = K·Γ(V_i) ⊆ K(X) finite over K[x], K[y]), `frrZKx_mul_y`,
**`frrZKx_transcendental`**, **`frrZKx_finiteDimensional`** ([K(X) : K(x)] < ∞), **`frrZKx_isSeparable`**, **`frrZKUnit_hfrac`**
(E = K(x) is Frac K[x]), **`frrZK_exists_transcendental_of_local`** (from a DVR), **`frrZK_generic_mem_V`** (η ∈ V0 ∩ V1).
Details and remaining (R2)-(R4): docs/FALTINGS_FRR_ROWS.md § Z15 session 14.
## Claude worker wF2, 2026-10-31: HFD/HVS, FRR's Hodge-index inputs `FaltingsHodgeFibreDegree`, `FaltingsHodgeVerticalSplit`, `FaltingsHodgeAlmostAllIrreducible`

Proved (standard axioms; receipts `verification/universal_weierstrass/RECEIPT_2026-10-31_HFD_fibre_degree.txt`,
`RECEIPT_2026-10-31_HVS_vertical_split.txt`, audits `Verification/DeligneHFDAudit.lean`, `Verification/DeligneHVSAudit.lean`),
Mathlib only: `Deligne/FRR/HodgeFibreDegree.lean` (`frrHFD_of_primes`, `frrHFD_not_both`, `frrHFD_nonempty_place`),
`Deligne/FRR/HodgeVerticalSolve.lean` (**`frrHVS_solve`**, `frrHVS_solve_real`: `M` symmetric integral, `M a = 0`, form
vanishing only on `ℝ·a`, `a·b = 0` ⇒ `M z = m b`, `m > 0`, `z ∈ ℤⁿ`). Uncompiled FRR adapters (names at gifted-allen 152785fc7):
`docs/consumer_patches/FaltingsHodgeFibreDegree.lean` (`faltingsHodgeFibreDegree_iff_horizontal`: the row ⇔ its horizontal-prime
case, for every `F`; **`faltingsHodgeFibreDegree_not_double`: the row is FALSE for an arbitrary fibre input** (`F` or `2F` fails
when `g ≠ 1`)), `FaltingsHodgeVerticalSplit.lean` (**`faltingsHodgeVerticalSplit_of_fibreDegree`**: `hfd` + almost-all
irreducible ⇒ `hsplit`), `FaltingsHodgeAlmostAllIrreducible.lean` (**`faltingsHodgeAlmostAllIrreducible_of_singular_finite`**).
OPEN: the horizontal identity `(F_v, q) = log N(v)·deg q` for the actual fibre (conservation of number = constant case of M5b's
finite norm formula), and finiteness of the singular places (= N12-F). See `docs/FALTINGS_FRR_ROWS.md` § Hodge.

## Claude worker wF1, 2026-10-31: Z15N, a P1-chart of the generic fibre X_K with finite chart rings (row Z15 `hdual`, input (R1))

Proved (standard axioms; receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_Z15N_K_chart.txt`, audit
`Verification/DeligneZ15KChartAudit.lean`), `Deligne/FRR/ZKChart.lean` (imports A06's `ChartXSigma`; no A06 file edited):
**`frrZ_exists_formsK`** (integer forms l0, l1 with no common zero on X_K: A06's `XC.exists_forms` for X_σ pushed down along the
surjection X_σ → X_K), **`frrZKChart C σ hSmooth : SchemeP1Chart (baseHom (genericFibreMap C))`** (U_i = X_K ∩ D+(l_i), x = l1/l0),
**`frrZKChart_finite0/1`** (Γ(U0) finite over K[x], Γ(U1) over K[y], A06's `CF.finite_of_cover`), `frrZKChartV0/V1` (affine
X ∩ D+(l_i) on the arithmetic surface, U_i = ι⁻¹V_i), `frrZKChart_complex_sup` (σ-preimages cover X_σ). Finding: A06's `DimOne`
(residue fields = k) does not transfer to K, and is not needed. Route evaluation and the exact remaining (R1)-(R4) items:
docs/FALTINGS_FRR_ROWS.md § Z15 session 13.


## Claude worker wF1, 2026-10-31: Z15M, the lattice model of O(D) from its chart sections (row Z15 `hdual`, input (R2))

Proved (standard axioms; receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_Z15M_lattice_model.txt`, audit
`Verification/DeligneZ15LatticeModelAudit.lean`), `Deligne/FRR/{ZDualLatticeBasis,ZDualLatticeModel}.lean` (and `ZDualLatticeTrace.lean`
re-receipted: three lemmas lost two unused instance arguments): `zd_exists_lattice_basis` (a finitely generated S-lattice spanning F over
E = Frac S, S a PID, is free on an E-basis of F), `zd_exists_glue` (equal k[x^±]-lattices give b₁ = b₀·g, g ∈ GL_r(k[x^±])),
`zd_mem_lat01_iff`/`_inv` (k[x^±]-lattice = ⋃ x⁻ⁿ·(k[x]-lattice) = ⋃ xⁿ·(k[y]-lattice)), `zd_hfrac_inv`, **`zd_lattice_model_exists`**
(from generators of I₀ over k[x], I₁ over k[y] with the same localization over U₀ ∩ U₁: bases, gluing, and h¹(I) = h⁰(Iᵛ)). Adapter
`FaltingsZetaDualLattice.lean` gains `frrZ_hdual_of_sections` (FRR's `hdual` from chart generators and the Čech comparisons).

## Claude worker wF3, 2026-10-31: M5b-CPU, FRR's `ArakelovComplexPointUniformizer C` proved (unramifiedness of X_σ → X at complex points)

Proved (standard axioms; receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_CPU_uniformizer.txt`, audit
`Verification/DeligneCPUAudit.lean`), `Deligne/FRR/{CPUKernel,CPUCore,CPUAlgebraic,CPUChain,CPUStalk,CPUPointEval,CPUPointSetup,CPUPoint}.lean`,
Mathlib only: **`frrCPU_point_uniformizer`**: for `f : X ⟶ Spec R` locally of finite type, `X` integral, `R` a domain with
`K = Frac R` of characteristic 0, `dim f⁻¹(⊥) ≤ 1`, an affine `ι : X' ⟶ X` and `p : X' ⟶ Spec Ω` with `ι ≫ f = p ≫ Spec σ` and
`Γ(X', ι⁻¹V)` generated over `Ω` by `ι^♯Γ(X, V)`, and `y : Spec Ω ⟶ X'` over `Spec Ω`: if `𝔪_x = (germ π)` at the centre `x`
with `germ π ≠ 0`, some affine `W ∋ y`, `W ≤ ι⁻¹U`, has `(ker y)(W) = (ι^♯π)`. Core: `ker φ₀` is maximal over `0 ⊆ R`
(fibre dimension), so values are separable algebraic (Zariski, char 0), simple roots of integral `P`;
`(ι^♯a − φ₀a)·R(ι^♯a) = ι^♯P(a) ∈ (π)` with `R(φ₀a) ≠ 0`; one `D(g)` for a finite generating set.
FRR patches `docs/consumer_patches/FaltingsArakelovComplexPointUniformizerScheme.lean` (compiled against byte-identical copies of
FRR's `AffineSections` closure) and `FaltingsArakelovComplexPointUniformizer.lean`:
**`RR.arakelovComplexPointUniformizer_holds C : RR.ArakelovComplexPointUniformizer C`** (checked against a mock with FRR's two
definitions verbatim; FRR's full closure not rebuilt).

## Claude worker wF1, 2026-10-31: Z15L, Serre duality for every lattice bundle O(D) on a two-chart curve over ℙ¹_k (row Z15 `hdual`)

Proved (standard axioms; receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_Z15L_dual_lattice.txt`, audit
`Verification/DeligneZ15DualLatticeAudit.lean`), `Deligne/FRR/{ZDualP1Mod,ZDualTrace,ZDualLattice,ZDualLatticeSerre,ZDualLatticeTrace}.lean`,
over ANY field k (no algebraic closure, no Kähler differentials): `zd_finrank_h1_eq_h0_dual` (h¹(E) = h⁰(Hom(E, ω_{ℙ¹})) for a bundle on
ℙ¹_k given by chart modules, intrinsic `Hom` dual side with `zdS0_unique`/`zdS1_unique`); `zd_traceDual_mul` ((I·M)ᵛ = I⁻¹·Mᵛ for invertible
I); `zdTrEquiv` (Mᵛ ≃ Hom_A(M, A) through Tr); **`zd_lattice_h1_eq_h0_dual`** / `zd_lattice_h0_eq_h1_dual`: for k ⊆ E ⊆ F, x ∈ Eˣ
transcendental, E-bases b₀, b₁ of F with b₁ = b₀·g, g ∈ GL_r(k[x^±]): h¹(Σ k[x]b₀, Σ k[y]b₁) = h⁰(Σ k[x]b₀^∨, Σ k[y]x⁻²b₁^∨), the dual
being the trace dual chartwise (`zd_mem_lat_traceDual_iff`, `zd_mem_lat_dual1_iff`). Uncompiled FRR adapter
`docs/consumer_patches/FaltingsZetaDualLattice.lean`: `frrZ_hdual_of_latticeModel` (FRR's `hdual` from a per-divisor two-chart lattice
model of X_K with the two Čech comparisons, which remain open; see docs/FALTINGS_FRR_ROWS.md § Z15 session 12).
## Claude worker wF2, 2026-10-31: A02G, A02 at genus one: the section `s`/`heff` of `faltingsTheorem7a_of_section`

Proved (standard axioms; receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_A02G_genus_one_section.txt`, audit
`Verification/DeligneA02GAudit.lean`), `Deligne/FRR/A02GenusOne.lean`, Mathlib only: `frrA02G_finrank_tower`
(finrank_A (A ⊗_R M) = finrank_K (K ⊗_R M) for R → K → A, K and A fields), `frrA02G_genus_eq_one`, `frrA02G_horizontal_of_effective`.
Uncompiled FRR adapter `docs/consumer_patches/FaltingsA02GenusOneSection.lean` (FRR names at gifted-allen a68839cb9):
`frrZ_exists_effective_of_h0_ne_zero` (h⁰(D) ≠ 0 ⇒ ∃ f, D + div f ≥ 0); `faltingsA02_canonical_h0_eq_genus`
(h⁰(O(K)) = dim_K H¹(X_K, O), via `frrCanonicalEOmega`, flat base change 𝓞_K → ℂ (`arithmeticPointH0`), A06's
`arakelovAlgebraicSerreDualityRank_proof` with `e = omegaAdjKaehlerIso`, and FRR's `originalArithmeticUnitComplexH1_finrank`);
`faltingsA02_genericGenus_eq_one` (from `FaltingsModuliHasGenus N X 1` and FRR's `actualRRCanonicalDegree_from_existingS3B`);
`faltingsA02_canonical_h0_eq_one`; **`faltingsA02_exists_canonical_section`** (FRR's `s`, `heff`); **`faltingsTheorem7a_genusOne`**
(⟨K, K⟩ = 0 from `hmin`, `hgen`, `hM5b`; no section hypothesis).

## Claude worker wF1, 2026-10-31: Z15F, (a) the DVR at a closed point of X_K and (b) K(X) ⊗_K K' a domain (row Z15 `hmul`)

Proved (standard axioms; receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_Z15F_closed_point_product.txt`, audit
`Verification/DeligneZ15ClosedPointProductAudit.lean`), `Deligne/FRR/{ZPreimmersionStalk,ZGenericFibre,ZStalkDVR,ZGenericFibreResidue,
ZGeomIrredPoint,ZGenericPointField,ZClosedPointProduct}.lean`, Mathlib only, for R a domain, K = Frac R, f : X ⟶ Spec R and
X_K = X ×_R K: stalk and residue-field maps of flat preimmersions (e.g. X_K → X) are isomorphisms; a closed point x of X_K maps to a
non-generic horizontal point whose stalk is a DVR (`frrZ_genericFibre_closedPoint_isDVR`: properness, dim ≤ 2, regularity, dim of the
generic fibre 1); `frrZStalkK` (K ⊆ O_{X,ι x}, compatible with K → K(X)), `frrZResidueAlgEquiv : κ(ι x) ≃ₐ[K] κ(x)`;
(iv-b) **`frrZ_functionField_tensor_isDomain`**: K(X) ≃ₐ[K] κ(η_{X_K}) and κ(η) ⊗_K K' has one prime when X_K ×_K K' is irreducible,
and is reduced (K'/K separable), so it is a domain; **`frrZ_finrank_add_le_mul_of_closedPoint`**: the product inequality in K(X) from a
closed point of X_K. Uncompiled FRR adapter `docs/consumer_patches/FaltingsZetaProductOfClosedPoint.lean`: **`frrZ_hmul_of_closedPoint`**
(FRR's `hmul` from `hGI` alone) and `frrZetaFacts_of_dual` (Z15 curve facts from `hdual` only).

## Claude worker wF1, 2026-10-31: Z15E, the product inequality from a DVR with residue field K' (row Z15 `hmul`)

Proved (standard axioms; receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_Z15E_product_of_dvr.txt`, audit
`Verification/DeligneZ15ProductOfDVRAudit.lean`), `Deligne/FRR/ZProductOfDVR.lean`: **`frrZ_finrank_add_le_mul_of_dvr`**: for a DVR
O ⊆ F = Frac O over K with residue map onto a finite separable K'/K and F ⊗_K K' a domain, dim V + dim W ≤ dim VW + 1 for nonzero
finite-dimensional K-subspaces of F (F' = F ⊗_K K' is a field, `hdisj` is `comm`, v/`hK`/`hres` from `frrZ_rationalPlace`).
Uncompiled FRR adapter `docs/consumer_patches/FaltingsZetaProductOfDVR.lean`: `frrZ_hmul_of_dvr` (FRR's `hmul` from the DVR O,
π : O ↠ K', and `IsDomain (K(X) ⊗_K K')`).

## Claude worker wF1, 2026-10-31: Z15D, the K'-rational place after base change (row Z15 (v))

Proved (standard axioms; receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_Z15D_rational_place.txt`, audit
`Verification/DeligneZ15RationalPlaceAudit.lean`), `Deligne/FRR/{ZResidueTensor,ZDVRPlace,ZResidueLocal,ZRationalPlace}.lean`:
for a DVR O over K with residue map π : O ↠ K' (K'/K finite separable), the localization O'' of O ⊗_K K' at the kernel of
o ⊗ c ↦ π(o)c has maximal ideal t·O'' (`frrZResLoc_maximalIdeal`, Taylor expansion at a lift of a primitive element), is a DVR
when O ⊗_K K' is a domain (`frrZResLoc_isDVR`) and has residue field K' (`frrZResLoc_residue`); **`frrZ_rationalPlace`**: for
O ⊗_K K' ↪ F' (F' a field generated by it over O) the order of O'' is an additive valuation of F' with FRR's `hK` and `hres`.
No smoothness is needed (regularity comes from O being a DVR and K'/K separable).

## Claude worker wF1, 2026-10-31: Z15B, product inequality after base change (row Z15 `hmul`)

Proved (standard axioms; receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_Z15B_basechange_product.txt`, audit
`Verification/DeligneZ15BaseChangeProductAudit.lean`), `Deligne/FRR/ZBaseChangeProduct.lean`: for K-subspaces V, W of F and a field
F' over F and K' with K' ⊗_K F ↪ F', dim_{K'} K'·V = dim_K V (`frrZBC_finrank`), K'·(VW) = (K'·V)(K'·W) (`frrZBC_mul`), and
**`frrZ_finrank_add_le_mul_of_baseChange`**: a valuation of F' trivial on K' with residue field K' gives dim V + dim W ≤ dim VW + 1
over K (from `frrVal_finrank_add_le_mul`). Uncompiled FRR adapter `docs/consumer_patches/FaltingsZetaProductInequality.lean`:
`frrZ_hmul_of_rationalPlace` (FRR's `hmul`) from the (iv)/(v) data (K', F', `hdisj`, v, `hK`, `hres`) and `hfin` (H⁰ finite).

## Claude worker wF1, 2026-10-31: Z15G, row Z15 (iii) on the generic fibre X_K

Proved (standard axioms; receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_Z15G_generic_sections.txt`, audit
`Verification/DeligneZ15GenericSectionsAudit.lean`): `Deligne/FRR/ZGenericSections.lean` — `frrZHR0Equiv_smul` (the base action on
the actual H⁰ is multiplication by the germ of φb r; via `H0AddEquiv_comp_mk₀` and O_X-linearity of the chart iso),
`frrZHR0LinearEquiv : HR φb F 0 ≃ₗ[R] L(φ)`, `frrZGenericH0Equiv : K ⊗[R] HR φb F 0 ≃ₗ[K] K·L(φ)`; `ZTensorSpan.lean` —
`frrZTensorSpanEquiv` (K ⊗_R M ≅ K·M, M → K·M is the localization at R \ 0), `frrZ_mem_span_iff` (y ∈ K·M ↔ ∃ r ≠ 0, r y ∈ M);
`ZClearVertical.lean` — `frrZ_clear_vertical` (one constant clears all vertical poles). Uncompiled FRR-name adapter
`docs/consumer_patches/FaltingsZetaGenericSections.lean`: `frrZ_mem_generic_iff` (f ∈ K·L(φ_D) ↔ D + div f ≥ 0 at every horizontal
prime) and `faltingsZetaH0_eq_finrank_generic` (h⁰(D) = finrank_K K·L(φ_D)).

## Claude worker wF1, 2026-10-31: Z15N, normality on an integral scheme (row Z15 (iii), reverse inclusion)

Proved (standard axioms; receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_Z15N_normal_sections.txt`, audit
`Verification/DeligneZ15NormalSectionsAudit.lean`), `Deligne/FRR/ZNormalSections.lean`: Krull's membership criterion in a UFD
(`frrZ_ufd_isInteger_of_local`) and, on an integral scheme, f ∈ ⋂_{x∈U} O_{X,x} is the germ of a section over U
(`frrZ_exists_section_of_stalks`). Uncompiled FRR-name adapter `docs/consumer_patches/FaltingsZetaDivisorSectionsReverse.lean`:
`frrZ_mem_L_of_effective` and `frrZ_mem_L_iff` (f ∈ L(φ_D) ↔ D + div f ≥ 0), completing (iii) with `frrZ_divisorSheaf_H0Equiv`.

## Claude worker wF1, 2026-10-31: Z15V, sections of FRR's `divisorSheaf` and h⁰(D) = 0 for deg D < 0

Proved (standard axioms; receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_Z15V_divisor_sections.txt`, audit
`Verification/DeligneZ15DivisorSectionsAudit.lean`), `Deligne/FRR/ZChartSections.lean`, `ZDivisorVanishing.lean`: for a chart line
bundle with transition germs φ_i/φ_j (FRR's `FrrCanonicalRep`), the actual H⁰ (`HR φb F 0`) is additively
L(φ) = {f ∈ K(X) : f φ_i ∈ Γ(V_i)} (`frrZHR0Equiv`), with L(φ)·L(ψ) ⊆ L(φψ); DVR exponent sign, degree of D + div f, and the
product identity φ_{D+E} = φ_D φ_E. Uncompiled FRR-name adapter `docs/consumer_patches/FaltingsZetaH0NegativeDegree.lean`:
(iii) H⁰(X, O(D)) ≃+ L(φ_D) ⊆ {f : D + div f ≥ 0} and H⁰(D)·H⁰(E) → H⁰(D+E); (ii) `faltingsZetaH0_eq_zero_of_degree_neg`.
`FaltingsZetaGenericCurveFactsReduction.lean` now has FRR's requested discharge shape `frrZetaFacts_of σ hSmooth hGI κ hdual hmul`.

## Claude worker wF1, 2026-10-31: Z15C, Clifford's product inequality on a function field

Proved (standard axioms; receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_Z15C_clifford_product.txt`, audit
`Verification/DeligneZ15CliffordAudit.lean`), `Deligne/FRR/ZCliffordProduct.lean`: for F/K and a valuation of a K-rational place,
dim V = #values of V, and dim V + dim W ≤ dim(V·W) + 1 (`frrVal_finrank_add_le_mul`); Clifford's numerical step
(`frrClifford_of_product`). Uncompiled reduction of FRR's `FaltingsZetaGenericCurveFacts` (h0_unit false without hGI; serre and
clifford reduced to duality for all O(D) etc.): `docs/consumer_patches/FaltingsZetaGenericCurveFactsReduction.lean`.

## Claude worker wF1, 2026-10-31: E09X, transition isomorphisms of the resolution charts

Proved (standard axioms; receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_E09X_transition.txt`, audit
`Verification/DeligneE09XAudit.lean`), `Deligne/FRR/E09Trans.lean`, `E09TransBlowup.lean`: for B = R[u,v]/(uv − ϖ) (any comm ring R),
`frrTransAlgEquiv ϖ : B[1/u] ≃ₐ[R] B[1/v]` (u' ↦ v⁻¹, v' ↦ uv²; inverse u ↦ u'²v', v ↦ u'⁻¹), and `frrTrans_blowup`: the i-th and
(i+1)-st resolution chart maps of R[x,y]/(xy − ϖⁿ) agree through it (1 ≤ i < n).

## Claude worker wF1, 2026-10-31: E09K, the chart R[x,y]/(xy − ϖ) is regular of dimension 2 at the node

Proved (standard axioms; receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_E09K_chart_regular.txt`, audit
`Verification/DeligneE09KAudit.lean`), `Deligne/FRR/E09ChartNode.lean`, `E09ChartDim.lean`: for R a Noetherian domain and ϖ prime,
the localization of R[x,y]/(xy − ϖ) at the node (ϖ, x, y) has `ringKrullDim = 2` and `spanFinrank 𝔪 = 2`
(`frrChartLoc_regular`, FRR's regularity shape).

## Claude worker wF1, 2026-10-31: E09C, chart rings R[x,y]/(xy − ϖⁿ)

Proved (standard axioms; receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_E09C_chart.txt`, audit
`Verification/DeligneE09CAudit.lean`), `Deligne/FRR/E09Chart.lean`: (ϖ,x,y) = (x,y) on R[x,y]/(xy − ϖ); xy − ϖⁿ ∈ (ϖ,x,y)² for n ≥ 2;
the n resolution chart maps R[x,y]/(xy − ϖⁿ) → R[u,v]/(uv − ϖ). Session-5 handoff in `docs/FALTINGS_FRR_ROWS.md`.

## Claude worker wF1, 2026-10-31: C01P, C01 adjunction identity on FRR's pairing

Proved (standard axioms; receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_C01P_pairing.txt`, audit
`Verification/DeligneC01PAudit.lean`), `Deligne/FRR/C01Pairing.lean`; compiled bridge `docs/consumer_patches/FaltingsC01PairingBridge.lean`
(against byte-identical FRR calculus files); uncompiled `docs/consumer_patches/FaltingsC01VerticalAdjunction.lean`:
(D,D) + (D,K) = −2χ_{κ(v)}(O_D)·log q_v from FRR's native vertical restriction/adjunction theorems. Rows doc § C01.

## Claude worker wF1, 2026-10-31: A02P, A02 `hpos` = FRR's `FaltingsZetaHorizontalDegreePos`

Proved (standard axioms; receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_A02P_degree_pos.txt`, audit
`Verification/DeligneA02PAudit.lean`), `Deligne/FRR/A02DegreePos.lean`: `ℂ ⊗[K] L` has a maximal ideal, so any rank `r` with
`Fin r ≃ MaximalSpectrum (ℂ ⊗[K] L)` (FRR's `primeHorizontalPointIndex`) is positive (`frrA02_rank_pos_of_pointEquiv`; checked
against a byte-identical copy of FRR's `FaltingsPrimeHorizontalSplit.lean`). Consumer patch
`docs/consumer_patches/FaltingsZetaHorizontalDegreePos.lean` (`faltingsZetaHorizontalDegreePos_proof`, uncompiled: closure too large).

## Claude worker wF2, 2026-10-31: FRR M5b R3, local length additivity on the regular surface

Proved (standard axioms; receipt `RECEIPT_2026-10-31_FRR2R3_local_length_additivity.txt`, audit
`Verification/DeligneFRR2R3Audit.lean`), `Deligne/FRR/HeightOneUFD.lean`, `PrimeQuotLength.lean`, `PrimeFactorLength.lean`,
`PrimeFactorLengthFinite.lean`, `DVRRingOrd.lean`: height-one primes principal ⇒ UFD; for a Noetherian local domain of
dimension ≤ 2, a prime `P ≠ ⊥` and `a, b ≠ 0` outside `P`,
`ℓ(O/(P+(a))) − ℓ(O/(P+(b))) = Σ_Q (ord_Q a − ord_Q b)·ℓ(O/(P+Q))` (`ord_Q = Ring.ord (O_Q)`); DVR bridge to `Ring.ord`.
`ArakelovPrincipalFiniteNormFormula` is still open (R1, R2, R4 and the adapter; rows doc § wF2 · M5b).

## Claude worker wF1, 2026-10-31: C01S and A02H (FRR rows C01, E08/A02)

Proved (standard axioms; receipts `verification/universal_weierstrass/RECEIPT_2026-10-31_C01S_degree_omega.txt`,
`RECEIPT_2026-10-31_A02H_horizontal.txt`; audits `Verification/DeligneC01SAudit.lean`, `DeligneA02HAudit.lean`).
`Deligne/FRR/C01Serre.lean`: on a `P1Cover` over a field, `χ = h⁰ − h¹`, **deg ω = −2χ(O)** (`frrC01_degL_omega`), Riemann–Roch
`h⁰(L) − h⁰(ω⊗L⁻¹) = deg L + χ(O)`; C01's adjunction identity and genus formula from `(D,D)+(D,K) = deg ω_D·log q_v` (open).
`Deligne/FRR/A02Horizontal.lean`: deg ω = 0 ⇒ h⁰(ω) = h⁰(O) ≥ 1 (`frrA02_exists_omega_section`); `frrA02_exists_principal`
in FRR's A02 shape from a rational section of O(K)|_{X_K} (open on FRR's actual X_K). Rows doc § E08, § C01, handoff session 4.

## Claude worker wF3 FRR3C, 2026-10-31: projectivity and weak Steinitz over Dedekind domains; torsion base change (X03, higher rank)

Proved (axioms [propext, Classical.choice, Quot.sound]; receipt
`verification/universal_weierstrass/RECEIPT_2026-10-31_FRR3C_steinitz_torsion.txt`, audit
`Verification/DeligneFRR3CAudit.lean`), files `Deligne/FRR/Steinitz.lean`, `Deligne/FRR/TorsionBaseChange.lean`:
* `projective_of_isTorsionFree` (finitely generated torsion-free over Dedekind ⇒ projective; local criterion plus PID);
* `exists_equiv_pi_ideals` (`M ≃ Π J_i`, nonzero ideals);
* `card_torsion_tensor_ringOfIntegers` (`#(O_K' ⊗ M)_tors = #M_tors^{[K':K]}`).
OPEN, with a handoff in `docs/FALTINGS_FRR_ROWS.md` § A05/X03: assembling higher-rank `χ` base change from FRR's
`actualRRHaarChi_additive` on product realizations (FRR-side objects).

## Claude worker wF2, 2026-10-31: FRR M5b global half (index of an order = finite mass of the norm)

Proved (standard axioms; receipts `RECEIPT_2026-10-31_FRR2N1_order_norm_index.txt`, `RECEIPT_2026-10-31_FRR2N2_order_norm_quotient.txt`),
`Deligne/FRR/OrderNormIndex.lean`, `OrderNormQuotient.lean`: `log #(A/aA) = −log ∏ᶠ_v |N_{L/K} a|_v` for an order
`A` (a domain, finite free over ℤ, `L = Frac A`; no normality), and the quotient form for `a/b`.
`ArakelovPrincipalFiniteNormFormula` itself is still open (rows doc § wF2 · M5b, items 1–4).

## Claude worker wF1, 2026-10-31: E08F and C01C (FRR rows E08, C01)

Proved (standard axioms; receipts `verification/universal_weierstrass/RECEIPT_2026-10-31_E08F_formal.txt`,
`RECEIPT_2026-10-31_C01C_core.txt`; audits `Verification/DeligneE08FAudit.lean`, `DeligneC01CAudit.lean`).
`Deligne/FRR/E08Formal.lean`: `frrE08_formal_self_pair_zero`, ⟨K, K⟩ = 0 on FRR's `FormalArakelovDivisor`, from
minimality, `FaltingsModuliHasGenus · 1` + `fibre_right`, and the open A01 (full fibre), A02 and M5b.
`Deligne/FRR/C01Core.lean`: genus formula from adjunction (`frrC01_genus_of_adjunction`); no exceptional curves under
minimality (`frrC01_no_exceptional`). Adjunction itself is open. Rows doc § E08, § C01, handoff.

## Claude worker wF1, 2026-10-31: E09N, node thickness = v(Δ_min) for the Tate equation (FRR row E09, step 2)

Proved (standard axioms; receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_E09N_node_thickness.txt`,
audit `Verification/DeligneE09NAudit.lean`), `Deligne/FRR/E09Node.lean`, `E09NodeTate.lean`: over a Henselian
local ring the Jacobian ideal (f, f_x, f_y) of y² + xy = x³ + q₀A·x + q₀B (B a unit) localises at its node to
ker(ev) + (q₀) (`frrNode_jacobian_thickness`); for the specialised Tate curve over a Henselian DVR the thickness
ℓ(R/ev(J)) is v(Δ) = v(q₀) (`frrNode_tate_thickness`; `frrNode_ord_eq_addVal`: ℓ(R/(x)) = v(x)).
Open: the n-gon count on the regular model, π_*ω free, gluing to FRR's `FaltingsMumfordInput`.

## Claude worker wF1, 2026-10-31: E08C, the intersection core of Theorem 7(a) (FRR row E08)

Proved (standard axioms; receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_E08C_core.txt`, audit
`Verification/DeligneE08CAudit.lean`), `Deligne/FRR/E08Core.lean`: over any `AdditiveIntersection`, numerical
minimality (FRR's `FaltingsModuliMinimal`) and (F_v, K) = 0 give (C, K) = 0 for every fibre component
(`frrE08_component_orthogonal`); K = P + V + W with (K, P) = (K, W) = 0 then gives (K, K) = 0 (`frrE08_self_pair_zero`).
Open: the inputs A01, A02, M5b and `fibre_right`, plus instantiation on FRR's pairing (`docs/FALTINGS_FRR_ROWS.md`).

## Claude worker wF3 FRR3B, 2026-10-31: local intersection lengths as `log #` and their base change (A05); metrized-line pullback (Z17)

Proved (axioms [propext, Classical.choice, Quot.sound]; receipt
`verification/universal_weierstrass/RECEIPT_2026-10-31_FRR3B_lengths_lines.txt`, audit
`Verification/DeligneFRR3BAudit.lean`), files `Deligne/FRR/LocalLength{Card,Stalk,BaseChange}.lean` and
`Deligne/FRR/FractionalLinePullback.lean`:
* `log_card_eq_sum_localLength`: `log #N = Σ_m ℓ_{R_m}(N_m) log #(R/m)`;
* `length_quotient_map_eq_localLength`: stalk lengths `ℓ_A(A/KA)` equal `ℓ_{R_m}((R/K)_m)`;
* `sum_localLength_baseChange`: local intersection sums scale by `[K':K]`;
* `absNorm_extendedHomₐ`, `fractionalLine_pullback_degree`, `cover_hProjection_fractional` (FRR's `hProjection` on
  `MetrizedFractionalLine`s; adapter `docs/consumer_patches/FaltingsMetrizedLinePullback.lean`, mock-checked).
OPEN: the chart/residue-card identifications on FRR's private objects; `L|_E` and `(φ^*L)|_{E'} = π^*(L|_E)` from the
surface; the higher-rank `H⁰` covolume (needs a Steinitz decomposition). See `docs/FALTINGS_FRR_ROWS.md`.

## Claude worker wF1, 2026-10-31: E09T, the Tate curve at the cusp (FRR row E09, step 2, local part)

Proved (standard axioms; receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_E09T_tate.txt`,
audit `Verification/DeligneE09TAudit.lean`), `Deligne/FRR/E09Tate.lean`, `E09Minimal.lean`: over ℤ⟦q⟧ the Tate
curve has Δ = q·unit and c₄ = E₄ a unit (`frrTate_Δ_eq`, `frrTate_c₄_isUnit`); over a DVR every specialisation
q ↦ q₀ is a minimal equation (`frr_isMinimal_of_c₄`) with val Δ_min = val q₀ (`frrTate_baseChange_valuation_Δ`),
and for v(q₀) > 0 its reduction is the nodal cubic with unique singular point (0,0) (`frrTate_reduction_singular_iff`).
Open: π_*ω free, the n-gon count on the regular model, gluing to FRR's `FaltingsMumfordInput` (`docs/FALTINGS_FRR_ROWS.md`).

## Claude worker wF2, 2026-10-31: FRR Z08 proved (linear Noether normalization with fibre bound)

Proved (standard axioms; receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_FRR2Z08_linear_noether.txt`,
audit `Verification/DeligneFRR2Z08Audit.lean`), `Deligne/FRR/{AffineRootIntegral,LinearNoether,IntegralKrullDim,CharacterCount,ZetaFiniteProjection}.lean`:
`faltingsZetaSubvarietyFiniteProjection_proof K` is FRR's `FaltingsZetaSubvarietyFiniteProjection K`
verbatim, for every field. FRR closes it by `exact`. Rows doc § wF2 · Z08.

## Claude worker wF1, 2026-10-31: E09D, g₂³ − 27g₃² = (2π)¹²Δ(τ) (FRR row E09, step 1)

Proved (standard axioms; receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_E09D_discriminant.txt`,
audit `Verification/DeligneE09DAudit.lean`), `Deligne/FRR/E09Lattice.lean`, `E09QLimit.lean`, `E09Cusp.lean`:
g₂³ − 27g₃² of Mathlib's `PeriodPair` (1, τ) is the cusp form (64π¹²/27)(E₄³ − E₆²) with q-coefficient (2π)¹²
(`frrDiscCusp`, `frrTauDisc_eq_of_unique`). FRR adapter (compiled against their ModularDelta closure):
`docs/consumer_patches/FaltingsEllipticDiscriminantIdentity.lean`. E09 steps (2), E08 and C01 open; E08 FLAG
(needs minimality): `docs/FALTINGS_FRR_ROWS.md`.

## Claude worker wF3 FRR3A, 2026-10-31: base change `O_K → O_{K'}` (A05, X03) and the cover projection formula (Z17)

Proved (axioms [propext, Classical.choice, Quot.sound]; receipt
`verification/universal_weierstrass/RECEIPT_2026-10-31_FRR3A_basechange_cover.txt`, audit
`Verification/DeligneFRR3AAudit.lean`), files `Deligne/FRR/*.lean`:
* `sum_mult_comap_eq` (`Σ_{w|v} mult w = [K':K] mult v`), `sum_ramificationIdx_mul_log_absNorm`,
  and `finrank_fractionRing_ringOfIntegers` (FRR's `actualRRBaseChangeDegree = finrank K K'`);
* Arakelov divisors on `Spec O_F`: `arakelovDegree_pullback` (`deg π^*D = [K':K] deg D`),
  `arakelovDegree_pushforward`, `arakelovPushforward_pullback`;
* `card_tensor_ringOfIntegers_eq_pow` (`#(O_{K'} ⊗ M) = #M^{[K':K]}`, `M` finite);
* `cover_hProjection`: FRR's Theorem 9(b) premise `hProjection` from restrictions to horizontal divisors.
Adapter `docs/consumer_patches/FaltingsRRBaseChangeFinrank.lean` (uncompiled; mock-checked).
FRR's `ActualRRIntersectionBaseChange`/`ActualRRHaarChiBaseChange` are false as stated (arbitrary
pairing); they must be restated. OPEN: the surface-level A05/X03 and the restriction inputs of
`cover_hProjection`. See `docs/FALTINGS_FRR_ROWS.md`.

## Claude worker wN12, 2026-10-31: N12F1, local algebra for finiteness of nodal places

Proved (standard axioms; receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_N12F1_smooth_regular.txt`,
audit `Verification/DeligneN12F1Audit.lean`), `Deligne/Noether/N12FinSmooth.lean`, `N12FinRegular.lean`:
formal smoothness over `R₀` forbids `ϖ ∈ 𝔪²` (given a test algebra), and `ϖ ∉ 𝔪²` in a regular
local ring makes `R/(ϖ)` regular (`n12_regular_of_quotient`). Finiteness itself still open
(test algebra, generic fibre ⊆ smooth locus, properness; rows doc § N12-F1).

## Claude worker wN12, 2026-10-31: N12S, logical content of the SUMMED N12 row

Proved (standard axioms; receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_N12S_summed_content.txt`,
audit `Verification/DeligneN12SAudit.lean`), `Deligne/Noether/N12Summed.lean`, `N12SummedDegree.lean`:
`n12Summed_iff_degree` (summed row per curve ⇔ class condition ∧ `deg L = Σᶠ n_v log q_v + Σ ε_w(δ_w + c)`),
`n12_sum_logNorm_indep` (no dependence on the section beyond its divisor: product formula on units),
`n12Summed_const_eq` (`c` pinned per curve). Adapter `docs/consumer_patches/FaltingsModuliBoundaryCoefficientsOneSummedContent.lean`
(uncompiled, mock-checked). Summed N12 itself is NOT proved: its content is the universality of `c`
(the arithmetic Noether formula), see rows doc § N12-S.

## Claude worker wN12, 2026-10-31: N12C, the logical content of `FaltingsModuliBoundaryCoefficientsOne`

Proved (axioms [propext, Classical.choice, Quot.sound]; receipt
`verification/universal_weierstrass/RECEIPT_2026-10-31_N12C_content.txt`, audit
`Verification/DeligneN12CAudit.lean`), files `Deligne/Noether/N12Content.lean`, `N12FreeLambda.lean`:
* `n12PerCurve_iff`: the consumer's per-curve N12 condition holds iff the nodal places are finite
  and the metrized Mumford line is `s·O(Σ n_v v)` with metric `exp(δ + c)`;
* `n12PerCurve_support_finite`: it forces finitely many singular fibres (any proof must show this);
* `n12PerCurve_shift_iff`: it pins the λ-metrics up to `log|unit|` and one constant;
* `n12PerCurve_freeLambda_iff`: at free λ-fields (λ₁ = 𝟙, λ₂ = dual node line) it is equivalent to
  finiteness of the nodal places, so the row has no content independent of the (still undefined)
  canonical λ-lines of `FaltingsModuliNormalization`.
Consumer adapter `docs/consumer_patches/FaltingsModuliBoundaryCoefficientsOneContent.lean`
(uncompiled; logic checked on a same-body mock, `Verification/DeligneN12CConsumerMock.lean`).
**N12 itself (`FaltingsModuliBoundaryCoefficientsOne` at the canonical `N`) is NOT proved; it
cannot be stated at the canonical `N` until FRR defines `lambdaOmega`, `lambdaOmega2`,
`thetaNorm`, `detNorm`.** See `docs/FALTINGS_NOETHER_MODULI_ROWS.md` § N12-C.

## Claude worker A06 T3, 2026-10-31: target 3 (3a) stated; `H⁰(X, 𝒪) = 𝓞_K`, `rank H¹(X, ω) = 1`, reduction to a surjective trace

Proved (axioms [propext, Classical.choice, Quot.sound]; receipt
`verification/universal_weierstrass/RECEIPT_2026-10-31_A06T3_h0_rank_reduction.txt`, audit
`Verification/DeligneA06T3Audit.lean`; namespace `ArithCoh.Deligne.A06.T3`):
* Lattice algebra (`Deligne/A06T3Lattice.lean`): `dual_isTorsionFree`, `isTorsionFree_of_equiv_dual`,
  `dualEquivOfEquivSelf`, **`bijective_of_surjective_of_finrank_eq_one`** (finite torsion-free rank one, `t : M ↠ R`
  ⇒ `t` bijective), `surjective_iff_forall_maximal`, `finrank_tensor_eq`.
* `Deligne/A06T3H0.lean` (`X` integral, generic fibre geometrically irreducible): `global_finite`,
  `algebraMap_global_bijective`, **`h0UnitEquiv : H⁰(X, 𝒪) ≃ₗ[𝓞_K] 𝓞_K`**, **`h0UnitDualEquiv : H⁰(X, 𝒪)^∨ ≃ₗ 𝓞_K`**.
* `Deligne/A06T3Reduction.lean`: **`H1OmegaDualTarget C`** (the exact (3a) statement: `H¹(X,𝒪)` torsion-free ⇒
  `H¹(X, omegaAdj) ≃ₗ[𝓞_K] Dual H⁰(X, 𝒪)` ∧ `H¹(X, omegaAdj)` torsion-free); `h1Omega_finite`;
  **`h1OmegaDual_iff_trace`** (target conclusion ⇔ rank 1 ∧ torsion-free ∧ ∃ surjective `t : H¹(X, ω) → 𝓞_K`).
* `Deligne/A06T3XSigma.lean`: **`finrank_h0_unit_eq_h1_omega_proof C σ hSmooth e`**: `h⁰(X_σ, 𝒪) = h¹(X_σ, ω)` (the
  other degree of M13), same inputs as `arakelovAlgebraicSerreDualityRank_proof`.
* `Deligne/A06T3Rank.lean`: **`h1Omega_finrank_eq_one`** (`finrank_{𝓞_K} H¹(X, ω) = 1`, from `hSmooth`, `e` and FRR's
  base-change maps `arithmeticPointH0/H1` passed as `b0`, `b1`), **`h1OmegaDualTarget_of_surjectiveTrace`**.
**Target 3 is NOT proved.** Open (exact): `htr : H¹(X,𝒪) torsion-free → H¹(X,ω) torsion-free ∧ ∃ t : H¹(X,ω) →ₗ[𝓞_K] 𝓞_K
surjective` (relative duality over `𝓞_K` in degree one). See the A06 handoff in `docs/DELIGNE_FORMALIZATION_STATUS.md`.

## Claude worker A06 M13, 2026-10-31: `arakelovAlgebraicSerreDualityRank_proof` (chart of `X_σ` constructed)

Proved (axioms [propext, Classical.choice, Quot.sound]; receipt
`verification/universal_weierstrass/RECEIPT_2026-10-31_A06M13_chart_xsigma_serre_rank_proof.txt`, audit
`Verification/DeligneA06M13Audit.lean`):
* `A06.PC.ratio`, **`basicOpen_ratio`** (`D(g/f) = D₊(f) ⊓ D₊(g)`), `res_ratio`, `awayMap_mul_eq_one`,
  **`ratio_mul_ratio`**, `isLocalizationElem_sum/self`, **`chartOfForms`** (`Deligne/ProjChart.lean`).
* `A06.D1.exists_gen`, `mem_minimalPrimes`, **`height_le_one`** (Krull), `minimal_of_lt`, **`finite_primes`**
  (`Deligne/DimOne.lean`): dimension one from `LocCyc`.
* `A06.AV.exists_avoid`, **`exists_cover`** (`Deligne/FormAvoid.lean`): integer forms `(1, n, …, nᴺ)` avoid finitely
  many primes; two forms with no common zero.
* `A06.XC.embσ`, `W`, `u`, `basicOpen_form`, **`exists_forms`**, **`chart`** (`Deligne/ChartXSigma.lean`).
* **`A06.arakelovAlgebraicSerreDualityRank_proof C σ hSmooth e`**: FRR's exact conclusion
  `finrank H¹(X_σ, 𝒪) = finrank H⁰(X_σ, omegaAdj)`; inputs only `hSmooth` and FRR's `e = omegaAdjKaehlerIso C σ hSmooth`.
Still open for A06: target 3 over `𝓞_K`.

## Claude worker A06 M12, 2026-10-31: chart rings finite and torsion-free (handoff item 5 (c), (d))

Proved (axioms [propext, Classical.choice, Quot.sound]; receipt
`verification/universal_weierstrass/RECEIPT_2026-10-31_A06M12_chart_finite_torsionfree.txt`, audit
`Verification/DeligneA06M12Audit.lean`):
* `A06.TF.mem_smul_tors`, **`eq_zero_of_mul_eq_zero`** (Noetherian local `k`-algebra, `char k = 0`: a derivation
  with `D t` a unit makes `t ∈ 𝔪` a non-zero-divisor), `exists_der_unit` (`Deligne/DerivNonZeroDivisor.lean`).
* `A06.TF.exists_eq_algebraMap`, `res_const`, **`isTorsionFree_of_locally`** (finite `k[x]`-algebra, locally standard
  smooth of relative dimension one over `k` algebraically closed of char 0, is `k[x]`-torsion-free)
  (`Deligne/ChartTorsionFree.lean`).
* `A06.CF.ev`, `ev_res`, `ev_comp`, `ev_SpecMap`, `cancel_SpecMap`, `fromSpec_comp`, **`preimage_eq_top`**,
  **`existence`** (valuative criterion for `Spec Γ(U) → 𝔸¹`), **`finite_of_cover`** (`Deligne/ChartFinite.lean`).
* `A06.SchemeP1Chart.finite0/1`, `torsionFree0/1`, **`A06.arakelovAlgebraicSerreDualityRank_of_schemeChart`**
  (`Deligne/ChartFiniteTorsionFree.lean`): FRR's statement from `e`, `hSmooth` and any `SchemeP1Chart` of `X_σ`
  (no finiteness/torsion-freeness inputs).
Still open for A06: constructing a `SchemeP1Chart` of `X_σ` (item 5 (a), (b)), then target 3.
`arakelovAlgebraicSerreDualityRank_proof` is not proved yet.

## Claude worker A06 M11, 2026-10-31: `KaehlerTraceChart` constructed (handoff item 4)

Proved (axioms [propext, Classical.choice, Quot.sound]; receipt
`verification/universal_weierstrass/RECEIPT_2026-10-31_A06M11_kaehler_trace_chart.txt`, audit
`Verification/DeligneA06M11Audit.lean`):
* `A06.LC.jinv_injective`, `iotaK` (`X ↦ 1/X` on `k(X)`), `lmap`, `lmap_injective`, `lmap_twist` (`Deligne/ChartIota.lean`).
* `A06.LC.nu_unique`, `tauL`, `nu01`, `nu01_map`, `nu01_smul` (`Deligne/ChartOverlapSide.lean`).
* `A06.LC.cross_poly`, `crossHom`, `crossHom_K`, `betaL : L₁ ≃+* L₀`, **`trace_betaL`**, **`nu01_map1`**
  (`ω/dx = −y² ω/dy`) (`Deligne/ChartOverlapCross.lean`).
* `A06.LC.trD_poly`, **`dualTrD`** (`Hom_{k[X]}(A, k[X]) ≃ trD x`), `kdualX`, `kdualX_apply` (`Deligne/ChartDualTrD.lean`).
* `A06.KTC.b0`, `Psi01`, **`b01`**, `b01_map`, **`b01_h0`**, `b01_smul`, **`lmap_b01`** (`Deligne/ChartOverlapDual.lean`).
* `A06.KTC.b1`, **`b01_h1`**, **`A06.kaehlerTraceChart`**, **`A06.arakelovAlgebraicSerreDualityRank_of_chart`**
  (`Deligne/ChartKaehlerTrace.lean`). This is FRR's statement from three inputs: `e` (FRR's `omegaAdjKaehlerIso`, in
  FRR's shape), `hSmooth`, and any `SchemeP1Chart` of `X_σ` with finite torsion-free chart rings.
Still open for A06: the chart `Ch` (item 5) and target 3. Item 5 needs two linear forms with no common zero on
`X_σ`, plus finiteness and torsion-freeness of the chart rings. `arakelovAlgebraicSerreDualityRank_proof` is not
proved yet.

## Claude worker A06 M10, 2026-10-31: the fundamental local isomorphism for a chart ring (handoff item 3, gluing)

Proved (axioms [propext, Classical.choice, Quot.sound]; receipt
`verification/universal_weierstrass/RECEIPT_2026-10-31_A06M10_chart_kaehler_dual.txt`, audit
`Verification/DeligneA06M10Audit.lean`):
* `A06.MK.squarefree_of_jacobian`, `exists_mul_derivative_eq`, `locDer_compat` (`Deligne/LocSep.lean`): the Jacobian
  condition gives generic étaleness, `v f'(θ) = s ≠ 0`.
* `A06.LC.exists_eq_X_sub_C`, `res_surj_max`, `genP`, `fP`, `eP`, `algA`, `isLoc_model` (`Deligne/ChartModel.lean`):
  the local monogenic model of `A` at any maximal `P` of `k[X]`, as a localization of `A`.
* `A06.LC.jacP`, `sepP`, `PsiP`, `PsiP_trace`, `psiP_rel` (`Deligne/ChartLocalDual.lean`).
* `A06.LC.isUnit_fP'`, `nuP`, `nuP_dx`, `fP'_mul_eq` (`Deligne/ChartNu.lean`): `ω/dx ∈ L = A ⊗ k(X)` and its uniqueness.
* `A06.LC.nu`, `Phi0`, `algebraMap_PsiP` (`Deligne/ChartTraceCompare.lean`); `Phi0_mem`, `Phi` (`Deligne/ChartPhi.lean`).
* **`A06.LC.chartKaehlerDual`**, `chartKaehlerDual_apply`, `Phi_bijective`, `exists_chartKaehlerDual`
  (`Deligne/ChartKaehlerDual.lean`): `Ω_{A/k} ≃ₗ[k] Hom_{k[X]}(A, k[X])`, `ω ↦ Tr_{L/k(X)}(· ω/dx)`, for `A` finite
  free over `k[X]` with `LocCyc k A`, `k` algebraically closed of characteristic 0.
Still open for A06: `KaehlerTraceChart` (item 4: trD conversion, overlap `b01`, `h0`/`h1`), the chart (a), target 3.
No `arakelovAlgebraicSerreDualityRank_proof` yet.

## Claude worker A06 M9, 2026-10-31: local monogenicity of the chart rings (handoff item 2)

Proved (axioms [propext, Classical.choice, Quot.sound]; receipt
`verification/universal_weierstrass/RECEIPT_2026-10-31_A06M9_local_monogenic.txt`, audit
`Verification/DeligneA06M9Audit.lean`):
* `A06.LC.exists_adjoin_eq_top_local` (`Deligne/ArtinMonogenicLocal.lean`): local artinian `R` with residue field `k`
  and `Ω_{R/k}` cyclic is `k[π]` (derivation `cotDer : R → Q/Q²`, Nakayama, `π` nilpotent).
* `A06.LC.adjoin_pi_eq_top`, `exists_adjoin_eq_top` (`Deligne/ArtinMonogenic.lean`): a finite `k`-algebra
  (`k` algebraically closed) with `LocCyc` is `k[θ]` (`R ≅ ∏ R_𝔭`, `θ = (cᵢ + πᵢ)`, CRT idempotents).
* `A06.LC.adjoin_eq_top_of_mod`, `monoEquiv`, `finite_quot`, `exists_gen_loc` (`Deligne/MonogenicNakayama.lean`):
  over a local `T` with residue field `k`, `B` finite free with `LocCyc k B` gives `B = T[θ]` and
  `T[X]/(charpoly θ) ≃ₐ[T] B`.
* `A06.LC.exists_gen_bloc`, `blocEquiv`, `locCyc_adjoinRoot` (`Deligne/ChartLocalMonogenic.lean`): for `A` finite
  free over `k[X]` with `LocCyc k A` (e.g. a chart ring of `X_σ`, M8), at every `a : k`,
  `A_{(X−a)} ≅ k[X]_{(X−a)}[X]/(f)` with `f` monic, and `hcyc` for that model.
Still open for A06: gluing (item 3), `h0`/`h1` (item 4), the chart (a), target 3. No
`arakelovAlgebraicSerreDualityRank_proof` yet.

## Claude worker A06 M8, 2026-10-31: `hcyc` from `hSmooth` (local cyclicity of `Ω` on the chart rings of `X_σ`)

Proved (axioms [propext, Classical.choice, Quot.sound]; receipt
`verification/universal_weierstrass/RECEIPT_2026-10-31_A06M8_loccyc_smooth.txt`, audit
`Verification/DeligneA06M8Audit.lean`):
* `A06.LC.LocCyc k A` (`Deligne/LocCycKaehler.lean`): every prime `P` has `s ∉ P` and `ω₀` with `sⁿω ∈ Aω₀`.
  `LocCyc.of_span` / `of_surjective` / `of_isLocalization` transfer it along quotients, isomorphisms and
  localizations. `LocCyc.cyc` gives M7's `hcyc` (`Ω/PΩ` cyclic at maximal `P`).
* `A06.LC.locCyc_of_locally`: `LocCyc` from `RingHom.Locally (IsStandardSmoothOfRelativeDimension 1)`
  (`Ω` free of rank 1 on a basic-open cover, `IsLocalizedModule` for `Ω_A → Ω_{A_t}`).
* `A06.LC.locally_smooth_sec`, `locCyc_sec`, `complexFibre_locCyc`, `locCyc0/1/01`
  (`Deligne/ComplexFibreLocCyc.lean`): from FRR's `hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)`,
  `LocCyc ℂ Γ(U)` for every affine `U ⊆ X_σ`, and for the chart rings `A₀`, `A₁`, `A₀₁` of any `SchemeP1Chart`.
Still open for A06: local monogenicity, gluing, `h0`/`h1`, the chart (a), target 3. No
`arakelovAlgebraicSerreDualityRank_proof` yet.

## Claude worker A06 M7, 2026-10-31: Jacobian condition from smoothness data; local isomorphism over localizations of `k[X]`

Proved (axioms [propext, Classical.choice, Quot.sound]; receipt
`verification/universal_weierstrass/RECEIPT_2026-10-31_A06M7_jacobian_loc_kaehler_dual.txt`, audit
`Verification/DeligneA06M7Audit.lean`):
* `A06.MK.descendDer`, `descendDer_mk` (`Deligne/MonogenicJacobian.lean`): derivations of `A[X]/(f)`
  into any module, from Leibniz operators on `A[X]` that kill `(f)`.
* `A06.MK.not_cyclic_of_mem`, `jacobian_of_cyclic`: suppose `Ω_{B/k}/PΩ` is cyclic for every maximal `P`
  of `B = A[X]/(f)`, as it is when `Ω` is locally free of rank one. Then `α f'(θ) + β f^d(θ) = 1`
  (the Jacobian hypothesis of M6). The proof uses the two derivations `g(θ) ↦ g^d(θ), g'(θ) mod P`.
* `A06.MK.locKaehlerEquiv`, `locKaehlerEquiv_D_X`, `locDer`, `locD_eq` (`Deligne/LocKaehlerDual.lean`): `Ω_{T/k} ≅ T`, `dX ↦ 1`,
  for any localization `T` of `k[X]` (via `tensorKaehlerEquivOfFormallyEtale`). This covers `k[X]_𝔪` and `k[X^±]`.
* `A06.MK.kaehlerDualLoc`, `trace_eq_kaehlerDualLoc`: for `B = T[X]/(f)`, `f` monic, with every
  `Ω_{B/k}/PΩ` cyclic, `Ω_{B/k} ≃ₗ[k] Hom_T(B, T)`, `ω ↦ Tr(· ω/dX)`. No Jacobian hypothesis remains.

OPEN for (b'): local monogenicity of `B_𝔪` over `ℂ[x]_𝔪` for a chart ring `B`; cyclicity of
`Ω/PΩ` from FRR's `hSmooth`; gluing over the maximal ideals (intrinsic `Tr(c ω/dx)` on `L = B ⊗ ℂ(x)`);
the overlap and sign compatibilities `h0`/`h1`. (a) the `SchemeP1Chart` of `X_σ`.
`arakelovAlgebraicSerreDualityRank_proof` (unconditional) is NOT provided.

## Claude worker A06 M6, 2026-10-31: the fundamental local isomorphism `Ω_{B/k} ≅ Hom_A(B, A)` for monogenic `B` (Euler + Jacobian)

Proved (axioms [propext, Classical.choice, Quot.sound]; receipt
`verification/universal_weierstrass/RECEIPT_2026-10-31_A06M6_monogenic_kaehler_dual.txt`, audit
`Verification/DeligneA06M6Audit.lean`), in `Deligne/MonogenicKaehler.lean` and `Deligne/MonogenicKaehlerDual.lean`,
over **any** commutative rings `k → A`, `A` with a `k`-derivation `d`, `d x = 1`, `da = d(a) dx` in `Ω_{A/k}`:
* `A06.MK.del`, `del_mk`: the derivation `δ(g(θ)) = g^d(θ) f'(θ) − g'(θ) f^d(θ)` of `B = A[X]/(f)`.
* `A06.MK.D_mk`, `rel`: `d(g(θ)) = g^d(θ) dx + g'(θ) dθ` and `f^d(θ) dx + f'(θ) dθ = 0` in `Ω_{B/k}`.
* `A06.MK.psiE`: under the Jacobian condition `α f'(θ) + β f^d(θ) = 1`, `Ω_{B/k} ≃ₗ[B] B`,
  `ω ↦ f'(θ) · ω/dx` (inverse `b ↦ b(α dx − β dθ)`).
* `A06.MK.ellE`: `B ≃ₗ[A] Hom_A(B, A)`, `z ↦ ℓ(z ·)` (Euler's functional, from `Mgc.deltaE`).
* `A06.MK.kaehlerDual`, `kaehlerDual_apply`, `kaehlerDual_D`, `trace_eq_kaehlerDual`: for `f` monic,
  `Ω_{B/k} ≃ₗ[k] Hom_A(B, A)` with `Φ(ω)(f'(θ) c) = Tr_{B/A}(c · f'(θ) ω/dx)`, i.e. `Φ(ω) = Tr(· ω/dx)`.
* `A06.MK.polynomial_D_eq`: `dp = p' dX` in `Ω_{k[X]/k}`.
This is input (b') in the monogenic case. No different ideal or tame exponent is needed: the
Jacobian condition replaces them.

OPEN: (b') for a general chart ring: local monogenicity of `B_𝔪` over `ℂ[x]_𝔪` and the Jacobian
condition from smoothness, gluing over the maximal ideals of `ℂ[x]`, and the overlap/sign
compatibilities `h0`/`h1`; (a) the `SchemeP1Chart` of `X_σ`.
`arakelovAlgebraicSerreDualityRank_proof` (unconditional) is NOT provided.

## Claude worker A06 M5, 2026-10-31: FRR's statement from `omegaAdj ≅ Ω_{X_σ/ℂ}` and Kähler differentials of the chart rings

Proved (axioms [propext, Classical.choice, Quot.sound]; receipt
`verification/universal_weierstrass/RECEIPT_2026-10-31_A06M5_kaehler_trace_chart.txt`, audit
`Verification/DeligneA06M5Audit.lean`), all in `Deligne/ComplexFibreKaehlerTraceChart.lean`:
* `A06.isoRSec`, `isoRSec_sres`: an iso of `𝒪_X`-modules gives `R`-linear `RSec` isos commuting with `sres`.
* `A06.affineKaehlerRSec`, `affineKaehlerRSec_sres`: `Ω_{Γ(W)/k} ≃ₗ[k] Γ(W, f.kaehler)` on an affine open
  (from `kaehlerToSections_bijective_of_isAffineOpen`), with `b • da ↦ b|_{W'} • d(a|_{W'})` under restriction.
* `A06.kaehler_addHom_ext`: additive maps out of `Ω_{A/k}` are determined on `b • da`.
* `A06.KaehlerTraceChart.toTraceDualChart`, `A06.arakelovAlgebraicSerreDualityRank_of_kaehlerTraceChart`:
  FRR's statement, verbatim, from `e : complexLine (omegaAdj C) ≅ (complexFibreMap C₀ σ).kaehler`, a
  `SchemeP1Chart` (finite torsion-free charts), and `KaehlerTraceChart C σ Ch`: ℂ-linear isos
  `Ω_{A₀/ℂ} ≃ trD x₀`, `Ω_{A₁/ℂ} ≃ trD y₁`, `Ω_{A₀₁/ℂ} ≃ TDH.hom01`, compatible on generators `b • da`.
  `KaehlerTraceChart` mentions no sheaf: it is commutative algebra on the chart rings. FRR has `e` as
  `omegaAdjKaehlerIso C σ hSmooth` (`rr/FaltingsRRActualGlobalIso.lean`). The theorem takes `e` as an
  argument rather than importing it, so no fully-qualified name is duplicated.

OPEN: (a) the `SchemeP1Chart` of `X_σ`; (b') `KaehlerTraceChart` for it, i.e. `Ω_B = 𝔇_{B/ℂ[x]}⁻¹ dx`.
`arakelovAlgebraicSerreDualityRank_proof` (unconditional) is NOT provided.

## Claude worker A06 M4, 2026-10-31: FRR's statement from `π_* omegaAdj ≅ Hom(π_* 𝒪, ω_{ℙ¹})`, no chart triviality of `ω`

Proved (axioms [propext, Classical.choice, Quot.sound]; receipt
`verification/universal_weierstrass/RECEIPT_2026-10-31_A06M4_dual_chart.txt`, audit
`Verification/DeligneA06M4Audit.lean`):
* `A06.ComplexFibreDualChart`, `.toSerreModel`, `A06.arakelovAlgebraicSerreDualityRank_of_dualChart`
  (`Deligne/ComplexFibreDualChart.lean`): FRR's statement, verbatim, from a `SchemeP1Chart` of `X_σ`
  (finite torsion-free charts) and `ChartSections` of `omegaAdj C` against the dual side
  `(sD Ch.cover 1).s0/s1` of D4d-1's Serre data, i.e. `(π_* 𝒪)^∨ ⊗ ω_{ℙ¹}` in chart coordinates.
  The `𝒪` side (`SchemeP1Chart.unitSections`, `hr1UnitEquiv`) is constructed.
* `A06.TDH.hom01`, `ev01`, `res0`, `res1`, `res0_eq`, `res1_eq` (`Deligne/TraceDualHom.lean`):
  `Hom(π_* 𝒪, ω_{ℙ¹})` on a `P1Cover` as trace functionals (`Hom_{R[x]}(A₀, R[x])`, etc.), with
  restriction characterized by values, and its coordinates.
* `A06.ComplexFibreTraceDualChart.toDualChart`, `A06.arakelovAlgebraicSerreDualityRank_of_traceDualChart`
  (`Deligne/ComplexFibreTraceDualChart.lean`): FRR's statement from the fundamental local
  isomorphism stated as trace functionals: `Γ(W, omegaAdj) ≅ Hom(Γ(W, 𝒪), ω_{ℙ¹})` for `W = U, V, U ⊓ V`.
  On `U` the restriction is extension; on `V` it is `dy ↦ x⁻² dx`.
  This replaces M3's input, which needed frames of `omegaAdj` on both charts. That input is unsatisfiable
  in general for projections by ambient forms.

OPEN: (a) a finite projection `X_σ → ℙ¹` (the `SchemeP1Chart`); (b) `ComplexFibreTraceDualChart`
for it. `arakelovAlgebraicSerreDualityRank_proof` (unconditional) is NOT provided.

## Claude worker A06 M3, 2026-10-31: `P1Cover` and `𝒪` chart sections from a ring chart of `X_σ`

Proved (axioms [propext, Classical.choice, Quot.sound]; receipt
`verification/universal_weierstrass/RECEIPT_2026-10-31_A06M3_scheme_p1_chart.txt`, audit
`Verification/DeligneA06M3Audit.lean`):
* `A06.SchemeP1Chart` (`Deligne/SchemeP1Chart.lean`): two affine opens `U ⊔ V = ⊤` of a scheme over
  a field `k`, with `U ⊓ V = D(x) = D(y)` and `xy = 1`. The file proves `hloc0`/`hloc1`
  (localization at `x`/`y`), `inj0`/`inj1` (restriction is injective when the chart is
  torsion-free over `k[x]`), `cover : P1Cover k` (via `P1Cover.ofField`, when the charts are finite
  and torsion-free), and `frameSections` (local frames with transition `w` give `ChartSections`).
* `A06.ComplexFibreOmegaChart.toChartModel`, `A06.arakelovAlgebraicSerreDualityRank_of_omegaChart`
  (`Deligne/ComplexFibreOmegaChart.lean`): FRR's statement, verbatim, from (a) a
  `SchemeP1Chart` of `X_σ` with finite torsion-free chart rings and (b) `ComplexFibreOmegaChart`.
  Here (b) is `OmegaData` on `Ch.cover` together with frames of `omegaAdj C` on `U` and `V` whose
  transition is `Ω.w`. The `P1Cover` and the `𝒪` side are no longer inputs.

OPEN: (a) for the actual `X_σ`, i.e. a finite projection to `ℙ¹`; (b) `omegaAdj C|_{X_σ}` is
the trace dual. `arakelovAlgebraicSerreDualityRank_proof` (unconditional) is NOT provided.

## Claude worker A06 M2, 2026-10-31: `HR = Čech` on two charts, ℂ-linearly; chart model for FRR

Proved (axioms [propext, Classical.choice, Quot.sound]; receipt
`verification/universal_weierstrass/RECEIPT_2026-10-31_A06M2_two_chart_hr.txt`, audit
`Verification/DeligneA06M2Audit.lean`):
* `A06.twoChartHR1`, `A06.twoChartHR0` (`Deligne/TwoChartHR.lean`): for any scheme over `R`, any
  `𝒪_X`-module `L` and opens `U ⊔ V = ⊤` with `H¹(U, L) = H¹(V, L) = 0`,
  `HR φ L 1 ≃ₗ[R] coker(twoOpenDR)` and `HR φ L 0 ≃ₗ[R] ker(twoOpenDR)`.
* `A06.ChartSections`, `.cokerEquiv`, `.kerEquiv`, `A06.hr1Equiv`, `A06.hr0Equiv`: with
  restriction-compatible linear section identifications, `HR = coker/ker (cech2 r0 r1)`.
* `A06.moduleTrivialOn_ofIso`, `A06.complexUnitFrame` (`Deligne/ComplexFibreChartModel.lean`):
  `𝒪` pulled back to `X_σ` has a local frame on every open.
* `A06.ComplexFibreChartModel.toP1CoverModel`, `A06.arakelovAlgebraicSerreDualityRank_of_chartModel`:
  FRR's statement, verbatim, from a section-level `ComplexFibreChartModel C σ` (P1Cover, OmegaData,
  two affine opens, `ChartSections` for `𝒪` and `omegaAdj C`). The `HR = Čech` part is no longer an input.

OPEN: constructing `ComplexFibreChartModel C σ` (finite projection, section rings, `OmegaData` for
`omegaAdj C`). `arakelovAlgebraicSerreDualityRank_proof` (unconditional) is NOT provided.

## Claude worker A06 M1, 2026-10-31: rank Serre duality on `P1Cover`; conditional bridge to FRR

Proved (axioms [propext, Classical.choice, Quot.sound]; receipt
`verification/universal_weierstrass/RECEIPT_2026-10-31_A06M1_p1cover_serre_rank.txt`, audit
`Verification/DeligneA06M1Audit.lean`):
* `IsQIso.cohH0Equiv`, `IsQIso.cohH1Equiv` (`Deligne/QIsoCohomology.lean`): `H⁰`, `H¹` of a
  two-term quasi-isomorphism, any ring.
* `SerreData.finrank_h0_dual_eq_h1`, `SerreData.finrank_h1_dual_eq_h0` (`Deligne/SerreRank.lean`):
  over a field, `h⁰(L') = h¹(L)` and `h¹(L') = h⁰(L)` from `D.duality`.
* `RR.P1C.p1Cover_finrank_h1_eq_h0_omega`, `..._h0_eq_h1_omega`, `..._h1_unit_eq_h0_omega`,
  `..._h0_unit_eq_h1_omega` (`Deligne/P1CoverSerreRank.lean`): on `C : P1Cover k`, `k` a field,
  `ω = L_w` from `OmegaData`, `dim H¹(L_t) = dim H⁰(ω ⊗ L_t⁻¹)`, `dim H⁰(L_t) = dim H¹(ω ⊗ L_t⁻¹)`,
  and the `𝒪`/`ω` cases (Čech `H⁰ = ker`, `H¹ = coker` of `cech2 (C.L t).r0 (C.L t).r1`).
* `A06.arakelovAlgebraicSerreDualityRank_of_serreModel`, `..._of_p1CoverModel`
  (`Deligne/ArakelovSerreRankBridge.lean`): FRR's `ArakelovAlgebraicSerreDualityRank` statement,
  verbatim, **conditional** on a model structure (`ComplexFibreSerreModel`,
  `ComplexFibreP1CoverModel`) of the actual `HR(X_σ, 𝒪, 1)`, `HR(X_σ, omegaAdj C, 0)`.

OPEN: constructing either model for the actual `X_σ` (two-affine cover with the `ℂ`-linear
`HR = Čech` comparison; identification of `omegaAdj C|_{X_σ}` with the trace dual of `π_*𝒪` for a
finite `X_σ → ℙ¹`). `arakelovAlgebraicSerreDualityRank_proof` (unconditional) is NOT provided. The
relative statement (target 3) is not started. See `docs/DELIGNE_FORMALIZATION_STATUS.md`, section A06.
## Deligne workers wN and wK pushed onto the drr merge, 2026-10-31

* wN (N07/N12/N13, `RequestProject/Deligne/Noether/*`): 17 commits rebased onto 42ae5d1ba and
  pushed as 2e4d68ad6. All 40 modules rebuilt (exit 0); 15 audits exit 0; 196/196 axiom reports
  within [propext, Classical.choice, Quot.sound]; no sorry/admit/axiom/unsafe/implemented_by/
  native_decide. No fixes needed.
* wK (N05/N06 Koecher, `RequestProject/Siegel/*`): rebased onto 2e4d68ad6 and pushed as
  76d94cbba. All 24 modules rebuilt (exit 0); 2 audits exit 0; 26/26 axiom reports within the same
  set; scan clean. Conflict in `docs/FALTINGS_NOETHER_MODULI_ROWS.md` resolved as wN's version
  with only the N05/N06 section taken from wK.
* `docs/consumer_patches/*.lean` stay uncompiled by design.


## Merge of `codex/drr-branch` (d8bde1b3f), 2026-10-31

`origin/codex/drr-branch` is merged into this branch (one `--no-ff` merge commit, first parent
f37d4a427). Shared infra follows drr's Core/facade split; DRR conflicts follow the plan's rules
(M for AffineChartSections, NormLineTensor, Insertion; D for ArithmeticDRRIsometry_Lemma5; hand
union for ArithmeticDRRIsometry). Post-merge fixes: two local heartbeat bounds
(P1CanonicalAugmentationNormalization, ArithmeticSerreModelTraceComparison),
IsometryDegreeBridgeCounterexample made a `module`, and three kernel audits (S6Audit,
InsertionMaps/KernelAudit, CurveInsertionMapsAudit) now select the Core modules that hold the
moved declarations. Waves 1-4 (112/1047/337/249 targets) are green apart from 25 recorded
pre-existing failures and their dependents; 43 axiom reports (drr_curve family, DRR headline,
FRR-consumed names) are within [propext, Classical.choice, Quot.sound]. Receipt:
`verification/merge-drr-2026-10-30/RECEIPT.txt`. FRR-consumed paths and names are unchanged.
`handoff/jorgenson-omegaadj-kaehler/` is removed (adopted by Jorgenson).

## Claude worker J MT7f, 2026-10-30: `sDiv` base-change data; `sStepW_bc` (handoff)

New module `Deligne/BCSDiv`. **General.** It provides `c₀ = prodRight`, `c₁ = refl`, `hι0`, `hι1`,
`eVs` with `heVs`, and the window models over `R` and `S`. It also proves **`sStepW_bc`**, which is
`stepW_bc` for the step along `div σ`. Still open: identifying the cast form with `lamBCEquiv`.
The blocker is instance paths through the `abbrev` `C.L`; the details and two routes are in the
status doc (MT7f) and in `docs/handoff_J/`. Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_MT7f_sdiv_bc_data.txt` (21 reports).

## Claude worker K K3 and handoff, 2026-10-30: G's rescaling lemma

New module `Deligne/SerreInvRescale` (status doc, "Worker K K3", "Worker K handoff"). **General**:
`var2Pr_trans_smul` (`var2Pr (sL ≫ c) = var2Pr sL ≫ c⁻¹`), `mDetDual_trans_smul`, and
`resp762_rescale`/`resp761_rescale` (`Resp76x` for `s` and `s ≫ c` forces `c² = 1`: tied Serre inputs
are necessary). Serre involutivity/multiplicativity and `ε² = 1` remain open (handoff). Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_K3_serre_rescale.txt` (10 reports,
`[propext, Classical.choice, Quot.sound]`).

## Claude worker K K2, 2026-10-30: disjoint moving sections after twisting

New module `Deligne/SymmAvoid` (status doc, "Worker K K2"). **General**, any commutative ring:
`exists_disjoint_mov` (moving lemma with avoidance), `exists_disjoint_pair` (pairs for `(w xⁿ, t xᵐ)`),
`isDeligneSymm_unique_of_mov`, `isDeligneSymm_eq_prSymmDeg` (uniqueness with no disjoint-pair hypothesis
on those pairs). For untwisted `(w, t)` the uniqueness is false with the present `IsDeligneSymm`
(`isEmpty_movSec_of_degL_neg`). Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_K2_disjoint_pairs.txt` (7 reports,
`[propext, Classical.choice, Quot.sound]`).

## Claude worker K K1, 2026-10-30: the "canonical up to sign" rows restated with Deligne's symmetry

New modules `Deligne/SymmCanonGen`, `SymmCanonGDiv`, `SymmCanonP1` (status doc, "Worker K K1"; sign-audit
table updated row by row). `thetaBetaDeg`, `thetaVar2P1Deg`, `mDetMulDeg`, `mPrDualDeg`, `pairDetDiffDeg`,
`pairDetDiffGenDeg` use the graded swap (`= prSymmDeg` on `P1Cover`s), each proved equal to the old
isomorphism followed by its `(−1)^{deg}` sign. Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_K1_symm_canon.txt` (20 reports,
`[propext, Classical.choice, Quot.sound]`).

## Claude worker J MT7e, 2026-10-30: `stepW_bc` (base change of a divisor step)

New modules `Deligne/BCStepW0`, `Deligne/BCStepW`. **General.** `GDivBC.stepW_bc` is proved, with
`stepW_bc_left` and `stepW_bc_right`, the seven one-arrow lemmas, `gStep_trE`, `extApp` and the
instance shortcuts. It elaborates under the default limits. The method is `local irreducible gStep`,
unification-produced arguments, `extApp` and `Eq.trans` chains (status doc MT7e). Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_MT7e_stepW_bc.txt` (17 reports).
## Claude worker E MT7d, 2026-10-30: `castLam` bridge; named steps for base change (handoff)

New module `Deligne/BCStepCast`. **General.** `castLam`, `castLamT`, `GDivStep.stepW_cast`,
`stepW_symm_cast` (resolves the `CBun.lam`/`detCx` instance clash); `GDivBC.hBc`, `hB'c`,
`stepBC`, `stepBC'`, `stepS'`, `stepS`. `stepW_bc` still open (per-declaration heartbeat budget;
handoff in the status doc and `docs/handoff_E/stepW_bc_wip.lean.txt`). Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_MT7d_steps_cast.txt` (11 reports).
## Claude worker F F4, 2026-10-30: base change of `I c²` additivity

New modules `Deligne/Ic2BCLines`, `Ic2BC`, `VecBundleIc2BC` (status doc, "§9 inputs", F4). All **general**.
- `BC.compat_ic2Add`: `ic2Add aS` is compatible with `ic2Add a` along C's base-change maps
  (`ic2BC`, `pairLineBC`) whenever `aS` is compatible with `a`. `BC.ic2Add_isoBC`: it is the
  unique base change. Line lemmas: `compat_tH`, `compat_cancO`, `compat_compL`, `compat_tP`,
  `compat_arrowCongr`, `compat_mulEquiv`.
- Bundles: `lamBCL_isBaseChange`, `SES.compat_lamAdd`, `SES.ic2Add_baseChange(_flat)`.
Receipt `verification/universal_weierstrass/RECEIPT_2026-10-30_F4_ic2Add_basechange.txt`
(25 reports: 21 `[propext, Classical.choice, Quot.sound]`, 4 `[propext, Quot.sound]`).

## Claude worker I I1, 2026-10-30: `OmegaData` from a principal trace dual; top-level `drr_curve`

New modules `Deligne/OmegaPrincipalChart`, `OmegaPrincipalLoc`, `OmegaPrincipal`,
`OmegaPrincipalInst`, `DRRCurve`. **General:** `OmegaData.ofPrincipal` builds `OmegaData` from
`PrincipalTraceDual C` (trace dual of `π_*𝒪_X` free of rank one on each chart, ratio `w` on the
overlap); perfectness on the overlap is proved from chart-0 principality and freeness. MG1's
`omega`, RR7's `selfOmega`, MG2's `wOmega`, MG6's `hypOmega` are proved equal to `ofPrincipal` of
constructed `PrincipalTraceDual`s. **`drr_curve`** (Theorem 9.9(iii) for rank-`n` chart bundles
on a `P1Cover`, hypotheses: principal trace dual and Mumford) with 9.9(i)/(ii), theta form, and
instances `drr_curve_P1`, `drr_curve_weierstrass` (hypothesis-free), `drr_curve_hyp` (Mumford
only). Receipt `verification/universal_weierstrass/RECEIPT_2026-10-30_I1_drr_curve.txt` (39
reports). Open: base change of `drr_curve`, Mumford for `g ≥ 2`, canonicity of `μ`.
## Claude worker E MT7c (partial), 2026-10-30: comparison data for base change of a divisor step

New module `Deligne/BCStepData` (`BC.GDivBC`). **General.** Base-changed window `fS`, models
`hF'bc`/`hFbc`, `S ⊗ fpP0 ≃ fpP0_S` (`e0'`, `e0`), sequence compatibilities `hi0`, `hπ0`, `eT`: the
hypotheses of `gStep_tr`. **Open:** the assembled `stepW_bc` (and so `fstep`/`presElt`/`canonBiadd`
base change); blocker recorded in the status doc (MT7c). Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_MT7c_step_bc_data.txt` (11 reports).
## Claude worker G, 2026-10-30: audit of the ungraded symmetry in downstream results (docs only)

Status doc, "audit of the ungraded symmetry".

*Assumption.* Deligne's symmetry is `(−1)^{deg·deg}·prComm`; that identification and the degree
function are unproved. Under it:
- The 9.9(iii) assemblies are unchanged: `var2Pr`, `rr12*` and `hypRR12`.
- The fourth-power theta forms are unchanged, and so are `thetaGamma`/`p1Mumford`.
- `thetaBeta` and `thetaVar2P1` change by `(−1)^{g−1}`.
- `mPrDual` changes by `(−1)^{deg L}`; `mDetMul`, `pairDetDiff` and the `GDiv` difference form
  change by degree products.

All of these remain isomorphisms; only canonicity is affected.

*Not started (handoff in the status doc):*
- the degree function;
- `prSymm` = Deligne's symmetry, via Weil reciprocity on `P1Cover`;
- the Serre compatibility steps.

## Claude worker G, 2026-10-30: paper-level ledger (curves only); Problems 2.1–2.2 ledger

Status doc, top: one row per numbered section of the paper (§1–§11), marked general / instances
/ open / analytic (Jorgenson) / out of scope (curves only, for `N ≥ 2`). Problems 2.1–2.2 ledger:
what each item asks and which curve parts the branch proves:
- 9.9 conditional on Mumford on `P1Cover`;
- unconditional on `ℙ¹_R` and the Weierstrass family;
- hyperelliptic covers conditional on Mumford;
- theta form, fourth power only.

The problems themselves stay open. Documentation only; no new Lean.

## Claude worker H handoff, 2026-10-30

H3a (degree) and H3b (Deligne's symmetry) are receipted and pushed. Steps 1 (Serre involutivity,
multiplicativity) and 2 (`ε² = 1`) are **not started**; status doc "Worker H handoff" gives the
precise targets and the missing infrastructure.

## Claude worker H H3b, 2026-10-30: Weil reciprocity on `P1Cover`s; Deligne's symmetry

New modules `Deligne/SymmLocal`, `Deligne/SymmSwap`, `Deligne/SymmDeligne`, `Deligne/SymmP1`
(status doc, "Worker H H3b"; sign-audit table status column updated).

**General**, every `P1Cover` over a connected base:
- `localSymbol`, `commΔ_coprime`: Weil reciprocity in determinant form (the local symbol).
- `prComm_dSymb`: `prComm ⟨σ,τ⟩ = (−1)^{deg σ deg τ} ⟨τ,σ⟩` for disjoint moving sections.
- `prSymm_isDeligneSymm`: S8a's `prSymm` with true degrees is Deligne's symmetry
  (`IsDeligneSymm`, unique given one disjoint pair).

**Regressions (`ℙ¹_R`):** `p1_prComm_symbE` (agrees with D3's `weil_reciprocity`),
`p1_prSymmDeg_O1` (`−1` on `⟨𝒪(1),𝒪(1)⟩`).

**Open:** a disjoint pair of moving sections for every `(w, t)`; restating the "canonical up to
sign" rows with `prSymmDeg`.

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-30_H3b_deligne_symmetry.txt` (20 reports,
standard axioms).

## Claude worker H H3a, 2026-10-30: the degree of `L_u` on `P1Cover`s

New modules `Deligne/Degree`, `Deligne/DegreeHyp` (status doc, "Worker H H3a").

**General**, every `P1Cover` over a connected base:
- `model_euler_eq`, `CBun.eulerChar_eq_of_model`: `χ` of a perfect model is model-independent.
- `degL u = χ(L_u) − χ(𝒪)`; `degL_mul`: `deg(ab) = deg a + deg b`; `degL_xU_zpow`: `deg L_{xᵏ} = k·d`.

**Regressions:** `degL_self` (`ℙ¹_R`: `deg L_{xᵏ} = k`), `hyp_degL_omega` (hyperelliptic, every `g`:
`deg ω = 2g − 2`).

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-30_H3a_degree.txt` (14 reports,
standard axioms).

## Claude worker G S76a, 2026-10-30: (7.6) on the pairing side in `C.pr` form

New module `Deligne/Sec76Pair` (status doc, "Worker G S76a").

**General**, on every `P1Cover` with `ω = L_w`:
- `mPrMul`: (7.6.1) on the pairing side, for all chart-trivial `L_a`, `L_b`.
- `mPrDual`: (7.6.2) on the pairing side, for all chart-trivial `L_t`.
- `prBiadd2`: second-slot biadditivity.

**Stated, not proved:** `Resp761` and `Resp762`, the compatibility of (7.5.1) = `var2Pr` with
(7.6), up to sign.
- Proved: `resp761_unit` and `resp762_unit`, compatibility up to *some* unit.
- Open: `ε² = 1`. It needs Serre duality inputs that are multiplicative and involutive, and
  coherence of biadditivity between the two slots.

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-30_S76a_pairing_76.txt` (8 reports,
standard axioms).

## Claude worker G S8a, 2026-10-30: §8 for curves — the 8.4 sign and (8.1.1) in `C.pr` form

New module `Deligne/Sec8Curve` (status doc, "Worker G S8a" and the §8 ledger). **General**
on every `P1Cover`:
- `prComm_self`: the branch's symmetry `prComm` is the identity on `⟨L_t, L_t⟩`, so it is not
  Deligne's symmetry when `deg L` is odd.
- `prSymm`/`prSymm_self`: `(−1)^{mn}·prComm` gives `(−1)^n` on the diagonal; the degrees are
  supplied by the caller.
- `prDiv`: `⟨L_w, L_t⟩ ≃ N_{div σ}(L_t)`.
- `prSymb_mul`: (8.1.1) for `N = 1`, `⟨σ, f m⟩ = N_D(f)⟨σ, m⟩`.

The correct 8.4 exponent is derived: `n = ∫c¹(Lᵢ)∏_{k≠i,j}c¹(L_k)`, which is `deg L` for curves.
Still open: identifying `prSymm` with Deligne's symmetry, which needs Weil reciprocity on a
general `P1Cover`. `N ≥ 2` is out of scope (curves only).
Receipt `verification/universal_weierstrass/RECEIPT_2026-10-30_S8a_sec8_curves.txt` (7 reports,
standard axioms).

## Claude worker F F3, 2026-10-30: `detSES_assoc` name clash fixed

B's `detSES_assoc` (`Deligne/VecBundleAssoc`) is renamed `detSES_assocFilt3`, so `StepComp` and
`VecBundleAssoc` now import together (`Verification/DeligneF3Audit.lean`). Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_F3_detSES_assoc_rename.txt` (7 rebuilt modules,
7 reports, standard axioms).

## Claude worker F F2, 2026-10-30: base change of `SES` of bundles and of `lamAdd`

New modules `Deligne/VecBundleSESBC`, `VecBundleSESBCLam` (status doc, "§9 inputs", F2). All **general**.
- `SES.baseChange S SE hS' hS hS''` (flat charts of `E''`); `SES.Model.bc σ hm' hm'' hσ`
  (`CxSES.baseChange`, compatibilities through `TensorProduct.prodRight`).
- **`SES.lamAdd_baseChange`**: `lamBC (SE.lamAdd.symm (φ' ⊗ φ'')) =
  (SE.baseChange …).lamAdd.symm (lamBC φ' ⊗ lamBC φ'')`, given one model `σ` whose base change
  stays a quasi-isomorphism; `SES.lamAdd_baseChange_flat` (flat `E(U₀₁)`). `SES.lamAdd_symm_tmul`.
- Open: `ic2Add` base change (there is no base change of the `ic2` lines yet).
Receipt `verification/universal_weierstrass/RECEIPT_2026-10-30_F2_ses_basechange.txt`
(8 reports: 7 `[propext, Classical.choice, Quot.sound]`, 1 `[propext, Quot.sound]`).

## Claude worker E MT7b, 2026-10-30: fibre-product models of isomorphic windows; `S ⊗ A/s`; moving sections on `C_S`

New modules `Deligne/BCFp`, `Deligne/BCMov`. **General.** `fpEquivOf` (a model with `P¹ ≃ Rᵏ` is
isomorphic to the fibre-product model of the transported window; gives `S ⊗ fpP0 ≃ fpP0_S`),
`gStep_symm_changeB/'`, `gStep_compIso`, `qBC : S ⊗ A/s ≃ₐ (S ⊗ A)/(1 ⊗ s)`, `P1CoverBC.movBC`.
Receipt `verification/universal_weierstrass/RECEIPT_2026-10-30_MT7b_fp_quot_movsec.txt`
(12 reports).

## Claude worker D MG7, 2026-10-30: isomorphisms of `P1Cover`s; §8 ledger draft (handoff)

New module `Deligne/MonogenicCoverIso`. General: `CoverIso` (algebra isos intertwining `ρ₀, ρ₁`),
`lamIso` (`λ(L_u) ≃ λ(L_{φu})` by `modelIso`), `prIso` (`pairDet`), `MonoData.bcCoverIso`
(base change of monogenic covers). Status doc: §8 ledger draft and handoff (`N = 1` reductions
proved via §6/§7 machinery; `N ≥ 2` and the 8.4 sign open).
Receipt `verification/universal_weierstrass/RECEIPT_2026-10-30_MG7_cover_iso.txt` (5 reports,
standard axioms).

## Claude worker D MG6, 2026-10-30: hyperelliptic curves of every genus

New module `Deligne/MonogenicHyperelliptic`. `hyp g f hf : MonoData R` for `y² = f(x)`,
`deg f ≤ 2g+2`, chart at infinity `y'² = reflect (2g+2) f`, `y' = x^{-(g+1)}y`; `hypOmega`
(`ω = L_{x^{g−1}}`); `hypRR12`, `hypTheta`, `hypThetaOdd`: 9.9(iii) and the theta form for every
genus with **only Mumford as hypothesis** (not constructed for `g ≥ 2`).
Receipt `verification/universal_weierstrass/RECEIPT_2026-10-30_MG6_hyperelliptic.txt`
(9 reports, standard axioms).
## Claude worker F F1, 2026-10-30: the `3 × 3` horseshoe; associativity of `lamAdd` on bundles

New modules `Deligne/VecBundleHorseshoeData`, `VecBundleHorseshoeQIso`, `VecBundleSESData`,
`VecBundleFilt3`, `VecBundleFilt3Assoc`, `VecBundleFilt3Regroup` (status doc, "§9 inputs", F1).
All **general**.
- `hs_isQIso`: the horseshoe `P' ⊕ P''` on **any** lift data `(ℓ₀, ℓ₁, h, k)` is a
  quasi-isomorphism; `exists_hs_data`; `SES.HsData`, `SES.Model.ofData`.
- `Filt3Compat` (chartwise compatibility of `S12`, `S23`, `S13`, `SF`); **`ModelFilt3.exists`**
  (closes VB5's open item). B's plan works without a five lemma: `σF` is the horseshoe of `SF`
  on the lift data of `S23` pushed to `F` (`Filt3Compat.dataF`).
- **`SES.lamAdd_assoc`** (Deligne 4.3(d) for (11.1.3) on the given models, as an equality of
  equivalences `E₃.lam ≃ E₁.lam ⊗ (L₂.lam ⊗ L₃.lam)`); **`Filt.lam_regroup`**;
  `SES.lamAdd_eq_any` (`lamAdd` on a model over any models).
Receipt `verification/universal_weierstrass/RECEIPT_2026-10-30_F1_filt3_horseshoe_assoc.txt`
(35 reports: 23 `[propext, Classical.choice, Quot.sound]`, 12 `[propext, Quot.sound]`).

## Claude worker D MG5, 2026-10-30: `MonoData.cover` commutes with `P1Cover.baseChange`

New modules `Deligne/MonogenicBCData`, `MonogenicBCPoly`, `MonogenicBCOverlap`, `MonogenicBC`.
General: `MonoData.bc` (polynomials base changed; `hrel` via `subst_F0`); `S`-algebra isomorphisms
`bcIso0/1/01 : (D.cover.baseChange S).Aᵢ ≃ₐ[S] (D.bc S).cover.Aᵢ` carrying C's coordinates to
the power-basis ones, intertwining `ρ₀`, `ρ₁`, `x₀`, `y₁`; `bc_g`.
Receipt `verification/universal_weierstrass/RECEIPT_2026-10-30_MG5_monogenic_basechange.txt`
(18 reports, standard axioms).
## Claude worker E MT7a, 2026-10-30: the generic divisor step, its naturality and base change

New modules `Deligne/BCStepNat`, `Deligne/BCStep` (namespace `ArithCoh.Deligne.BC`). **General.**
`gStep` (generic `modelIso ∘ detSES⁻¹ ∘ (modelIso ⊗ detConcT)`), `GDivStep.stepW_eq_gStep` (`rfl`),
`gStep_tr` (naturality under isomorphic data), `gStep_bc` (base change), with `detSES_tr`,
`modelIso_tr`, `bcDet_detConcT`. No heartbeat options. Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_MT7a_generic_step_bc.txt` (14 reports).

## Claude worker D MG4, 2026-10-30: polynomial identity; literal `Θ = Tr(·/∂F₀)`; `η = Θ dz`

New modules `Deligne/MonogenicDeriv`, `MonogenicEta`. General: `subst_F0`
(`F₀(x, xᵐY) = x^{m(n+1)}F₁(Y)`, derived from `hrel`), `rho0_derivative`, `theta_trace0`
(`Θ(∂F₀ · z) = Tr z`). Instance: `wRes_eq_theta` (D4b-2b's `η`-pairing is `Res(Θ(·) dz)`).
Receipt `verification/universal_weierstrass/RECEIPT_2026-10-30_MG4_deriv_eta.txt` (7 reports,
standard axioms).

## Claude worker D MG3, 2026-10-30: Euler's trace formula

New module `Deligne/MonogenicTrace`. General: `trace_eq_ell` (`Tr_{A/B}(z) = ℓ(f′(r) z)` for
`B[X]/(f)`, `f` monic, any commutative ring), `derivative_eq_sum`, `repr_eq_ell_mul_eps`;
`MonoData.theta_trace` (`Θ(∂F₁ · z) = x^{-mn} Tr(z)`). Not formalized: `ρ₀(∂F₀) = x^{mn}∂F₁`.
Receipt `verification/universal_weierstrass/RECEIPT_2026-10-30_MG3_euler_trace.txt`
(4 reports, standard axioms).

## Claude worker D MG2, 2026-10-30: Weierstrass family as a monogenic `P1Cover`; unconditional 9.9(iii)

New module `Deligne/MonogenicWeierstrass`. `wData W` is D4c-3's `y`-line projection as a
`MonoData` (`yPoly`/`zPoly`, `m = 1`); its restrictions are `resY`/`resZ` by `rfl`. `wOmega`:
`ω = L_1`. `wLamMono`: `λ(𝒪)` of the cover `≃ rrLamO (weierstrassData W)` by `modelIso`.
`wRR12Mono`, `wRR12Vec` (B's actual bundles), `wThetaMono`: Theorem 9.9(iii) and the theta form
for the Weierstrass family **with no hypotheses** (instance only), via C's `wMumford`.
Receipt `verification/universal_weierstrass/RECEIPT_2026-10-30_MG2_weierstrass_monogenic.txt`
(10 reports, standard axioms).
## Claude worker C MT6d, 2026-10-30: base change of the pairing lines

New module `Deligne/PairBaseChange`: `BC.pairBC`, `P1Cover.prBC` (`S ⊗ ⟨L_a, L_t⟩ ≃ ⟨·,·⟩_{C_S}`).
**General.** `canonBiadd` base change: reduced to `GDiv`/`fpP0` base change (status doc); not
done. Receipt `verification/universal_weierstrass/RECEIPT_2026-10-30_MT6d_pairing_basechange.txt`
(3 reports).

## Claude worker C MT6c, 2026-10-30: `λ(L_u)` commutes with base change on a `P1Cover`

New module `Deligne/LamBaseChange`: `lamBCEquiv : S ⊗ λ(L_u) ≃ λ(L_{1⊗u})` (B's `bcDet` +
`modelIso`, flat Čech base change). **General.** Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_MT6c_lambda_basechange.txt` (8 reports).

## Claude worker D MG1, 2026-10-30: monogenic covers and `OmegaData` with `Θ = Tr(·/∂F₀)`

New modules `Deligne/MonogenicAlg`, `MonogenicCover`, `MonogenicOmega` (namespace
`ArithCoh.Deligne.Mgc`). General: Euler's dual basis `ell_pow_mul_eps` and perfectness
`delta_bijective` for `B[X]/(f)`, `f` monic, any commutative ring; `MonoData.cover : P1Cover R`
from `F₀` over `R[x]`, `F₁` over `R[y]`, `r₁ = x^{-m} r₀`, transition `diag(x^{-mi})` derived;
`MonoData.omega : OmegaData` with `ω = L_{x^{mn−2}}`; `rr12Mono`, `thetaMono` (only Mumford
remains). Not formalized: the trace identity `Tr = ℓ(f′ ·)`.
Receipt `verification/universal_weierstrass/RECEIPT_2026-10-30_MG1_monogenic_omega.txt`
(14 reports, standard axioms).
## Claude worker C MT6b, 2026-10-30: `P1Cover.baseChange`

New module `Deligne/P1CoverBaseChange`: the base change `C_S` of a curve finite over `ℙ¹_R`
(**general**), `unitBC`. Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_MT6b_p1cover_basechange.txt` (11 reports).

## Claude worker C MT6a, 2026-10-30: `Hom` base change for projective sources; `bcDet` is a base change

New module `Deligne/BaseChangeHom`: `homMap_isBaseChange` (finite projective source, via
`isBaseChange_of_retract`), `extBCR_isBaseChange`, `bcDetL`/`bcDetL_isBaseChange`. **General.**
Receipt `verification/universal_weierstrass/RECEIPT_2026-10-30_MT6a_hom_bcdet.txt` (6 reports).

## Claude worker C MT5, 2026-10-30: base change of lines and of `MumfordIso`

New modules `Deligne/BaseChangeLines`, `Deligne/BaseChangeMumford` (`ArithCoh.Deligne.BC`), all
**general**: `tensorMap_isBaseChange`, `powMap_isBaseChange` (`S ⊗ A^{⊗n} ≃ (S ⊗ A)^{⊗n}`),
`homMap` (Hom base change; `IsBaseChange` for free finite source via Mathlib), `isoBC` /
`compat_unique`, `compat_smul`, `rigid_bc`, `mumfordBC` (`MumfordIso.baseChange`) with
`mumfordBC_unique`. Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_MT5_basechange_lines.txt` (18 reports).

## Claude worker C MT4, 2026-10-30: rigidity of the Mumford instances

New module `Deligne/MumfordRigidity`. General: `RR.iso_eq_unit_smul`, `RR.iso_eq_or_neg` (two
isomorphisms of lines differ by a unit; by `±1` if the base has units `±1`). Instances:
`univ_wMumford_unique`, `wMumC2_unique_of_units` (universal Weierstrass over `ℤ[a]`);
`mumford_family_rigid`, `wMumford_family_rigid` (base-change-compatible families are
`± wMumford`, one sign; `wMumford_baseChange` shows the hypothesis holds for `wMumford`);
`p1Mumford_unique_int` (`ℙ¹_ℤ`). Not proved: base change of `p1Mumford` along `ℤ → R`.
Receipt `verification/universal_weierstrass/RECEIPT_2026-10-30_MT4_mumford_rigidity.txt`
(13 reports, standard axioms).

## Claude worker C MT3, 2026-10-30: `lam0Equiv` name clash fixed

D4c-2's `ArithCoh.UniversalWeierstrass.lam0Equiv` (`Deligne/WeierstrassTwist.lean`) is renamed
`lam0EquivDeligne`; `LambdaCompare.lean`'s `lam0Equiv` keeps its name. Consumer
`Verification/DeligneD4c2Audit.lean` updated. The two modules now import together.
Receipt `verification/universal_weierstrass/RECEIPT_2026-10-30_MT3_lam0Equiv_rename.txt`
(19 reports, standard axioms; includes the D4c-2 audit rerun).

## Claude worker C MT2, 2026-10-30: genus 0, `λ(𝒪)^{⊗12} ≃ ⟨ω, ω⟩` on `ℙ¹_R`

New module `Deligne/MumfordP1`. `P1Cover.selfLam`: `λ(L_{xⁿ})` on `P1Cover.self` is the Laurent-model
`λ(𝒪(n))` (`modelIso` with `laurentP`). `P1Cover.p1Mumford : RR.MumfordIso R λ(𝒪) ⟨ω,ω⟩`
(`ω = θ² = L_{x⁻²}`) from the standard trivializations and `thetaGamma`; `p1ThetaMumford`
leaves only (7.5.1) for `θ = 𝒪(−1)` as a hypothesis. **Instance only.** Agreement with
Mumford's canonical isomorphism (up to sign) is not proved.
Receipt `verification/universal_weierstrass/RECEIPT_2026-10-30_MT2_p1_mumford.txt` (11 reports,
standard axioms).
## Claude worker B VB5, 2026-10-30: associativity (Deligne 4.3(d)) and filtrations

New modules: `Deligne/VecBundleAssoc`, `VecBundleFilt` (status doc, "§9 inputs").
- `detSES_assoc`, `detSESK_assoc`: for a filtration `A ⊂ B ⊂ D` of perfect complexes
  (`CxFilt3`), the two isomorphisms `det A ⊗ det C ⊗ det E ≃ det D` agree (up to `castCx`).
  The Koszul signs of `detSESK` agree exactly (`ring`). **General.**
- `RRBunModel.Filt E Ls`, `Filt.lam : E.lam ≃ lamList Ls`: `λ(E) ≃ ⊗ λ(Lᵢ)` along a filtration,
  the iterate of `SES.lamAdd` (`Filt.lam_step`). `ModelFilt3.assoc_tmul`: associativity of
  (11.1.3) on a three-step filtration of models. **General.**
- Open: the existence of a `ModelFilt3` for every three-step filtration of bundles. Without
  it, regrouping steps in `Filt.lam` is not yet proved independent.
Receipt `verification/universal_weierstrass/RECEIPT_2026-10-30_VB5_assoc_filtrations.txt` (11 reports).

## Claude worker B VB4, 2026-10-30: Theorem 9.9(iii) for actual rank-`n` bundles; `π_*` on `P1Cover`; base change of `lamAdd`

New modules: `Deligne/VecBundleP1Mat`, `VecBundleP1`, `VecBundleRR`, `VecBundleAddBC` (status doc, "§9 inputs").
- `P1Cover.vbm G`, `vbm_mul`, `vbm'_mul`, `vco_r0`, `vco_r1`: `π_*` of the rank-`n` bundle with
  transition `G ∈ GL_n(A₀₁)` is the vector bundle on `ℙ¹_R` with transition matrix `vbm G`.
  **General.**
- `P1Cover.vbun G G' h h' : VBun R C.A0 C.A1` (window model of D4d-1). `P1Cover.detBun = L_{det G}`, with
  `topWedge_transition` (`⋀ⁿ G` acts on `e₁ ∧ … ∧ eₙ` as `det G`). **General** (connected base).
- `RR.P1C.rr12Vec Ω G G' h h' μ`: 9.9(iii) with `λ(E) = E.lam`, rank `E.rk`, and `det E`
  constructed. **General** given `OmegaData` and Mumford.
- `RR.P1C.rr12VecP1 G G' h h'`: hypothesis-free 9.9(iii) for every rank-`n` chart bundle on `ℙ¹_R`.
  **Instance.**
- `detSESK_baseChange`, `SES.Model.add_baseChange`: additivity commutes with base change on
  models. **General.**
Receipt `verification/universal_weierstrass/RECEIPT_2026-10-30_VB4_vector_bundle_rr12.txt` (18 reports).

## Claude worker B VB3, 2026-10-30: additivity (9.7.9) of `I c²` on extensions

New modules: `Deligne/VecBundleIc2Lines`, `VecBundleIc2`, `VecBundleIc2Bun` (status doc, "§9 inputs").
- `RR.ic2Add a : ic2 R λE λO λD (r'+r'') ≃ (ic2 R λE' λO λD' r' ⊗ ic2 R λE'' λO λD'' r'') ⊗ pairLine R λO λD λD' λD''`,
  `pairLine = Hom(λD' ⊗ λD'', λD ⊗ λO)` = D3b-1's `pairDet`. Exponent `+1`, checked by the
  virtual-class computation `Ic²(E) − Ic²(E') − Ic²(E'') = ⟨det E', det E''⟩`. **General.**
- `RR.ic2Add_nat`: natural in `λE, λE', λE''` (compatible with `a`) and the three determinant
  lines, via A's `ic2Map` (whole equivalences). **General.**
- `RRBunModel.SES.ic2Add` (`= ic2Add SE.lamAdd`, Koszul sign from `detSESK`) and
  `SES.ic2Add_indep` (independent of every model). **General.** `D ≅ D' ⊗ D''`, `D = det E` are
  the caller's identification, as in `RRChart`.
Receipt `verification/universal_weierstrass/RECEIPT_2026-10-30_VB3_ic2_additivity.txt` (17 reports).

## Claude worker B VB2, 2026-10-30: `λ(E) ≅ λ(E') ⊗ λ(E'')`, independent of all models

New modules: `Deligne/VecBundleAdd`, `VecBundleSum`, `VecBundleAddIndep` (status doc, "§9 inputs").
- `RRBunModel.SES E' E E''`: a chartwise short exact sequence of bundles; `SES.cech`.
- `SES.Model m' m''`, a model of the sequence; `SES.exists_model` (horseshoe);
  `SES.Model.add` (`detSESK⁻¹`); `SES.lamAdd : E.lam ≃ₗ[R] E'.lam ⊗[R] E''.lam`.
- `SES.Model.add_indep`: the comparisons of all three `λ`'s intertwine any two models of the
  sequence, over any models of `E'`, `E''`. `SES.lamAdd_eq`: any model computes `lamAdd`.
  Proof: strict maps into a sum model (`Model.sum`, `SES.Model.sum`) and `detQ_detSESK`.
**General.** Receipt `verification/universal_weierstrass/RECEIPT_2026-10-30_VB2_lambda_additivity.txt`
(18 reports, standard axioms).

Open: base change of `lamAdd`; filtrations with associativity; `π_*` on `P1Cover`.

## Claude worker B VB1, 2026-10-30: rank-`r` bundles, model independence, Koszul-corrected `detSES` naturality

New modules: `Deligne/VecBundle`, `VecBundleChart`, `VecBundleHorseshoe`, `VecBundleSESAux`,
`VecBundleSESNat`, `VecBundleSESPush`, `VecBundleSESSign`. Details and Lean shapes:
`DELIGNE_FORMALIZATION_STATUS.md`, section "§9 inputs".

- `RR.RRBunModel` (A's interface) is the rank-`r` bundle: `RRBunModel.cmp`, `cmp_trans`,
  `cmp_baseChange` (λ is model independent and commutes with base change); `VBun` adds chart
  frames `A_i^r ≅ E(U_i)`; `CBun.toVBun` (line bundles, `λ` unchanged by `rfl`);
  `RRBunModel.ofCech` (Mumford's universal model for flat Čech data). **General.**
- `exists_horseshoe`: compatible models for `0 → C' → C → C'' → 0`. **General.**
- `pushQ_detSES`, `detQ_detSESK`: naturality of `detSES` for quasi-isomorphisms of short exact
  sequences. D4a's `detSES` is natural only up to `(-1)^{q''₁p'₀+q'₀p''₁}`; the corrected
  `detSESK = (-1)^{p'₀(p''₀+p''₁)} detSES` is strictly natural for `detQ`. **General.**

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-30_VB1_vecbundle_detSES_naturality.txt`
(25 reports: 23 `[propext, Classical.choice, Quot.sound]`, 2 `[propext, Quot.sound]`).

Open: bundle-level `λ(E) ≅ λ(E') ⊗ λ(E'')` (next, from `exists_horseshoe` + `detSESK`), its full
model independence (zigzag of strict model maps), filtrations, `π_*` on `P1Cover`.

## Claude worker C MT1, 2026-10-30: theta inputs on `P1Cover`, genus-one Mumford on Deligne's lines

New modules: `Deligne/MumfordTheta`, `Deligne/MumfordWeierstrass`.

- `RR.MumfordIso R λO W := ⨂^12 λO ≃ W` names the type of A's Mumford input `μ`.
- `P1Cover.thetaBeta` (`⟨S,S⊗ω⁻¹⟩ ≃ ⟨S,S⟩⁻¹`) and `P1Cover.thetaGamma` (`⟨ω,ω⟩ ≃ ⟨S,S⟩^{⊗4}`)
  discharge `RR.thetaMumford`'s biadditivity inputs from `canonBiadd`, for `S = L_s`,
  `ω = L_w`, `s·s = w`. **General** on `P1Cover`. Result: `P1Cover.thetaMumfordP1`, whose
  remaining hypotheses are (7.5.1) for `S` in the `pairDet` line (`νS`) and Mumford (`μ`).
- `RR.wMumford`, `RR.wMumC2`: genus-one instances of `μ` on `rrLamO (weierstrassData W)`,
  through `RR.wLamEquiv` (old `lambdaO` = Deligne `λ(𝒪)`); sections go to `Δ` and to the
  canonical section of `𝒪(Δ)`. `RR.wRR12`: 9.9(iii) for the Weierstrass family with no
  Mumford hypothesis. **Instance only.**

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-30_MT1_theta_weierstrass_mumford.txt`
(21 reports, standard axioms).

Still open: genus 0 on `ℙ¹_R`; `νS` in `pairDet` form; a square-root theta form, which is not
in Deligne §9.8–9.9 (only twelfth root of `⟨ω,ω⟩` and (7.5.1)).

## Claude chart track RR7, 2026-10-30: `OmegaData` for `ℙ¹_R`; hypothesis-free 9.9 on `ℙ¹_R`

`Deligne/RRSelf`:
- `selfOmega` (`Θ = id`, `ω = L_{x⁻²}`);
- `rr12P1Line` and `thetaP1Line`, with C's `p1Mumford`. **Instance only.**

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-30_RR7_p1_omega.txt`.

## Claude chart track RR6, 2026-10-30: `ω` as the trace dual; canonical trace duality for all `L_t`

`Deligne/RROmega`:
- `OmegaData` defines `ω = Hom(π_*𝒪, ω_{ℙ¹})`, chart-trivial, in coordinates;
- `δ_mul` proves self-adjointness of multiplication;
- `traceDualOf Ω t` gives local trace duality for every `L_t`, and `traceDualOf_pairing`
  shows it is compatible with `Res ∘ Tr`;
- `rr12Omega` and `thetaOmega` have Mumford as their only hypothesis.

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-30_RR6_omega_trace_dual.txt`.

Open: an `OmegaData` instance for a concrete cover.

## Claude chart track RR5, 2026-10-30: Serre duality on `P1Cover` from local trace duality

`Deligne/RRSerre`:
- `serreOfTrace` proves `λ(ω⊗L⁻¹) ≃ λ(L)` from `TraceDual` (a coordinate identification of
  `π_*(ω⊗L⁻¹)` with `(π_*L)^∨⊗ω_{ℙ¹}`), through D4d-1's Serre duality on `ℙ¹`;
- `rr12Trace` and `thetaTrace` have no Serre-duality hypothesis left.

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-30_RR5_serre_trace.txt`.

Open: deriving `TraceDual` for every `t` from `t = 1`; building `TraceDual` from a
trace-dual generator.

## Claude chart track RR4, 2026-10-30: (7.5.1)/9.9 in Deligne's pairing, `ω` chart-trivial

`Deligne/RRPair` (`RR.P1C`):
- `var2Pr`: `λ(L−𝒪)^{⊗2} ≃ ⟨L, L⊗ω⁻¹⟩` on `P1Cover` with `ω = L_w`, from Serre duality and
  `canonBiadd`;
- `rr12P1`: Theorem 9.9(iii) in Deligne's pairing lines;
- `thetaMumfordSerre`: discharges C's `νS`.

Explicit hypotheses: the two Serre duality isomorphisms and Mumford. Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_RR4_var2_pairing.txt`.

`detSES` sign (worker B, VB1): the RR inputs reach `detSES` (via `detDivisor` and
`GDiv.step`), so geometric naturality hypotheses must use `detSESK`. This is recorded in the
status doc's sign table.

## Claude chart track RR3, 2026-10-30: functoriality of 9.9(iii)

`Deligne/RRPowNat` and `Deligne/RRNat`:
- `ic2Map` makes `I c²` functorial in `(λ(E), λ(det E))`;
- `ic2Factor_nat`: (9.8.1) is natural;
- `rr12_nat`: Theorem 9.9(iii) is natural in `E`.

All are general and stated as equalities of whole equivalences. Receipt
`verification/universal_weierstrass/RECEIPT_2026-10-30_RR3_naturality.txt`.

## Claude chart track RR2, 2026-10-30: (7.5.1)/9.9 for `det E = 𝒪(D − D')`

`Deligne/RRDiff`:
- `var2Diff`, `nuChartDiff` and `rr12ChartDiff` give (7.5.1) and 9.9(iii) for
  `det E = 𝒪(D − D')`, with `D` and `D'` in chart 0.
- `movSecEffDiv` and `presDivisors` show that every chart-trivial line bundle on a
  `P1Cover` has this form.

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-30_RR2_var2_difference.txt`.

Open: identifying the target with the single pairing `⟨det E, det E ⊗ ω⁻¹⟩`. `canonBiadd`
needs `ω` to be chart-trivial.

## Claude chart track RR1, 2026-10-30: Ic² (9.7.2), (9.8.1), Theorem 9.9 assembly

New modules: `Deligne/RRLinePow`, `RRIc2`, `RRTheta`, `RRChart`, in `ArithCoh.Deligne.RR`.

- `ic2` is defined by (9.7.2). `ic2Factor` gives (9.8.1).
- `rr12`/`rr12'`/`rr2`/`rr1` give 9.9(iii)/(ii)/(i). They are **general** line assemblies;
  Mumford and (7.5.1) are explicit inputs.
- `thetaMumford` gives the fourth power of Jorgenson (1.6).
- `rr12Chart` is 9.9(iii) on two-chart curves with `det E = 𝒪(D)`, via `var2OfSerreData`.

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-30_RR1_ic2_theorem99.txt`.

Still open:
- Ic² additivity (9.7.9);
- (11.1.3);
- naturality in `E`;
- base change;
- an actual Mumford isomorphism.

See `DELIGNE_FORMALIZATION_STATUS.md`.

## Codex F1b, 2026-10-28: actual field-cover constructor (checked and published)

`Deligne/FieldCover.lean` constructs `P1Cover.ofField` from finite torsion-free
chart algebras over `k[X]`, injective restrictions and actual localization.
It derives chart rank equality and both inverse transition matrices. The
source-bound producer and ordinary audit passed: five standard-axiom reports,
with 38 missing local prerequisites checked. Published at `d245eb039` after the
user explicitly approved this and later audited milestone pushes. Base change,
actual finite-flat scheme maps, general §9 and canonical Mumford remain open.

## Codex continuation, 2026-10-28: normalized conormal maps

`Jorgenson/OmegaAdjKaehler/TensorAdjunctionBaseChange.lean` and
`TensorAdjunctionNaturality.lean` prove canonical scalar-extension/localization
compatibility and whole-map arbitrary-frame naturality of the normalized
conormal tensor adjunction. Focused producers and ordinary recursive audit
passed: five reports, only the three standard axioms. See
[the durable takeover ledger](CODEX_TAKEOVER_STATUS.md) and
`verification/codex-takeover-20261028/tensor-adjunction/receipt.json`.
The actual global `complexLine (omegaAdj C) ≅ Ω¹` and the unconditional derivative
frame atlas are still open; the Jacobian handoff is being continued separately.
F1b `P1Cover.ofField` now passes source-specific producer and ordinary audit
checks (five standard-axiom reports), published at `d245eb039`.
General §9/Theorem 9.9 and the same-map integral/metric normalization remain open.

## October 28 (Deligne F1a, partial): curves over a field, chart coordinates (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-28_F1a_field_chart.txt` (7 reports, standard).
`Deligne/FieldChart.lean`: `chartMap` and its bijectivity from `A₀₁ = A[1/x]`. This is the first
step towards `P1Cover.ofField`. Next: F1b (`P1Cover.ofField`), then base change along `σ`, then §9.
The remaining D3 sign rows are deprioritized and recorded as open.

## October 28 (Deligne D3d-4b, partial): normalized (7.2.1) is model-independent (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-28_D3d4b_divisor_pairing_models.txt` (19 reports,
all within `[propext, Classical.choice, Quot.sound]`). `Deligne/Remodel.lean`, `LineNat.lean`,
`PairDivisorN.lean`:
- `CBun.Model`, `CBun.withModel`, `CBun.remodel`: another perfect model of a bundle's Čech complex,
  and `λ` compared on the two models;
- `divStepN_remodel_equiv`: D3b-1's divisor step, normalized by `(−1)^{n·deg D}`, commutes with
  every change of the models of `B` and `B(−D)`;
- `pairDetDivisorN_eq`: the normalized (7.2.1) is `(−1)^{(n_M+n_𝒪)·deg D}·pairDetDivisor`;
  `pairDetDivisorN_remodel`: it is independent of the models of all four bundles.

Still open in D3d-4: the cube `pairDetAdd` and its corollaries (`pairDetDiff`, `pairDetTwoCharts`,
`pairDetAddLeft`), the D3b-2 `GDiv.step` rows (scratch `stepN_remodel` exists, not promoted),
D4f-1's `mPairMul`, D4b-1's `twoChart_detDivisor`, and the `biaddOfSection` vs `canonBiadd` comparison.

## October 28 (Deligne D3d-4a, partial): the sign of (7.5.1) under normalized steps (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-28_D3d4a_var2_sign.txt` (20 reports, all
within `[propext, Classical.choice, Quot.sound]`). Partial milestone of D3d-4 (pushed early on request).
`Deligne/LineScale.lean` (general line algebra), `Deligne/Var2Sign.lean`:
- `var2OfSerreDataN_eq`: D4e-1's (7.5.1) built from D3d-3b's normalized steps is
  `(−1)^{(a+b)·deg D}` times `var2OfSerreData` (`a`, `b` the windows of the models of `𝒪` and
  `ω ⊗ L^{-1}`); this covers `var2OfP1Transfer` and `wVar2General`, which are instances;
- `wVar2N_eq`, `p1Var2GenN_eq`: on the Weierstrass family and on `ℙ¹_R` the sign is `+1`, so
  `wVar2` and `p1Var2Gen` already equal their normalized versions.

Still open in D3d-4: the D3b-1/D3b-2/D4f-1 composites (WIP `Remodel.lean`, `LineNat.lean`, not
committed: they do not compile yet, because of the `CBun.lam` / `detCx` instance diamond, see the
status doc); the comparison of `biaddOfSection` with `canonBiadd`.

## October 28 (Deligne D3d-3b): canonicity of the chart divisor step (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-28_D3d3b_divisor_step_canon.txt` (10 reports, standard).
`Deligne/DivisorCanon.lean`, `DivisorCanonIndep.lean`, `DivisorCanonModels.lean`:
- `divW`: D4c-4's chart divisor step with an arbitrary window; `divW_extend` (sign
  `(−1)^{l·deg D}`); `divW_indep`;
- **`divisorDetOfModels_canon`**: `(−1)^{n·deg D}·divisorDetOfModels` (with `n = rank Q¹`) is
  independent of both models.

The composites built on it (rows D4b-1, D4c-1, D4c-4, D4e-1, D3b-1, D4f-1 of the sign table)
are not yet restated one by one.

## October 28 (Deligne D3d-3): the canonical biadditivity isomorphism of `⟨ , ⟩` (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-28_D3d3_canonical_biadditivity.txt` (20 reports, standard).
`Deligne/CanonicalPairing.lean`:
- presentations `L_t ≅ 𝒪(div ξ − n·[x₀ = 0])` (`Pres`), their pairing generators `presElt` and
  biadditivity isomorphisms `presBiadd`;
- **`presBiadd_indep`**: the biadditivity isomorphism does not depend on the presentation;
  `canonBiadd` is the canonical one, for all chart-trivial `L_a`, `L_b`, `L_t` on curves finite
  over `ℙ¹_R`, connected base.

Not done: comparing D3c-2's `biaddOfSection` with `canonBiadd` (superseded), and restating the
other sign-inheriting results via `stepN` (D3d-3b).

## October 28 (Deligne D3d-2c): reciprocity for frame steps on curves finite over `ℙ¹_R` (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-28_D3d2c_reciprocity.txt` (21 reports, standard).
`Deligne/Reciprocity.lean`:
- moving sections as data (`MovSec`) and the frame step `fstep` (normalized step + chart frame);
- frame steps compose (`fstep_comp`) and commute up to a bundle-independent constant
  (`fstep_commute`);
- two moving sections of one bundle differ by `χ(y)·(1 ⊗ ρ)` with `χ` a character of `A₀₁ˣ`
  (`reciprocity`, `chi_mul`).

Next: D3d-3, the canonical biadditivity isomorphism and its independence of the presentation.

## October 28 (Deligne D3d-2b): composition of divisor steps (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-28_D3d2b_step_composition.txt` (13 reports, standard).
`Deligne/StepComp.lean`: associativity of `detSES` for complexes; composition of divisor steps;
the normalized steps compose with no sign (`GDiv.stepN_comp`).

## October 28 (Deligne D3d-2a): divisor steps and models; the normalized step (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-28_D3d2a_step_models.txt` (14 reports, standard).
`Deligne/StepCanon.lean`:
- `detQ` of an inclusion with acyclic cokernel is `detSES` (no sign);
- the `3 × 3` compatibility of `detSES`, with Koszul sign;
- `GDiv.step` changes by `(−1)^{l·rank V}` when the window of `B'`'s model grows by `l`; the
  normalized step `stepN` is model-independent.

Next: composition of steps and reciprocity (D3d-2b), then independence of the section (D3d-3).

## October 28 (Deligne D3d-1): the restriction isomorphisms are norm cubes (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-28_D3d1_frames.txt` (8 reports, standard).
`Deligne/Canonicity.lean`:
- `cubeNorm` equals the frame transport for frames compatible with multiplication, and is
  frame-independent (`cubeNorm_eq_frames`, `frames_indep`);
- the `mD`, `mE` of `biaddOfSection` are these norm cubes (`mD_eq_cubeNorm`, `mE_eq_cubeNorm`).

Still open: independence of the moving section (D3d-2 reciprocity, D3d-3).

## October 28 (Deligne D3c-2): biadditivity of `⟨,⟩` for all line bundles (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-28_D3c2_biadditivity.txt` (17 reports, standard).
`Deligne/MovingLemma.lean`, for curves finite and locally free over `ℙ¹_R`, connected base:
- `Γ(D, ·)` for `D = div(s)` and for `nE` is finite projective, by flatness after any base
  change (uniform over `R`);
- `⟨L_a ⊗ L_b, L_t⟩ ≅ ⟨L_a, L_t⟩ ⊗ ⟨L_b, L_t⟩` for all chart-trivial line bundles (`P1Cover.biadd`).

The isomorphism is constructed from a presentation; its canonicity is open (D3d: frames, Weil
reciprocity on the cover, independence of the section).
Next: D3d-1 to D3d-3; then the Weierstrass family as a `P1Cover`.

## October 28 (Deligne D3c-1): the moving lemma, part 1 (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-28_D3c1_moving_section.txt` (19 reports, standard).
`Deligne/P1Cover.lean`, for curves finite and locally free over `ℙ¹_R`:
- Serre vanishing `H¹(L_u(kE)) = 0` for `k ≥ N`;
- a section `s = (s₀, 1 + y c)` of `L_u(nE)`, so `s|_E = 1` uniformly over `R`;
- `div(s)` and `nE` as general divisor steps `L_x → L_{x·w}` for every line bundle `L_x`.

Next (D3c-2): `Γ(D, ·)` finite projective (flatness); the assembled biadditivity.

## October 28 (Deligne D3b-2): general divisors; general biadditivity modulo presentations (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-28_D3b2_general_divisors.txt` (10 reports, standard).
`Deligne/GenDivisor.lean`:
- divisors meeting both charts (`GDiv`) and the general divisor step;
- (7.2.1) for general divisors, and the cube;
- `⟨a⊗b, c⟩ ≅ ⟨a,c⟩⊗⟨b,c⟩` whenever `c = 𝒪(D − E)`.

Next: existence of presentations (the moving lemma), for curves finite over `ℙ¹_R`.

## October 28 (Deligne D4f-1): the structures (7.6) (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-28_D4f1_var2_structures.txt` (7 reports, standard).
`Deligne/Var2Structure.lean`:
- (7.6.1) and (7.6.2) on the determinant side, for arbitrary `L`, `N`;
- (7.6.1) on the pairing side, for `L = 𝒪(D)`, `N = 𝒪(E)`.

Open: commutativity of (7.5.1) with the structures.
Next: the general presentation `L = 𝒪(D − E)` (Serre vanishing).

## October 28 (Deligne D3b-1): `⟨L, M⟩` for arbitrary `L`; (7.2.1)/(7.3.1); biadditivity (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-28_D3b1_det_pairing.txt` (12 reports, standard).
`Deligne/DetPairing.lean`:
- `⟨L, M⟩ := det Rf_*((L−𝒪)(M−𝒪))` for arbitrary line bundles on two-chart curves;
- symmetry;
- (7.2.1) `⟨𝒪(D), M⟩ ≅ N_D(M)`;
- the cube (biadditivity when a factor is `𝒪(E)`);
- `⟨M, 𝒪(D − E)⟩`;
- divisors `D₀ + D₁` meeting both charts.

Next: (7.6).

## October 28 (Deligne D4e-1): (7.5.1) for general two-chart curves (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-28_D4e1_general_var2.txt` (5 reports, standard).
`Deligne/GeneralVar2.lean`:
- `var2OfSerreData`: (7.5.1) for any two-chart curve with Serre duality data and `L = 𝒪(D)`;
- `var2OfP1Transfer`: curves finite and locally free over `ℙ¹_R`, via transfer from D4d-1;
- `wVar2General`: the Weierstrass case as a regression instance.

Next:
- disconnected bases (flat base change of Serre data, D4e-2);
- (7.6).

## October 28 (Deligne D4d-1): Serre duality from lattice conditions; all vector bundles on `ℙ¹_R` (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-28_D4d1_p1_bundles.txt` (20 reports, standard).
- `Deligne/LatticeDuality.lean`:
  - general two-chart Serre duality from local lattice conditions (`isSerreDuality_of_lattice`);
  - window (truncation) models: finite, projective, with the extension condition.
- `Deligne/P1Bundle.lean`: Serre duality for every vector bundle on `ℙ¹_R` given by a transition
  matrix, split or not (`p1Bundle_isSerreDuality`, `p1BundleData`, `p1BundleSerreDet`).
- `docs/DELIGNE_FORMALIZATION_STATUS.md` now has a generality table (general vs instances).

## October 28 (Deligne D4c-4): model-generic (7.2.1); Weierstrass VAR2 (7.5.1) for `𝒪(3m·O)` (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-28_D4c4_weierstrass_var2.txt` (14 reports, standard).
- `Deligne/DivisorModel.lean`: `divisorDetOfModels`, the divisor step for arbitrary perfect models.
- `Deligne/WeierstrassVar2.lean`:
  - `3m·O = V(z^m)` as a relative effective divisor of degree `3m`;
  - the twisted Čech complexes;
  - `wVar2`: `(det Rf_*(L − 𝒪))^{⊗2} ≅ ⟨𝒪(D), L ⊗ ω^{-1}⟩` for `L = 𝒪(3m·O)`, from divisor
    steps and Serre duality.

Open:
- `3 ∤ n`;
- general `L`;
- (7.6);
- comparison with the old `var2Iso`.

## October 28 (Deligne D4c-3): the `y`-line trace; Serre duality for `π^*𝒪(±m)` on the Weierstrass family (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-28_D4c3_weierstrass_trace.txt` (15 reports, standard).
`Deligne/WeierstrassTrace.lean`:
- the trace-dual frame of a monic cubic (`cubPhiE`);
- the frames identifying the Weierstrass data of `π^*𝒪(±m)` with
  `𝒪(m) ⊕ 𝒪(m−1) ⊕ 𝒪(m−2)` on `ℙ¹_z`;
- the trace identity `Res_E = Res_{ℙ¹} ∘ Tr` (`w_hβ`);
- `wTwistData` / `wTwistSerreDet`: `det RΓ(ω ⊗ 𝒪(3m·O)^{-1}) ≃ det RΓ(𝒪(3m·O))`.

Next: Weierstrass (7.5.1).

## October 28 (Deligne D4c-2): UniversalWeierstrass `𝒪(±n·O)` models in the Deligne framework (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-28_D4c2_weierstrass_models.txt` (17 reports, standard).
`Deligne/WeierstrassTwist.lean` reuses the existing models:
- the old `DetLine` is `detCx` (`detLineEquiv`);
- `dN` and `dNeg` are two-chart Čech complexes with cohomology models;
- the old `λ(𝒪(±n·O))` is canonically Deligne's `det RΓ` for any perfect model (`lamModelIso`,
  `lamNegModelIso`);
- `lam W 0` is the `λ(𝒪)` of `weierstrassData`.

`P1Var2` now uses D1b's `isQIso_of_iso`; the duplicate is removed.

Open: Weierstrass (7.5.1), which needs `𝒪(3m·O)` duality via the `y`-line trace.

## October 28 (Deligne D4c-1): VAR2 (7.5.1) on `ℙ¹_R` for `L = 𝒪(d·[0])` (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-28_D4c1_var2_p1.txt` (15 reports, standard or fewer).
- `Deligne/Var2Lines.lean`: (7.5.1) as an assembly of line isomorphisms (`var2Lines`).
- `Deligne/P1Var2.lean`:
  - (7.2.1) on the Laurent models of `ℙ¹_R` for `D = d·[0]` (`p1DivisorDet`), from
    `twoChart_detDivisor` and `modelIso`;
  - `p1Var2`: `Hom(λ𝒪, λ𝒪(d))^{⊗2} ≃ Hom(⟨𝒪(D), ω⟩, ⟨𝒪(D), L⟩)`.

Open:
- the Weierstrass family, which needs `𝒪(nO)` duality;
- general `L`;
- (7.6).

## October 28 (Deligne D4b-2c): Serre duality data; split bundles on `ℙ¹_R`; transfer (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-28_D4b2c_serredata.txt` (11 reports, standard or fewer).
`Deligne/SerreData.lean`:
- bundled Serre duality data with `det Rf_* L' ≅ det Rf_* L`;
- direct sums;
- `O(n)` and split bundles `⊕ O(nᵢ)` on `ℙ¹_R`;
- transfer along isomorphisms of two-chart data, which covers curves finite over `ℙ¹` with
  split pushforward;
- the Weierstrass data.

Open:
- non-split bundles on `ℙ¹_R`;
- explicit finite-cover instances;
- VAR2.

## October 28 (Deligne D4b-2b): Weierstrass Serre duality (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-28_D4b2b_weierstrass.txt` (8 reports, standard or fewer).
`Deligne/WeierstrassDuality.lean`:
- two-out-of-three for quasi-isomorphisms;
- the residue `coeffXi(c c')` on the overlap;
- Serre duality for `(𝒪, ω)` on the Weierstrass family over any ring;
- `det Rf_* ω ≅ det Rf_* 𝒪`.

## October 28 (Deligne D4b-2a): rank of the dual (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-28_D4b2a_dualrank.txt` (4 reports, standard).
`Deligne/DualRank.lean`: `hasRank_dual`; `serreDet'` drops the dual-rank hypotheses.

## October 28 (Deligne D4b-2): Serre duality in Čech form; `ℙ¹_R` (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-28_D4b2_duality.txt` (20 reports, standard or fewer). Details:
`docs/DELIGNE_FORMALIZATION_STATUS.md`, section "D4b-2 details".
- `Deligne/DualComplex.lean`: `pairingDual` is bijective for finite projective modules;
  `det(P^∨[−1]) ≃ det P`.
- `Deligne/TwoChartDuality.lean`: the residue pairing is a chain map `C(ω ⊗ L^{-1}) → C(L)^∨[−1]`;
  Serre duality on determinant lines (`serreDet`).
- `Deligne/P1Duality.lean`: Serre duality for `ℙ¹_R` over any ring, from the residue
  (`p1_isSerreDuality`); `det Rf_* O(−n−2) ≅ det Rf_* O(n)` (`p1SerreDet`).
- Open:
  - the Weierstrass family;
  - general two-chart curves;
  - VAR2 (7.5.1);
  - model-independence of `twoChart_detDivisor`.

## October 28 (Deligne D4b-1): two-chart Čech complexes, base change, divisor sequence (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-28_D4b1_twochart.txt` (13 reports, standard or fewer). Details:
`docs/DELIGNE_FORMALIZATION_STATUS.md`, section "D4b-1 details".
- `Deligne/TwoChart.lean`:
  - the two-chart Čech complex and its base change;
  - fibre-product models for any lifting `f`;
  - the exact sequence `M(−D) → M → M|_D` with compatible models;
  - (7.2.1) for `𝒪(D)` on the actual Čech models.
- `Deligne/CurveBridge.lean`: `main`'s actual Čech complex of a two-open cover is the
  two-chart complex.
- Open:
  - the sheaf `M(−D)` on the scheme;
  - independence of the compatible models;
  - scheme-level base change;
  - D4b-2: relative Serre duality and VAR2.

## October 28 (Deligne D4a): §7.1–7.2 algebraic core (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-28_D4a_norms_ses.txt` (16 reports, standard). Details:
`docs/DELIGNE_FORMALIZATION_STATUS.md`, section "D4a details".
- `Deligne/NormVirtual.lean`: transitivity `det_R = Nm_{A/R} ∘ det_A`; (7.1.1) `ner`, independent
  of the isomorphism.
- `Deligne/ComplexSES.lean`: `det` of short exact sequences of two-term complexes (`detSES`,
  with base change); (7.1.4) in rank one; (7.2.1) for `𝒪(D)` on perfect complexes
  (`detDivisor`).
- `Deligne/Reconcile.lean`: D3's norm = resultant derived from the earlier
  `Infrastructure/NormResultant.lean`, which D3 had duplicated.
- Open:
  - the geometric realization on Čech complexes and its compatibility with models;
  - (7.2.1) for general virtual bundles;
  - Serre duality and VAR2 (7.5.1) for general curves.

## October 28 (Deligne D1e): disconnected-base splitting; geometric input for `det Rf_*` (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-28_D1e_coherence.txt` (15 reports, standard). Details:
`docs/DELIGNE_FORMALIZATION_STATUS.md`, section "D1e details".
- `Deligne/BaseSplitting.lean`: Mumford's lemma over any noetherian base, with no connectedness
  assumed. Rank idempotents give `R ≅ ∏_v R[1/e_v]`, with constant ranks on each piece.
- `Deligne/CurveCoherence.lean`: works with `main`'s actual Čech complex of a line bundle.
  - Its terms are flat: `C⁰`, `C¹`, and `Ž¹` for a two-open cover.
  - `Hᵠ(X, L)` is finite for `X ⊂ ℙᴺ_R` over noetherian `R`.
  - `curve_universal_model_split`: universal perfect models for projective flat `X` with a
    two-open trivializing cover.
- Build fix: three missing Mathlib imports added to `SheafCohomology/AffineCech.lean`, which did
  not compile at this pin.
- Open:
  - covers by three or more opens (needs `H^{≥2} = 0`);
  - non-projective proper curves;
  - scheme-level base change of the Čech complex;
  - the glued line over a disconnected base.

## October 28 (Deligne D3): norms `N_{D/S}`, `⟨𝒪(D), M⟩`, Weil reciprocity and symbols on `ℙ¹_S` (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-28_D3_norms.txt` (28 reports, standard). Details:
`docs/DELIGNE_FORMALIZATION_STATUS.md`, section "D3 details".
- `Deligne/Norm.lean`: covers a finite locally free algebra over any ring:
  - `detEnd` and its multiplicativity on short exact sequences;
  - the norm `Nm`, compared with `Algebra.norm`;
  - the norm line `N_{A/R}(M)` with the norm rule;
  - frames, `N(M ⊗ M') ≅ N(M) ⊗ N(M')` (independent of the frames), and base change.
- `Deligne/RelDivisor.lean`: relative effective divisors that are finite locally free over the
  base, in an affine chart. Proves additivity `N_{D+D'} = N_D · N_{D'}` and defines
  `⟨𝒪(D), M⟩ := N_{D/S}(M)` with the norm rule. `⟨𝒪(D+D'), M⟩ ≅ ⟨𝒪(D), M⟩ ⊗ ⟨𝒪(D'), M⟩`
  is independent of the frame.
- `Deligne/ProjectiveLine.lean`: works on `ℙ¹_S` over any base:
  - `N_{V(f)}(g) = Res(f, g)`;
  - Weil reciprocity, with sign `(−1)^{deg f deg g}`;
  - base change;
  - Deligne's relation (6.1.2) in cross-multiplied form;
  - the symmetry sign `(−1)^{deg L}` on `⟨L, L⟩`.
- Open:
  - symbols and Weil reciprocity for general proper flat curves (only `ℙ¹_S` and the
    Weierstrass family are done);
  - gluing over charts;
  - `⟨L, M⟩` for arbitrary `L`.
- Still open in D1 (see D1d): flat Čech terms with finitely generated cohomology for general
  curves, and the disconnected-base splitting.

## October 28 (Deligne D1d): universal perfect models of flat two-term complexes (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-28_D1d_universal.txt` (11 reports, standard). Details:
`docs/DELIGNE_FORMALIZATION_STATUS.md`, section "D1d details".
- `Deligne/UniversalModel.lean`: Mumford's lemma in the two-term case (`exists_universal_model`).
  Models of flat complexes are universal, and `det` of a flat complex is independent of the
  model and commutes with base change. Includes the Weierstrass regression.
- Open: coherence of the Čech complex for general proper flat curves (flat Čech terms, finitely
  generated cohomology), and the disconnected-base splitting. Both are needed by D4/D5.

## October 28 (Deligne D2b): locally constant degrees; the universal Picard category `V(Vect)` (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-28_D2b_virtual.txt` (16 reports, standard). Details:
`docs/DELIGNE_FORMALIZATION_STATUS.md`, section "D2b details".
- `Deligne/LocSign.lean`: signs `(-1)^d` of locally constant degrees. `GrLine` now uses
  locally constant degrees.
- `Deligne/DetData.lean`: Deligne's determinant functors abstractly; `detData`.
- `Deligne/VirtualObjects.lean`: `V(Vect)` by generators and relations. It is a commutative
  Picard category with the universal factorization `lift` and strict uniqueness, and
  `detV : V(Vect) ⥤ GrLine`.

## October 28 (Deligne D2): Picard categories, graded lines, `det` as a determinant functor, Lemma 4.8 (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-28_D2_picard.txt` (13 reports, standard or fewer axioms). Details:
`docs/DELIGNE_FORMALIZATION_STATUS.md`, section "D2 details".
- `Deligne/GradedLine.lean`: `GrLine R` is a symmetric monoidal Picard groupoid under the Koszul
  rule, and `ε((a, L)) = (-1)^a`.
- `Deligne/DetFunctor.lean`: Deligne 4.3(a)–(d), (4.3.1) and 4.9 for `det`.
- `Deligne/Lemma48.lean`: Lemma 4.8.
- Open: the universal category `V(A)`.

## October 28 (Deligne D1c): perfect models, independence of the model, base change (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-28_D1c_models.txt` (22 reports, standard or fewer axioms). Details:
`docs/DELIGNE_FORMALIZATION_STATUS.md`, section "D1c details".
- `Deligne/TwoTermModel.lean`: lifting along quasi-isomorphisms and homotopy uniqueness;
  `modelIso` with `modelIso_self` and `modelIso_trans`.
- `Deligne/TwoTermBaseChange.lean`: base change of quasi-isomorphisms, of `detQ` and of
  `modelIso`.
- `Deligne/CohModel.lean`: the cohomology model, and the Weierstrass regression test
  `weierstrass_cohModel_isQIso`.

## October 28 (Deligne D1b): two-term perfect complexes; functorial determinant of quasi-isomorphisms (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-28_D1b_twoTerm.txt` (25 reports, standard). Details and the reuse survey:
`docs/DELIGNE_FORMALIZATION_STATUS.md`, section "D1b details".
- `Deligne/LineInvertible.lean`: rank-one finite projective modules are invertible.
- `Deligne/TwoTermDet.lean`: `detCx`, quasi-isomorphisms through cones, `conePhi`, `pushQ`, with
  the identity, homotopy-invariance and isomorphism cases.
- `Deligne/TwoTermComp.lean`: the composite of quasi-isomorphisms; the cocycle identity;
  `detQ`, which is strictly functorial.
- `Deligne/HermitianCompare.lean`: comparison with `FiniteHermitian` (reused unchanged).
- `Deligne/PicClass.lean`: class identities in `Pic R`.

## October 28 (Deligne D1a): `det` of finite projective modules and multiplicativity, over a general ring (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-28_D1a_detMul.txt` (25 reports, standard). Details:
`docs/DELIGNE_FORMALIZATION_STATUS.md`, section "D1a details".
- `Deligne/ProjDet.lean`: `det P n = ⋀^n P` for `P` finite projective of constant rank `n` is a
  line bundle.
- `Deligne/ExteriorBaseChange.lean`: `S ⊗ ⋀^n M ≅ ⋀^n (S ⊗ M)`.
- `Deligne/DetExact.lean`: `detMulEquiv : det A ⊗ det C ≃ det B` for `0 → A → B → C → 0`; it is
  independent of the section.
- `Deligne/DetCompat.lean`: naturality, associativity for two-step filtrations, base change.

## October 27 (round T): T2b. Sections with `y₀` a unit; `𝒪(n·O − Q)` for all `n ∈ ℤ` (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-27_T2b_sectionY.txt` (28 reports, standard). Details: write-up §36.
- Adjunction and `⟨𝒪(Q), M⟩` at a general smooth affine section `Q = (x₀, y₀)`.
- Overlap evaluation, Čech complexes and restriction sequences for `y₀` a unit.
- The near-`O` comparison is the functoriality map of `L(−Q) ⊂ L`.
- VAR2 by `var2Down`; DRR `drrPY`, `drrNY`, and the universal instance
  `universalWeierstrass_drr_twistQY`.
- Also adds the reference `docs/references/deligne_determinant_cohomology_en.tex`.

## October 27 (round T): T2/T3. `𝒪(n·O − Q)` for all `n ∈ ℤ`; a uniform VAR2 and DRR from it (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-27_T23_uniform.txt` (42 reports,
standard). It also re-checks the T1 files after the rename `finrank_FQ → finrank_FQw` in
`RestrictNeg.lean`. Details: write-up §34–35.

**Point steps.** The long exact sequence of a subcomplex `C' ⊂ C` with `C/C' ≃ F[0]`, and
determinant isomorphisms in its two clean regimes, characterized for every splitting and basis.

**`𝒪(n·O − Q)`.** `Q = (x₀, 0)` and every `n ∈ ℤ`: Čech complexes, `H⁰`, `H¹`, bases, `λ`, and the
determinant isomorphism of the restriction sequence along `Q`.

**Uniform VAR2.** `var2Up` and `var2Down` take one restriction step. They are applied by
induction, starting from `𝒪`:
- along `O`, giving `𝒪(n·O)` for every `n ∈ ℤ`;
- along `Q`, giving `𝒪(n·O − Q)`.

**DRR.** `drrP`, `drrM`, `drrQP` and `drrQN`, each with its section theorem. Universal instances
are `universalWeierstrass_drr_uniform` and `universalWeierstrass_drr_twistQ`.

## October 27 (round T): T1. DRR for `L = 𝒪(−m·O)`, `m ≥ 1` (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-27_T1_drrNeg.txt` (23 reports,
standard). Details: write-up §33.
- Negative restriction sequences, with connecting maps `deltaNeg` and determinant isomorphisms
  `restrictNeg` and `restrictNegZero`. They are characterized for every splitting and basis.
- Twists `𝒪(w·O) ⊗ ω⁻¹` for all `w ∈ ℤ`, and their norms `N_{jO}` (`PairingG.lean`).
- Negative-degree VAR2 `var2Neg`, with pairing `⟨𝒪(−D), M⟩ = N_D(M)^∨`.
- `drrIsoNeg` and `drrIsoNeg_section`, and the universal instance `universalWeierstrass_drr_neg`.

## October 27 (round S): DRR coverage (summary)

Write-up §32. DRR with canonical sections holds for:
- `𝒪(n·O)`, `n ≥ 0`;
- `𝒪(D)` for every divisor `D = V(f) − V(f₂)` of a rational section of `𝒪(n·O)`, `n ≥ 0`;
- `𝒪(O − Q)` for a smooth section `Q = (x₀, 0)`.

`𝒪(−m·O)` has `λ` but no DRR yet: the negative-degree VAR2 is missing.

## October 27 (round S): S5. DRR for `L = 𝒪(O − Q)`, `Q` a smooth section (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-27_S5_drrPoint.txt` (18 reports,
standard). Details: write-up §31.
- Adjunction at `Q`: `adjQ(η_Z|_Q) = u⁻¹[x − x₀]`, independent of the adapted bases.
  `m_Q/m_Q²` is free on `[x − x₀]` (via the tangent vector).
- `⟨𝒪(Q), M⟩` is trivialized by the adjunction pairing (`valueQ_adj`, `φQ`).
- `λ(𝒪(O − Q)) ≅ λ(𝒪(O))` by restriction to `Q`.
- `drrIsoQ` and `drrIsoQ_section`, and the universal instance `universalWeierstrass_drr_point`
  over `ℤ[a₁, a₂, a₄, x₀]`.

## October 27 (round S): S4. Gluing data; `I_O^n` = powers of the Mathlib ideal sheaf (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-27_S4_glue.txt` (9 reports, standard).
Details: write-up §30.
- `(σO W).ker ^ n` is `I_O^n` on `D₊Y` and `⊤` on `D₊Z`.
- Gluing data for `𝒪(n·O)` (localization at `z`) and `𝒪(n·O) ⊗ ω⁻¹`.
- The Čech `H⁰` is `H⁰` of the glued sheaf. The `hglue` hypotheses are the gluing condition.
- The frames are dual to the global `η`.
- Not done: conversion to a Mathlib `SheafOfModules`.

## October 27 (round S): S2b. `m_Q` is invertible at a smooth `Q` (checked; corrects S2)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-27_S2b_pointInvertible.txt` (7 reports,
standard). Details: write-up §28, Amendment S2b.
- `m_Q = (x − x₀, y)`.
- `m_Q · J_Q = (x − x₀)` when `a₁x₀ + a₃` is a unit. So `𝒪(O − Q)` is a line bundle, isomorphic to
  `𝒪(P − O)` for `P = −Q`.
- The base `WQ` now has `a₃ = 1 − a₁x₀`. Without smoothness at `Q`, S2's computation is for a
  torsion-free module, not a line bundle.

## October 27 (round S): S3. Symbols without disjointness (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-27_S3_effectiveSymbols.txt` (6 reports,
standard). Details: write-up §29.
- For effective first slots, Deligne's relations hold for every `m`, with no unit hypotheses
  (`effTrans_symbol`).
- Rational identifications are conjugations of effective ones (`dTrans_eq_conj`).
- `n·O` against `V(f)` (`effCmp_symbol`), with no disjointness.
- No classical moving lemma: over `ℤ[a]` the units are `±1`, so disjoint pairs are rare. The
  disjointness hypotheses are removed instead.

## October 27 (round S): S2. `𝒪(O − Q)` for a section `Q = (x₀, 0)` (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-27_S2_pointBundle.txt` (8 reports,
standard). Details: write-up §28.
- `H⁰ = H¹ = 0`; `λ(𝒪(O − Q))` is canonically trivial.
- `H⁰(𝒪(O)) ≅ k_Q`.
- A universal base with such a `Q` (`WQ`).
- Not formalized: `𝒪(P − O) ≅ 𝒪(O − Q)` for `P = −Q`; sections with `y₀ ≠ 0`.

## October 27 (round S): S1. `λ(𝒪(−m·O))` (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-27_S1_lambdaNeg.txt` (8 reports,
standard). Details: write-up §27.
- The model is `I_O^m` on `D₊Y` (`mem_negY_iff`) and `O` on `D₊Z`.
- `H⁰ = 0`; `H¹ ≃ k^m` (weights `1, −1, …, −(m−1)`); `λ` is free of rank one (`lamNegBasis`).

## October 27 (resumed): R5. DRR for `L = 𝒪(D)`, `D = div` of a rational section (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-27_R5_drrDivisor.txt` (10 reports,
standard). Details: write-up §26.
- `drrIsoD`: `λ(𝒪(D))^{12} ≃ (𝒪(Δ) ⊗ ⟨ω,ω⟩) ⊗ ⟨𝒪(D), 𝒪(D) ⊗ ω⁻¹⟩^6`, with the pairing in the
  divisor-`D` model of R3.
- `drrIsoD_section`: `Δ • det^{12} ↦ (c₂ ⊗ ⟨η,η⟩) ⊗ ⟨l, 1_n ⊗ η^∨⟩^6`.
- `drrIsoD_trans`: the isomorphism is compatible with changing the section.
- The comparison with `N_{nO}` is Deligne's relation for every test section (`cmpN_symbol`).
- Covered: `L = 𝒪(n·O)`, `n ≥ 0`, with `D = V(f) − V(f₂)` the divisor of any rational section
  `(f/f₂)·1_n`.
- Not covered: `n < 0`; bundles not isomorphic to some `𝒪(n·O)`; first-slot divisors through `O`
  other than `n·O`.

## October 27 (resumed): R4. `curve W` quasi-separated; zero section ideal sheaf (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-27_R4_zeroSectionIdeal.txt` (6 reports,
standard). Details: write-up §25.
- `quasiSeparatedSpace_curve`: the glued curve is quasi-separated (two affine charts with affine
  overlap; general lemma in `Infrastructure/TwoChartQS.lean`).
- `(σO W).ker` (Mathlib `Scheme.Hom.ker`) is the ideal sheaf of the zero section. It is `⊤` on
  `D₊Z` (`zeroSection_ker_UZ`) and `I_O` on `D₊Y` (`zeroSection_ker_UY`).

## October 27 (resumed): R3. Deligne pairing with an arbitrary first slot (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-27_R3_deligneSymbols.txt` (17 reports,
standard). Details: write-up §24.
- First slot: any rational section `l = (f/f₂)·1_a` of `𝒪(a·O)` with `div l = V(f) − V(f₂)`.
  The pairing is `⟨𝒪(div l), M⟩ = N_{V(f)}(M) ⊗ N_{V(f₂)}(M)^{−1}`, free of rank one.
- Symbols `⟨l, m⟩`, characterised by `dSym_spec` and `dSym_unique`.
- Independence of the section (`dTrans_symbol`): Deligne's relation holds for every admissible
  `m`, by Weil reciprocity. Also the cocycle condition and independence of the frame up to
  constants.
- Bilinearity in both slots, on norm lines for all elements and on symbols.
- Symmetry `⟨l, m⟩ ↦ ⟨m, l⟩` (rational Weil reciprocity); it is an involution.
- `⟨ω, ω⟩` from any degree-zero section of `ω` agrees with the `η`-based `⟨ω, ω⟩`.
- Limits: symbols need disjointness; no moving lemma is proved.

## October 27 (resumed): R2. Weil reciprocity (checked)

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-27_R2_weil.txt` (10 reports, standard).
Details: write-up §23.
- `weil_reciprocity : Nm_{V(f)}(g) = (−1)^{ww'} Nm_{V(g)}(f)` for functions with monic polar
  parts. No disjointness is assumed.
- `weil_reciprocity_rational`: the same for quotients of such functions.

## October 27 (resumed): R1. Norm = resultant (checked)

Receipt `verification/infrastructure/RECEIPT_2026-10-27_R1_normResultant.txt`. Details: write-up §22.
- `norm_mk_eq_resultant : Nm_{(R[X]/h)/R}(q) = Res(h, q)` for monic `h`, over any nontrivial
  commutative ring.

## October 27: (A) norm functor, divisors of functions, Deligne symbol; `Sing ⊂ D₊(Z)` (checked, scoped)

**Checked.** Receipt: `verification/universal_weierstrass/RECEIPT_2026-10-27_A_divisors.txt`.
Details: `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §§20–21.

- `normMap`, `normTensor_normOf`, `pairingMap_pairingOf`: the norm along a finite flat divisor
  as a functor, multiplicative on invertible modules.
- `decompF`, `indepF`, `zeroDivisor`: for `f` with monic polar part of order `w`, `V(f)` is finite
  free of rank `w`, so `div f = V(f) − w·O`. `symbolOf f g = N_{V(f)}(g)`.
- `singIdealY_sup_z`: the singular locus does not meet `V(z)`, so §16 computes the global `c₂`.
- **Not proved:**
  - Weil reciprocity, with a proof plan in §21;
  - the general-first-slot Deligne pairing, which needs reciprocity;
  - the zero section as an ideal sheaf on the Mathlib scheme, which needs quasi-separatedness.

## October 27: (C) localisation square and base change of `canonicalIso` (checked)

**Checked.** Receipt: `verification/infrastructure/RECEIPT_2026-10-27_C_naturality.txt` (55 axiom
reports, all standard). Details: `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §19.

- `locIso_canonicalIso`: the localisation naturality square for the presentation-independent
  determinant of the cotangent complex. The proof goes through `iotaBC_compLeft`,
  `iotaBC_compRight` and `inclIso_aut`.
- `bcIso_canonicalIso`: base change of `canonicalIso` along any morphism of presentations over a
  change of rings. It assumes the conormal complements for `φ₁`, `φ₂` and the joint morphism.

## October 27: (B) localized `c₂`, DRR for `L = 𝒪(n·O)`, and (C) equivariance of `η` (checked)

**Checked.** Receipt: `verification/universal_weierstrass/RECEIPT_2026-10-27_B_DRR.txt` (136 axiom
reports, all `[propext, Classical.choice, Quot.sound]`; no `sorry` in the source scan). Details:
`docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §§16–18.

- **(B) Localized `c₂`** (`Infrastructure/Fitting.lean`, `SingularLocus.lean`, `Node.lean`;
  `C2*.lean`).
  - Fitting's lemma `fitt_eq_of_surjective`. `singIdeal = Fitt_{n−1}(Ω)`, the Fitting ideal of the
    non-split two-term cotangent complex. `singIdeal_eq`: it is the Jacobian ideal.
  - `node_c2`: a node `xy = π` gives `Fitt₀(O_Sing) = (π)`.
  - Weierstrass: `PmZ_det : det P = −Δ` and `c2Ideal_eq : Fitt₀(π_* O_Sing) = (Δ)`. `c2Line` is
    defined with no reference to `Δ`. `c2LineEquiv_section` matches the canonical sections.
- **DRR.**
  - `drrIso n : λ(𝒪(n·O))^{⊗12} ≃ (𝒪(Δ) ⊗ ⟨ω,ω⟩) ⊗ ⟨𝒪(n·O), 𝒪(n·O)⊗ω⁻¹⟩^{⊗6}` for all `n ≥ 0`.
  - `drrIso_section`: `Δ·det^{⊗12} ↦ (c₂-section ⊗ ⟨η,η⟩) ⊗ N_{nO}(e_n⊗θ^∨)^{⊗6}`.
  - `universalWeierstrass_drr`: the statement over `ℤ[a₁,…,a₆]`.
  - Built from VAR2 (`var2Iso`) and the Mumford isomorphism (`mumC2`, via `lam0Equiv`).
- **(C) `eta_change`**: under `canonicalIso`, `η_W ↦ u⁻¹ η_{C•W}` for every change of variables.
- **Scope.**
  - `⟨ω,ω⟩` is `N_∅` along `div η = ∅`.
  - Not yet done: the general-`L` Deligne pairing, Weil reciprocity, and the remaining I1 items
    (base change of `canonicalIso`, the localisation square).

## October 27: (A) `𝒪(n·O)` for all `n`, zero section Cartier, restriction sequences, norm pairing, VAR2 isomorphism (checked)

**Checked.** Receipt: `verification/universal_weierstrass/RECEIPT_2026-10-27_A_var2.txt`.
Details: `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §15.

- `IO_cartier`, `mem_IO_pow_iff`, `IO_pow_smul_MtwY`: `O` is an effective Cartier divisor, and
  `𝒪(n·O)` is invertible.
- `Mtw_eq_Fil`, `range_dN_eq_top`, `h0Basis`: the cohomology of `𝒪(n·O)` for every `n`.
- `restrictIso_gen`, `deltaEquiv_eq`, `mulIso_tprod`, `lamNormal`: the determinant isomorphisms of
  the restriction sequences.
- `normIso_smul`, `fibreIso_tmul`, `adjO_ηY`, `t₀_dual`: the norm pairing along `n·O`, and adjunction.
- `var2Iso`, `var2Iso_gen`: VAR2 as an isomorphism `λ(L)^{⊗2} ≃ λ(𝒪)^{⊗2} ⊗ ⟨L, L⊗ω⁻¹⟩`.

## October 27: I3 and I4. VAR2 weight check (checked, scoped); Deligne symbols and localized `c₂` blocked

**Checked (scoped).** Receipt: `verification/universal_weierstrass/RECEIPT_2026-10-27_I3weight.txt`.
Details: `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §§13–14.

- `ovScale_twSec`: the scaling acts on `x^i y^m ∈ H⁰(𝒪(3N·O))` with weight `3m+2i`.
- `twWeight_sum`: `2·w(λ(𝒪(3N·O))) = 9N²+3N−2`.
- `var2_weight_balance`: the integer identity that VAR2 would force. It is **not VAR2**: the
  pairing weight is taken as the classical value, and no isomorphism is constructed.
- **Blocked:**
  - I3 general: rational sections, `div`, and norms of line bundles on the glued curve; Weil
    reciprocity; the zero section as a global Cartier divisor; intermediate twists.
  - I4: the determinant of the non-split two-term cotangent complex at a node.
  - DRR assembly: not proved.

## October 27: I2. Divisor ideals, Cartier property, `⟨ω,ω⟩ ≅ 𝒪` (checked, scoped)

**Checked.** Receipt: `verification/universal_weierstrass/RECEIPT_2026-10-27_I2.txt`. Details:
`docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §12.

- `yLevelDivisor_J : J = (y − c)` and `zPowDivisor_J : J = (z^{m+1})` (equalities, no longer
  inclusions).
- Both generators are non-zero-divisors, so both divisors are Cartier.
- `omega_omega_trivial`: `⟨ω,ω⟩ = ⟨𝒪(div η), ω⟩ = N_∅ ≅ 𝒪`, independent of the generator.
- Not done: the zero section's Cartier property (it is only locally principal).

## October 27: I1. `ω = det T^∨` for the Weierstrass family, trivialised (checked)

**Checked.** Receipts:
- `verification/infrastructure/RECEIPT_2026-10-27_I1d.txt`;
- `verification/universal_weierstrass/RECEIPT_2026-10-27_I1omega.txt`.

Details: `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §§10–11.

- `ω` on the charts is the presentation-independent determinant of the cotangent complex of the
  hypersurface presentations.
- `omega_transition`: the transition on the overlap is `−1`.
- `omega_trivialization`: `(−ηZ, ηY)` glue, giving a global generator of `ω`.
- Open in I1: the general localisation naturality square, base change along `R → R'`, and
  equivariance of `η`.

## October 27: I1 (part a). Presentation-independent determinant of the cotangent complex (checked)

**Checked.** Axioms `propext`, `Classical.choice`, `Quot.sound` only. Receipt:
`verification/infrastructure/RECEIPT_2026-10-27_I1a.txt`. Details:
`docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §10.

- New general directory `RequestProject/Infrastructure/` (`DetLine.lean`, `CotangentDet.lean`).
- `canonicalIso P₁ P₂ : det(Ω_{P₁}⊗S) ⊗ det(I₁/I₁²)^∨ ≃ det(Ω_{P₂}⊗S) ⊗ det(I₂/I₂²)^∨` for any two
  finite presentations with free `I/I²`. It goes through the joint presentation and is independent
  of all choices (`iota_gen`, `inclIso_gen`).
- Cocycle condition: `canonicalIso_trans`.
- Part b (checked, receipt `RECEIPT_2026-10-27_I1b.txt`): change of rings (`DetLineBC.lean`) and
  localisation, giving `locIso : T ⊗[S] cotangentDetLine P ≃ cotangentDetLine (locPres T g P)`
  (`CotangentLocalization.lean`).
- Part c (checked, receipt `RECEIPT_2026-10-27_I1c.txt`): `canonicalIso_map`. The canonical
  isomorphism is induced by any morphism of presentations that is bijective on `I/I²` and on
  `Ω ⊗ S`.
- Still to do in I1: the naturality square for localisation, base change along `R → R'`, and `ω`
  for the Weierstrass family.

## October 27: M3 (Deligne pairing for finite divisors) checked; ⟨ω,ω⟩, M4 and M5 blocked

**Checked:** the norm-convention pairing. Axioms `propext`, `Classical.choice`, `Quot.sound` only.
Receipt: `verification/universal_weierstrass/RECEIPT_2026-10-27_M3.txt`. Details:
`docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §§7–9.

- `NormLine.lean`, `Deligne.lean`:
  - `⟨𝒪(D), M⟩ := N_{D/S}(M|_D)` for chart divisors `D` that are finite free over the base: the
    zero section, the multisections `V(y − c)` (degree 3) and `V(z^{m+1}) = 3(m+1)O`;
  - the norm rule;
  - `⟨𝒪(D),𝒪⟩` free on `N_D(1)`.

  Summary theorem: `universalWeierstrass_M3_pairing`.
- **Not proved: `⟨ω,ω⟩ ≅ 𝒪` (gap 1).** `ω = det T^∨` is not constructed. The missing Mathlib lemma
  is the presentation-independent determinant of the cotangent complex of an lci algebra (§7).
- **M4 blocked.** There are no Chern classes, and no localised `⟨c₂⟩` line, in Mathlib or the
  project (§8).
- **M5: VAR2 not proved.** VAR2 involves `ω`, and the milestones are ordered (§9).
  - Checked input (receipt `RECEIPT_2026-10-27_M5input.txt`): `Twist.lean`,
    `universalWeierstrass_twist`.
  - For `N ≥ 1`: `H¹(𝒪(3N·O)) = 0`, and Čech `H⁰` is free with basis `x^i y^m`, `m+i ≤ N`
    (`3N` elements).
- DRR is not claimed.

## October 27: M2. Čech model versus Mathlib's sheaf cohomology of the glued Weierstrass curve (checked)

**Checked.** Axioms `propext`, `Classical.choice`, `Quot.sound` only. Receipt:
`verification/universal_weierstrass/RECEIPT_2026-10-27_M2.txt`. Details:
`docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §6.

- `universalWeierstrass_M2`: for every Weierstrass curve over every nontrivial ring,
  `H¹(E_W, 𝒪) ≃+ H1 W` and `H⁰(E_W, 𝒪) ≃+ H0 W`. Here `E_W` is the actual scheme glued as a pushout of
  open immersions, and the cohomology is Mathlib's `Ext`-based sheaf cohomology.
- Repair found: `RequestProject/SheafCohomology/AffineCech.lean` does not compile at this pin
  (missing imports). It is used through an attributed copy with the imports added. The original is
  untouched.

## October 27: M1. Universal-Weierstrass MUM under the whole change-of-variables group, and base change of `λ` (checked)

**Checked.** Lean 4.28.0, Mathlib `8f9d9cff`, axioms `propext`, `Classical.choice`, `Quot.sound` only.
Receipt: `verification/universal_weierstrass/RECEIPT_2026-10-27_M1.txt`. Details:
`docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §5.

- Closing theorem: `universalWeierstrass_mumford_M1`. The Mumford section is invariant under every
  `C = (u,r,s,t)` (`mumfordSection_change`) and compatible with arbitrary base change through the
  isomorphism `k' ⊗ λ^{⊗12}(W) ≅ λ^{⊗12}(W_{k'})` (`lambdaPow12BCIso_mumfordSection`).
- Cover independence for the cover-moving shears: the refinement comparison (`Glue.lean`,
  `Shear.lean`), with the unique compatible map (`h1Shear_unique`).
- Closes gap 4. Gaps 1–3 (⟨ω,ω⟩, I2, Čech versus `Proj`) remain open; see M2–M4.

## October 26: MUM for the universal Weierstrass family over ℤ[a₁,…,a₆] (route (iii), checked)

**Checked**, with Lean 4.28.0 and Mathlib `8f9d9cff` built from source. Axioms: `propext`,
`Classical.choice`, `Quot.sound` only. The receipt holds the source sha256s, the exact commands,
the exit codes and the `#print axioms` output:
`verification/universal_weierstrass/RECEIPT_2026-10-26_v2.txt`. The statement, its scope and the
remaining interfaces are in `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md`.

- Closing theorem: `ArithCoh.UniversalWeierstrass.universalWeierstrass_mumford`
  (`RequestProject/Mumford/UniversalWeierstrass/Closing.lean`). It imports only Mathlib and the
  eight new `UniversalWeierstrass/*.lean` files, so none of the branch's known-broken modules is in
  its closure.
- Content:
  - `λ(𝒪) = H⁰ ⊗ (H¹)^∨`, built from the actual Čech complex of the standard cover
    `{D₊(Z), D₊(Y)}` of the projective cubic, with `H⁰ = k·1` and `H¹ = k·[x²/y]` computed exactly
    over every ring;
  - `λ^{⊗12} ≅ 𝒪(Δ)`, with the Mumford section `Δ·ell^{⊗12}` going to the canonical section;
  - invariance of that section under scalings (the weight-12 identity) and translations `x ↦ x+r`,
    through transport maps induced by actual ring isomorphisms that are proved to preserve the
    cover;
  - base-change compatibility of the `H¹` generator and of `Δ`, and the classifying map from `Wuniv`;
  - uniqueness up to sign over `ℤ[a]`.
- **Not claimed**: (MUM) in general, or DRR. Open interfaces: `⟨ω,ω⟩ ≅ 𝒪` (not constructed);
  I2 `𝒪(Δ) = ⟨c₂(T_π)⟩`; Čech versus `Proj` sheaf cohomology; coordinate changes with `s`, `t`
  (Čech independence of the cover); the base-change isomorphism `k' ⊗ λ ≅ λ'`; uniqueness from
  equivariance alone (needs `Δ` prime in `ℤ[a]`).
- Not reused: `MumfordPoweredData`, `weierstrass_mumford_trivialization`, `Moduli/*` (they carry
  hypotheses equivalent to the conclusion or arbitrary `Δ`).

## October 12 original derived H1 and geometric Ext trace (seventh iteration)

**No compilation, no new branch, no Actions run.** This source-only
iteration continues the original S6 geometric Serre critical path.

- `SerreLambda/CommonCechH1Naturality.lean` proves that the
  original full S4 Cech H1 comparison is NATURAL for the actual
  derived sheaf-cohomology morphism, using original Yoneda
  `cechClass_map`. It retains torsion.
- `SerreLambda/ArithmeticOriginalTopExtCohomology.lean` adds
  the missing equality of the original top-Ext H1 equivalence
  with the NATIVE `cohomologyLinearMap`.
- `SerreLambda/ArithmeticOriginalTopExtDerivedH1Naturality.lean`
  proves the full derived-H1 target square for coefficient maps,
  not merely the Cech-kernel/cokernel square.
- `SerreLambda/ArithmeticOriginalTopExtGeometricTrace.lean`
  constructs the actual old S6 residue-trace inverse into
  the new original top-Ext S4 finite model, together with the
  forward geometric trace, actual model quasi-isomorphisms and
  the integral cone-determinant equality with the SAME
  old S6 trace map.
- `SerreLambda/ArithmeticOriginalTopExtGeometricTraceHomotopy.lean`
  constructs both finite-model coefficient comparison
  homotopies and the original S6 geometric trace/inverse
  homotopy after transport.

**All new producers are UNCOMPILED PROOF CANDIDATES.**
Three focused `Verification/*Audit.lean` files have been
staged, NOT EXECUTED. Previously independent checked conormal
receipts do not check these sources. See
[the seventh-iteration report](MUMFORD_ORIGINAL_H1_AND_GEOMETRIC_EXT_TRACE_2026-10-12.md).

**Remaining essential mathematics:** identify this SAME embedded
dualizing/Serre trace with intrinsic Grothendieck duality
independently of embedding; construct ONE canonical Mumford
section on original S4/S6 determinant and native Deligne/norm
lines, derive its finite-prime orders including lci corrections,
and prove its GAGA/Quillen/Deligne metric isometry. No
unconditional arithmetic DRR or global Mumford theorem yet.

## October 12 original geometric top-Ext trace cohomology (seventh iteration)

**Source-only continuation; no new branch, compilation or executed audit.**
The intervening commits on the SAME Mumford branch already added actual
S4 derived-H1 naturality and the normalized original Yoneda top-Ext
geometric trace/inverse on the original finite projective models,
including a SOURCE-ONLY two-term chain homotopy.

New `RequestProject/SerreLambda/ArithmeticOriginalTopExtTraceCohomology.lean`
applies precisely that existing ORIGINAL homotopy to the native kernel
and full cokernel of the **negative-dual Hodge** two-term model.
It produces named exact H0 and H1 left-inverse maps and pointwise
identities, retaining integral torsion. It does not introduce an
abstract duality structure, any arbitrary normalization scalar,
or a new trace map.

`Verification/ArithmeticOriginalTopExtTraceCohomologyAudit.lean`
stages narrow `#check` and `#print axioms` endpoints **without
executing them**. No completed kernel proof is claimed for the new file.

**Still open:** intrinsic Grothendieck dualizing/trace comparison and
independence of projective embedding; the one canonical general-genus
Mumford section, its own local orders and native norm/Deligne pairing;
actual oriented GAGA trace and Quillen isometry, then arithmetic degree.

## October 12 original top-Ext Serre for every coefficient L (sixth iteration)

**Source-only, no Lean or new branch.** Extend the previous fixed-embedding
top-Yoneda-Ext adjunction from the structure sheaf to EVERY locally
rank-one original coefficient sheaf L.

New `RequestProject/SerreLambda/` producers:

- `ArithmeticOriginalTopExtSerreTarget.lean`: true Ext-adjunction
  coefficient SHEAF, canonical comparison to original
  `omegaAdj ⊗ L⁻¹`, contravariant functoriality and exact
  pure/triple-section Yoneda normalization.
- `ArithmeticOriginalTopExtSerreDeterminant.lean`: original actual
  two-term S4 Čech map, strict left/right inverse and coefficient
  naturality; the corresponding S6 integral determinant is the
  original trace-induced `SERRE_lambda` followed by the actual
  geometric sheaf map. Equalities identify it with the original
  finite-model trace, arbitrary-cover family and real S4 determinant
  transport, not a newly chosen scalar.
- `ArithmeticOriginalTopExtCohomology.lean` and
  `ArithmeticOriginalTopExtCohomologyNaturality.lean`: actual H0
  kernel and FULL H1 cokernel linear equivalences and their
  transports to the original derived sheaf-cohomology modules;
  H0 equals the native sheaf cohomology map, and actual Čech
  H0/H1 maps commute with original coefficient morphisms.

Three new focused `Verification/ArithmeticOriginalTopExt*Audit.lean`
files were staged but **NOT executed**. All four new
producer modules remain **UNCOMPILED SOURCE CANDIDATES**.
See [sixth-iteration technical handoff](MUMFORD_ORIGINAL_EXT_SERRE_ALL_COEFFICIENTS_2026-10-12.md).

**Not resolved:** intrinsic Grothendieck dualizing/tracial
comparison across different embeddings; canonical general-genus
Mumford section and the orders of that same section; analytic
GAGA/Quillen/Deligne metric equality and absolute arithmetic DRR.
The previously separately kernel-checked conormal exactness
retains its own checked receipt; it does not check these files.


## October 12 original Yoneda Ext → arithmetic adjunction (fifth iteration)

**Source-only continuation, no Lean compilation or new branch.**
The original affine/global conormal cokernel is separately
**kernel-checked** by receipts already on the branch; do not confuse
those older checked bytes with this iteration's uncompiled changes.

The current iteration added:
- `RelativeCanonical/ArithmeticAdjunctionCommonCharts.lean`:
  the original regular-equation and projective-coordinate opens form a
  common *cover*; the already-existing `omegaAdj` has an actual
  common-atlas sheaf isomorphism with the product of the original
  normal/conormal and ambient projective canonical transition factors.
- `RelativeCanonical/ArithmeticExtAdjunctionBridge.lean`:
  specializes the existing real Yoneda Ext atlas descent and proven
  Ext-vs-normal-determinant cocycle to the SAME original arithmetic
  embedding; attaches the equation-change determinant, common-affine
  refinement independence, and two true global Ext/conormal evaluations.
- `RelativeCanonical/ArithmeticExtIntrinsicAdjunction.lean`:
  combines original Yoneda Ext with the intrinsic conormal top exterior
  and actual ambient projective top Kähler sheaf, as genuine sheaf
  isomorphisms rather than symbolic line identities.
- `Mumford/CriticalPathExtSerreLambda.lean`:
  transports the original S4/S6 trace-induced `lambda(O)` integral
  line equivalence into the new original top-Ext-based adjunction
  determinant, without a fresh trace or scalar.

These four source modules are NOT YET COMPILED/AUDITED; the three
corresponding staged `Verification/Arithmetic*Audit.lean` files are
unexecuted. See [the fifth-iteration exact handoff](MUMFORD_TOP_EXT_ARITHMETIC_ADJUNCTION_ITERATION_2026-10-12.md).

**Critical remaining gaps:** intrinsic relative Grothendieck
dualizing/trace comparison and embedding independence; ONE genuine
canonical Mumford section of original native determinant/Deligne
lines with SAME local finite-prime orders; and the same map's
Serre/GAGA–Quillen/Deligne metric isometry and arithmetic-degree
identity. Neither global Mumford nor full arithmetic DRR is claimed.


## October 12 intrinsic adjunction continuation (fourth iteration)

**Now checked by separate exact-source receipts:** the original affine
conormal differential and Kähler projection comparisons and the
**global right-exact original conormal sequence**; see
`verification/original-conormal-cokernels-checked-20261012/STATUS.md`.
This supersedes the historical *uncompiled* label for those specific
earlier producer bytes below, but does NOT prove integral adjunction.

**New source candidates (uncompiled at explicit user direction):**
`RelativeCanonical/ArithmeticConormalIntrinsicExterior.lean`,
`ArithmeticConormalIntrinsicAtlasCoherence.lean`,
`ArithmeticConormalIntrinsicNormalization.lean`, and
`ArithmeticAdjunctionActualTopDifferentials.lean`.
These connect the actual conormal top exterior sheaf to the
global determinant cocycle (independent of free-frame atlas),
prove coefficient **1** on the original equation wedge, and attach
the actual projective ambient top Kähler sheaf and both
intrinsic conormal/normal evaluations to the existing `omegaAdj`.
They are NOT a proof of embedding-independent Grothendieck duality.

See [the fourth-iteration geometric report](MUMFORD_INTRINSIC_CONORMAL_ADJUNCTION_2026-10-12.md)
and the staged unexecuted audit at
`Verification/ArithmeticIntrinsicConormalAdjunctionAudit.lean`.

**Still open:** comparison of that embedded adjunction line with the
intrinsic relative dualizing sheaf, the canonical general-genus
Mumford section and its actual local orders, and the same
section's Serre/GAGA--Quillen metric isometry.

## October 12 source-only conormal continuation (third iteration)

The latest work adds original geometric conormal/cotangent map-identification
candidates, their affine cokernel, and a global right-exact sheaf assembly on
the actual ambient affine cover. Two older archived drafts had **failed Lean
elaboration** on giant equality transitivity; the replacements use narrow
unit-section rewrites. They and the global assembly are **not compiled or
audited**, by explicit instruction. See
[the exact no-compile frontier](DRR_MUMFORD_NO_COMPILE_FRONTIER_2026-10-12.md).

**No final DRR or Mumford theorem has been proved by these commits.**
Global dualizing adjunction/presentation-independence, canonical generic
Mumford section, finite-prime orders, native norm, and GAGA/Quillen
metric identification are the remaining mathematical gates.

## Start here

1. [Global fixed-section integration](DRR_GLOBAL_MUMFORD_FIXED_SECTION_INTEGRATION_2026-10-11.md), especially Iteration 7 for the latest Weierstrass dualizing-sheaf frontier.
2. [Canonical-divisor CP1 producer and exact missing arrows](DRR_CP1_CANONICAL_DIVISOR_ORIGINAL_S6_2026-10-11.md).
3. [Fixed-section Noether bridge](DRR_MUMFORD_SECTION_NOETHER_BRIDGE_2026-10-11.md) and [historical CP2 receipt boundary](DRR_CP2_HASHED_VERIFICATION_FRONTIER_2026-10-11.md).
4. [Frozen target](DRR_STAGE1_CONSTITUTION.md) and [CP1–CP6 dependency map](DRR_CRITICAL_PATH_2026-10-10.md); its working-branch and CI labels are historical.

## Evidence boundary

- The shared CP2 provenance report records six unchanged foundational sources and matching configuration hashes against historical successful Lean 4.28 receipts. Those receipts do not certify the later equation-unit chain or Weierstrass candidates.
- The fixed-section/scalar-rigidity, coprime-powered comparison and Weierstrass iterations explicitly report source candidates without pinned Lean compilation or executed transitive axiom audits. Their symbolic/static tests are separate evidence.
- The original canonical-divisor ratio and its paired audits are likewise source candidates. A merge or preserved audit source is not a proof receipt.
- Conditional lattice descent preserves one fixed scalar; powered-map descent still requires actual geometric powered comparisons. Neither supplies the missing general canonical Mumford section.

## Current critical path

1. For general Mumford, construct the original canonical generic determinant-to-norm-Deligne comparison with its scalar, signs, model independence and base-change compatibility. Complete the original quotient-line finite norm and canonical-divisor independence; the exponent-13 comparison remains open.
2. Prove local orders of that same section against the original global nodal/lci discriminant; then instantiate integral descent and the existing Noether ledger without discarding the infinite-place defect.
3. For the genus-one normalization fixture, the latest source constructs adjunction sheaves on both original Weierstrass charts and compares their normalized residues on the smooth overlap. Next: build the actual two-chart scheme/open embeddings and an integral overlap isomorphism of the adjunction sheaves, including singular overlap; glue them and identify global sections with the original S4/S6 Hodge determinant. Equality on a smooth open does not supply this integral gluing.
4. Arbitrary-line DRR coherence and actual Quillen/Deligne metric normalization remain open. A completed genus-one fixture would not prove the general-genus target.

Before extending these candidates, obtain focused pinned kernel and axiom receipts for their dependency chain. The integration report names the first fixed-section gates; the shared CP2 first new gate is `PrincipalConormalUnit`.

## Historical guides

[CURRENT_WORKFLOW](CURRENT_WORKFLOW.md) retains the October 2 sequence.
The [October 4 route selection](MUM_GLOBAL_ROUTE_SELECTION_2026-10-04.md),
README integration checkpoints, and early fixed-section/Weierstrass iterations
are retained context. Read Iteration 7 before treating an older iteration's
“next” list as current; the newer Noether bridge supersedes the
[generic degree-sign candidate](DRR_MUMFORD_DEGREE_SIGN_MILESTONE_2026-10-11.md).

All Lean sources, audit files, receipts and dated reports are preserved.

### Original unit/tensor and Cartier receiver checked

`ArithmeticPairingCarriers` fixes the LITERAL structure sheaf and tensor
product in the native arithmetic lambda cross-effect. Its negative-Cartier
comparison is induced by the actual O(-E) tensor N → N(-E) multiplication
isomorphism and the existing nonacyclic geometric insertion, retaining full
integral H1. `ArithmeticLambdaIsoCoherence` proves identity/composition/inverse
for the actual coefficient-induced lambda transport. `ArithmeticPairingUnit`
constructs the ordinary unit map and exact evaluation formula; the geometric
unit square is independently checked in `ArithmeticTensorUnitNaturality`.

The receipt `codex-deligne-arithmetic-pairing-20261028` binds628 source/object
owners:297 additional affected focused builds, six narrow fresh owners,269
validated existing groups rechecked,56 unaffected leaves with post-build Lake
hash checks, and21 fully qualified ordinary/type reports. Six reports directly
audit the arithmetic cover determinant and source/target/anchor transport
coherence. One inherited owner needed local coordinate-constructor opacity and
explicit actual LambdaLine endpoints; all three declaration statements are
text-identical. Its original failure and exact repair diff are preserved.

These are ordinary native line maps. The full normalized graded pairing/cube,
intrinsic associativity/symmetry/disjoint-divisor normalization, and actual
cover/embedding/base-change comparison for that SAME pairing remain open.
The standalone ordinary unit covariance draft is still unaccepted. The
independent constant12 Mumford input before9.9 and actual metric comparison
remain separate. Full Deligne paper formalization — ACTIVE.

---

<!-- The section below is the codex/drr-branch copy of this file (drr d8bde1b3f), kept verbatim by the 2026-10-30 merge of codex/drr-branch into codex/mumford-branch. -->

# DRR branch status

Updated 2026-10-12 for `codex/drr-branch`. Reviewed source snapshot:
[`28f4093c`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/28f4093c0fed4047114988d3a9dc822ef6f89c21).
This page is the branch's current navigation and proof-boundary summary;
dated reports remain historical evidence.

## Codex continuation, 2026-10-28

The new checked `DRR/ActualLineNormDefect.lean` derives the consumer scalar from
an actual complex-linear equivalence and actual source/target frames. Its
coefficient composition, frame-independent defect and all-vector norm
characterization have passed a source-bound kernel check and ordinary axiom
audit (nine reports, only the three standard axioms). See
[the current takeover ledger](CODEX_TAKEOVER_STATUS.md) and
`verification/codex-takeover-20261028/actual-line-defect/receipt.json`.
This closes the carrier/scalar transport interface only. The canonical
geometric DRR map and its actual Quillen/Deligne metrics remain open.

## Start here

1. [Canonical-divisor CP1 producer and exact missing arrows](DRR_CP1_CANONICAL_DIVISOR_ORIGINAL_S6_2026-10-11.md).
2. [Historical receipt boundary and first unverified CP2 stage](DRR_CP2_HASHED_VERIFICATION_FRONTIER_2026-10-11.md), followed by the [first-stage quotient proof repair](DRR_CP2_FIRST_UNIT_QUOTIENT_PROOF_2026-10-11.md).
3. [Fixed-section Noether bridge and scalar/sign correction](DRR_MUMFORD_SECTION_NOETHER_BRIDGE_2026-10-11.md).
4. [Frozen target](DRR_STAGE1_CONSTITUTION.md) and [CP1–CP6 dependency map](DRR_CRITICAL_PATH_2026-10-10.md). The latter's working-branch labels, CI status and next-step list are dated; use the newer reports above for this snapshot.

## Evidence boundary

- The CP2 provenance report records matching source/configuration hashes for six unchanged foundational modules against historical successful Lean 4.28 receipts. This is historical evidence for those bytes, not a fresh build or verification of downstream candidates.
- The four canonical-divisor implementation modules and their paired audits are explicitly source candidates without a successful pinned kernel/axiom receipt in their report. The constructed ratio depends on an effective canonical-divisor presentation; it is not the canonical general Mumford comparison.
- The new CP2 equation-unit/plane-adjunction chain is uncompiled in its reports. Its first new verification gate is `PrincipalConormalUnit`, then its audit and dependent modules in order.
- The fixed-section Noether bridge and counterexample audit are also source candidates. Numerical regressions and `#print axioms` commands do not themselves certify Lean proofs.

## Current critical path

1. Construct the native integral finite-norm map for the original quotient determinant lines; prove canonical-divisor choice independence and the genuine exponent-13 comparison `lambda(omega^2) ≃ lambda(O)^13`.
2. Compute finite local orders of that same canonical generic section, with original nodal/lci multiplicities and integral chart gluing. Existing local correction calculations do not identify the orders of a still-missing global section.
3. Instantiate integral local-global descent and identify the original determinant, Deligne and discriminant lines. Reuse the existing fixed-section ledger; its Noether comparison uses the inverse scalar and retains the infinite-place defect.
4. Finish arbitrary-line variation/coherence and the actual GAGA–Quillen–Deligne metric normalization. Full canonical metrized DRR remains open.

## Historical guides

[CURRENT_WORKFLOW](CURRENT_WORKFLOW.md) retains the October 2 sequencing snapshot.
The README's October 10 integration sections, earlier S3/S4/S6 status pages,
and the [degree-sign milestone](DRR_MUMFORD_DEGREE_SIGN_MILESTONE_2026-10-11.md)
are historical context. The later Noether-bridge note supersedes the
degree-sign note's proposed generic finite-sum implementation.

All Lean sources, audit files, receipts and dated reports are preserved.

## 2026-10-29 checked Deligne producer reuse

Full Deligne paper formalization — ACTIVE, §§1–11. The primary algebraic
proof lane is `codex/mumford-branch`; analytical sections/Jorgenson glue are
on `jorgenson/branch`. This DRR status records exact checked donors for
reuse and does not duplicate their source owners or restart outside-paper
standalone arithmetic DRR objectives.

- Mumford `5b54d4585`: explicit derived-category iso from the SAME native
  finite model to the SAME full ambient Cech complex, with exact hom identity;
  four ordinary/type reports and270 source/object owners.
- Mumford `77d9cca2e`: SAME-target derived model comparison triangle,
  uniqueness, identity and composition; six reports and271 owners.
- Mumford `049fba7a8`: actual sheaf tensor-unit naturality/iso square from
  sheafification; two reports and an exact five-owner closure.
- Mumford `b461513f2`: actual literal O/sheafTensor determinant carrier,
  negative-Cartier comparison from actual multiplication and nonacyclic
  insertion, native coefficient-induced lambda identity/composition/inverse,
  and constructed ordinary unit map/evaluation. Twenty-one ordinary/type
  reports,628 source/object owners,303 focused builds,269 validated reused
  groups,56 post-build-qualified leaves. An inherited cover elaboration
  repair retains all three statements and original helper proofs; exact
  diff/original failure are in its receipt.

The last receipt is `verification/codex-deligne-arithmetic-pairing-20261028`
on Mumford. Its source/object bindings must be matched before importing
into this DRR environment; it is not a fresh acceptance of this entire tree.
The ordinary unit covariance draft remains unaccepted/local. These native
ordinary maps do not yet identify the full normalized graded pairing/cube
or prove its actual intrinsic symmetry/associativity/disjoint-divisor and
cover/embedding/base-change coherence.

Independent constant12 Mumford remains required before9.9. Actual canonical
comparison and same-map metrics remain open; the arbitrary-f norm-defect
adapter cannot supply them. No smooth-fibre result is silently extended to
bad reduction. Full Deligne paper remains mandatory; only independent extra
DRR objectives beyond the paper are outside scope.

## Checked Deligne coefficient donor update (2026-10-29)

Mumford remote `ffbc637d2ef8b31c4c2f6028e0012a6f0a12e6b5` now produces
all-q≥2 vanishing for genuine quasicoherent coefficients on the original
arithmetic surface. Actual finite-free restriction frames produce finite
presentation/quasicoherence and hence the same vanishing, with locally
varying ranks allowed. `ArithmeticQuasicoherentAmplitude` and
`ArithmeticBundleAmplitude` have six clean ordinary/type reports and an
exact268-owner closure (two new default-limit owners,266 rechecked published
b461 owners). This is a checked donor inventory, not a DRR-tree import or
whole-branch acceptance. Match source/object closures before consumption.

Higher-rank coefficient vanishing is closed on that checked Mumford lane.
Actual cohomology finiteness/perfect-model/normalized RΓ determinant
attachment, intrinsic pairing/cube/descent, independent constant12 Mumford
and same-map metric comparison remain required paper gates. Full Deligne
paper formalization — ACTIVE; standalone DRR expansion beyond the paper
remains outside the authorized scope.

### 2026-10-31 A06T3C — target 3 (3a) from the named classical input `RelativeDualityTrace`
- New module RequestProject/Deligne/A06T3Classical.lean: `A06.T3.RelativeDualityTrace C` (Prop, classical, not proved) and `h1OmegaDualTarget_of_relativeDuality`. Axioms [propext, Classical.choice, Quot.sound], exit 0, scan clean. Audit Verification/DeligneA06T3ClassicalAudit.lean; receipt verification/universal_weierstrass/RECEIPT_2026-10-31_A06T3C_relative_duality_input.txt.

### 2026-11-14 XSigmaJConstant — cited input C1 (Jorgenson's J constant in genus ≥ 3), stated not proved
- New modules RequestProject/Archimedean/{XSigmaLineHolAtlas,XSigmaSpinDatum,XSigmaJConstant}.lean: `XSigmaJConstant g` (Prop), `xSigmaJ` (Jorgenson's J in the paper normalization: D*D plus explicit ζ(0)·log 4, unnormalized vol, (det Im Ω)^{1/2}|θ[ε/2,ε'/2](0,Ω)|²), `XSigmaSpinDatum` (L⊗L ≅ K on X_σ), spin characteristic ε determined by S and the SymplecticMarking, spin metric (|h|²/A)^{1/2} determined by A. Cites Deligne 11.3, Jorgenson Thm 1.2, Moret-Bailly/Faltings (1.7)–(1.10). Axioms [propext, Classical.choice, Quot.sound], exit 0, scan clean. Audit Verification/XSigmaJConstantAudit.lean; receipt verification/xsigma-j-constant-2026-11-14/RECEIPT.txt. Open: SymplecticMarking existence on X_σ (L6), no NondegChainMarking → SymplecticMarking bridge.

### 2026-11-14 XSigma transport package — `xSigmaJ` data as a plain record over shared objects
- New modules RequestProject/Archimedean/{XSigmaSurfaceData,XSigmaSurfaceDataJ}.lean: `XSigmaSurfaceData C σ hSmooth κ` (L, P, S, PO, A, m) with `atlas : FiniteHolAtlas`, `spinCocycle : LineCocycle`, `spinData : SpinData`, `metric`/`metricO : AtlasMetric`, `lineAtlas`/`lineAtlasO : AtlasPort.LineAtlas`, `period`, `char`/`charα`/`charβ`; `J_eq : D.J = 4 * (D.paperLogDetS + (D.paperLogDetO - log D.vol)/2 - log D.thetaTerm)` (rfl). θ-term and vol are atlas-level (`thetaTerm_eq`, `vol_eq_sum_integral`). Log-dets and ζ(0) unfold to complexFibre* by rfl (ζ(0) also has the explicit heat formula). The defining files are byte-identical on jorgenson/branch. `XSigmaJConstant.surfaceData` applies C1 to records. Axioms [propext, Classical.choice, Quot.sound], exit 0, scan clean. Audit Verification/XSigmaTransportAudit.lean; receipt verification/xsigma-transport-2026-11-14/RECEIPT.txt. Open: existence of XSigmaSpinDatum (assessment in receipt); SpinData → SpinAtlas needs √h; connectedness of X_σ not proved.

### 2026-11-14 XSigmaAnalyticJConstant — cited input C1, analytic-spin variant (number-field curves), stated not proved
- New modules RequestProject/Archimedean/{XSigmaAnalyticSurfaceData,XSigmaAnalyticJConstant}.lean.
  - **The record.** `XSigmaAnalyticSurfaceData C σ hSmooth κ` holds PO, A, a spin `LineCocycle` on `xSigmaLineHolAtlas O PO`, the spin isomorphism h with its laws (`hspin : SpinData`) and a `SymplecticMarking`. There is no algebraic L. `Admissible g` = connected ∧ spin.h0 = 0 ∧ genus = g.
  - **The Prop.** `XSigmaAnalyticJConstant g` = ∃ a, ∀ K C σ hSmooth D sc te, D.Admissible g → 3 ≤ g → D.J sc te = a. It cites Deligne 11.3, Jorgenson Thm 1.2 and Moret-Bailly/Faltings (1.7)–(1.10).
  - **The S term.** It uses the vendored AtlasPort eigenvalues on `D.lineAtlas`, with partition and area read from PO and A and spin metric (|h|²/A)^{1/2}. The zeta function and log-det come from our HeatZetaBridge `constructedZetaContinuation`.
  - **Normalization.** It is Jorgenson's: paperLogDet = logDet + log 4·ζ(0), vol unnormalized, `xSigmaThetaCharNormSq`. The O part is exactly that of XSigmaSurfaceDataJ.
  - **Independence.** `J_indep` (proved): J does not depend on (sc, te).
- Vendored byte-identically from jorgenson/branch at 042e8d509: 46 files (8607 lines) under RequestProject/Jorgenson/Surface/AtlasPort/. This is the closure of IntegratedResolventHilbertBasis, with 0 conflicts and no whole-Mathlib import. Blob hashes are in the receipt.
- Axioms [propext, Classical.choice, Quot.sound], exit 0, scan clean. Audit Verification/XSigmaAnalyticJConstantAudit.lean; receipt verification/xsigma-analytic-j-constant-2026-11-14/RECEIPT.txt.
- Open: existence of an analytic spin datum; existence of SpectralControl/TwoTermExpansion for the spin operator (jorgenson's unvendored heat-trace stack); connectedness of X_σ.
### 2026-11-14 Jorgenson bridge J1/J2 — consumer patches for jorgenson/branch (not built here)
- Patch files under docs/consumer_patches/jorgenson/, mirroring their intended paths (RequestProject/Archimedean/XSigmaAnalyticPaperJBridge.lean, RequestProject/Theta/SpinRefine/{HolSqrtBall,DiscRefinement,RestrictH0,SpinAtlasOfSqrt,SpinSqrtInvariants,SpinAtlasOfSpinData}.lean). They are not modules of this branch: J1 imports Jorgenson's Surface/PaperJ, J2 imports SurfaceSpinAtlas.
  - **J1.** For `D : XSigmaAnalyticSurfaceData`: `paperLogDetS_eq_paperLogDet` (= `PaperJ.paperLogDet D.lineAtlas D.partitionS D.areaS D.metricS`), `logDetS_eq_logDet`, `zetaZeroS_eq_zetaZero` (Lemma62Surface), `thetaTerm_eq_thetaCharNormSq`, `J_eq_paperJ_form`. The O-part (`paperLogDetO`, `vol`) stays on our scheme stack; it is not rfl-identifiable with AtlasPort's.
  - **J2 (generic).** `exists_spinAtlas_of_spinData`: a finite disc refinement, chartwise holomorphic √h, a `SpinAtlas` whose spin line is c gauged by √h, h⁰ equal to h⁰(c), and spin quadratic values preserved on refined-atlas loops. Open: marking transport to the refinement and the characteristic for it.
- Developed in a local, never-pushed preview merge (ours 458824c33 + jorgenson e29a282f4; ours for 8 shared algebraic files, README/BRANCH_STATUS unioned; no import fixes). Axioms [propext, Classical.choice, Quot.sound], every build exit 0, scan clean. Receipt verification/jorgenson-bridge-2026-11-14/RECEIPT.txt.
### 2026-11-14 AnalyticJConstant — cited input C1 over ℂ, any compact connected Riemann surface, stated not proved
- New modules RequestProject/Archimedean/{AnalyticSurfaceData,AnalyticJConstant}.lean.
  - **The record.** `AnalyticSurfaceData M κ` over any compact T2 `M`: a `FiniteHolAtlas`, a spin `LineCocycle` with spin isomorphism h (`hspin : SpinData`), a frame partition and area density A on the atlas, a `SymplecticMarking`. `Admissible g` = ConnectedSpace M ∧ spin.h0 = 0 ∧ genus = g.
  - **The Prop.** `AnalyticJConstant g` = ∃ a, ∀ M D scS teS scO teO, D.Admissible g → 3 ≤ g → D.J scS teS scO teO = a. Cites Deligne 11.3/11.4, Jorgenson Thm 1.2, Moret-Bailly/Faltings (1.7)–(1.10). Supersedes the number-field restriction (Jorgenson decision); XSigmaJConstant / XSigmaAnalyticJConstant kept for compatibility.
  - **All AtlasPort.** S: spin LineAtlas, metric (|h|²/A)^{1/2}. O: trivial line (`scalarLineAtlas` = trivial cocycle's LineAtlas), unit metric, same partition and A. Both log-dets via HeatZetaBridge `constructedZetaContinuation` (zero modes excluded: PositiveIndex Dirichlet series, ζ(0) = c₀ − #ZeroIndex). vol = AtlasPort `complexFibrePartitionHeatAreaIntegral` (`vol_eq_sum_integral`). θ-term `analyticThetaCharNormSq` = `xSigmaThetaCharNormSq` (rfl).
  - **Independence.** `J_indep` (proved) over all four spectral data. Specialization to `XSigmaAnalyticJConstant` NOT proved (needs the complexFibre ↔ AtlasPort unitary identification; open).
  - **Non-vacuity.** Partitions and area densities exist on any atlas (proved). Spin data, markings and spectral data not shown.
- Vendored byte-identically from jorgenson/branch (75ceaeb95, re-checked at 13ab52eac): 8 files, 1446 lines (Surface/AtlasScalar + Degeneration/{PlumbingHolomorphic,GluingAtlas,PlumbingCharts,PlumbingGluing,PlumbingCompactness,PlumbingFamily} + Surface/AtlasPort/PartitionHeatTraceCoefficients); 0 conflicts, no whole-Mathlib, no FaltingsRR. Blob hashes in the receipt.
- Axioms [propext, Classical.choice, Quot.sound], exit 0, scan clean. Audit Verification/AnalyticJConstantAudit.lean; receipt verification/analytic-j-constant-2026-11-14/RECEIPT.txt.
### 2026-11-14 Jorgenson bridge round 2 (items 3 and 2): consumer patches for jorgenson/branch (not built here)
- 17 new patch files under docs/consumer_patches/jorgenson/RequestProject/{Theta/SpinRefine,Archimedean}/. The J1/J2 patches are unchanged.
  - **Item 3 (characteristic).** `transportMarking` gives a `SymplecticMarking R.atlas κ` on an adapted disc refinement (`exists_adapted_marking`; the loops are subdivided, and the curves on M are the same). `periodMatrix_transport` shows the period matrix is unchanged. `spinQuadraticOf_subLoop` is subdivision invariance. `spinQuadratic_eq_spinQuadraticOf` shows the `Classical.choose` witness is irrelevant on a connected M (`exists_const_ratio`: witnesses differ by a constant). `isSpinCharacteristic_transport_iff` / `exists_refined_spin_marking` show that the refined `SpinAtlas` line has characteristic ε. `eq_gauge_of_coeff` is the coefficient form of `spinCocycle (spinAtlasOfSpinData hc) = gauge`. The metric (|h|²/A)^{1/2} itself scales by |λ|; what is invariant is the spectral data (`paperLogDet_metric_scale`).
  - **Item 2.** `AnalyticSurfaceData.J_eq_refined_paperJ`: D.J = `PaperJ.paperJ` of the refined data (scalar data of (R.atlas, A_R); `spinLineAtlas Q`, `spinAnalyticPartition`, `spinAnalyticArea`, `spinAnalyticMetric` = A^{-1/2}) with Ω = D.period and (ε/2, ε'/2). This is term for term the body of `surfacePaperJ`. The `rfl` to `surfacePaperJ` itself is not compiled (its plumbing closure was not built). `J_eq_refined_marked` adds periodMatrix R m' = D.period and the characteristic. No missing independence lemma: Jorgenson's `spectralInvariants_of_common_atlas` applies, via a union atlas (`paperLogDet_refine`), together with a new gauge energy equivalence (`paperLogDet_gauge`).
- Developed in the local, never-pushed preview (merged ours 4264ab8b7 and jorgenson 2a6bd3f15; only conflict BRANCH_STATUS, union). Axioms [propext, Classical.choice, Quot.sound], every build exit 0, 0 warnings, scan clean. Receipt verification/jorgenson-bridge-2-2026-11-14/RECEIPT.txt.

# Jorgenson branch status

Updated 2026-10-12 for `jorgenson/branch`. Published starting point:
[`7ae4c7b5`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/7ae4c7b5f85c3a1f833def840909405e42d8b8cf).
The linked receipts bind the newer checked producer bytes exactly.
This page is the branch's current navigation and proof-boundary summary;
dated reports remain historical evidence.

## Start here

1. [Latest involution, integral-shear and parity frontier](Jorgenson/FORWARD_INVOLUTION_SHEAR_PARITY_20261011.md).
2. [Unshifted infinite theta factorization](Jorgenson/FORWARD_HUMBERT_INFINITE_TSUM_20261011.md).
3. [Theorem 2.4 separating-node correction](Jorgenson/THEOREM24_SEPARATING_COUNTEREXAMPLE_20261011.md).
4. [Proposition 2.2 inverse-polarization rate correction](Jorgenson/FORWARD_PROP22_INVERSE_RATE_REPAIR_20261011.md).
5. [Metric conventions and source reading notes](STAGE1B_METRIC_REFERENCE_JORGENSON.md).
6. [Checked all-integer-shear theta milestone and exact receipts](Jorgenson/INTEGER_SHEAR_KERNEL_MILESTONE_20261012.md).
7. [Full-paper endpoint bisection and first missing producers](Jorgenson/END_TO_END_BISECTION_20261012.md).
8. [Checked arbitrary-genus one-node theta producer](Jorgenson/FINITE_THETA_ONE_NODE_KERNEL_MILESTONE_20261012.md).
9. [Checked coercivity from convergent period blocks](Jorgenson/FINITE_PERIOD_COERCIVITY_MILESTONE_20261012.md).
10. [Checked one-node theta polarization factor](Jorgenson/FINITE_THETA_POLARIZATION_MILESTONE_20261012.md).
11. [Checked finite coercivity from strict positivity](Jorgenson/FINITE_POSITIVE_COERCIVITY_MILESTONE_20261012.md).
12. [Checked positive determinant from strict positivity](Jorgenson/FINITE_POSITIVE_DETERMINANT_MILESTONE_20261012.md).
13. [Checked pure-imaginary theta nonvanishing](Jorgenson/FINITE_THETA_NONVANISHING_MILESTONE_20261012.md).
14. [Checked literal flat-coordinate Fourier modes](Jorgenson/FLAT_TORUS_FOURIER_MODES_MILESTONE_20261012.md).
15. [Checked quotient-torus Fourier basis bridge](Jorgenson/FLAT_TORUS_FOURIER_BASIS_MILESTONE_20261012.md).
16. [Checked unbounded Hilbert diagonal graph and finite-mode core](Jorgenson/HILBERT_DIAGONAL_GRAPH_MILESTONE_20261012.md).
17. [Checked literal finite trigonometric differential core](Jorgenson/FLAT_TORUS_TRIG_POLYNOMIAL_MILESTONE_20261012.md).
18. [Checked self-adjointness of the maximal real diagonal graph](Jorgenson/HILBERT_DIAGONAL_SELFADJOINT_MILESTONE_20261012.md).
19. [Checked actual quotient finite-polynomial differential values](Jorgenson/FLAT_TORUS_DIFFERENTIAL_POLYNOMIAL_MILESTONE_20261012.md).
20. [Checked actual quotient differential graph closure](Jorgenson/FLAT_TORUS_CLOSED_LAPLACIAN_MILESTONE_20261012.md).
21. [Checked explicit elliptic coercivity and Fourier heat convergence](Jorgenson/FLAT_TORUS_HEAT_SUMMABILITY_MILESTONE_20261012.md).
22. [Checked square-lattice Poisson reciprocity and reciprocal-time bound](Jorgenson/FINITE_GAUSSIAN_POISSON_MILESTONE_20261012.md).
23. [Checked actual Fourier heat reciprocal-time growth](Jorgenson/FLAT_TORUS_HEAT_GROWTH_MILESTONE_20261012.md).
24. [Checked actual complex-period coordinate metric](Jorgenson/FLAT_TORUS_METRIC_COORDINATES_MILESTONE_20261012.md).
25. [Checked actual complex-period lattice quotient](Jorgenson/FLAT_TORUS_COMPLEX_QUOTIENT_MILESTONE_20261012.md).
26. [Checked actual square-Gaussian two-term expansion](Jorgenson/SQUARE_GAUSSIAN_EXPANSION_MILESTONE_20261012.md).
27. [Checked actual unit-square Fourier heat expansion](Jorgenson/SQUARE_TORUS_HEAT_EXPANSION_MILESTONE_20261012.md).
28. [Checked actual complex-period quotient homeomorphism](Jorgenson/FLAT_TORUS_COMPLEX_HOMEOMORPH_MILESTONE_20261012.md).
29. [Checked genuine circle derivative Fourier multipliers](Jorgenson/CIRCLE_FOURIER_DERIVATIVE_MILESTONE_20261012.md).
30. [Checked actual torus Fourier Fubini identities](Jorgenson/FLAT_TORUS_FOURIER_FUBINI_MILESTONE_20261012.md).
31. [Checked genuine torus partial derivative multipliers](Jorgenson/FLAT_TORUS_FOURIER_DERIVATIVES_MILESTONE_20261012.md).
32. [Checked uniquely named Fourier Haar instances](Jorgenson/FLAT_TORUS_FOURIER_FUBINI_NAMES_MILESTONE_20261012.md).
33. [Checked analytic and closed-operator joint import](Jorgenson/FLAT_TORUS_ANALYTIC_CLOSED_IMPORT_MILESTONE_20261012.md).
34. [Checked actual second-derivative differential graph inclusion](Jorgenson/FLAT_TORUS_SMOOTH_GRAPH_MILESTONE_20261012.md).
35. [Checked genuine polynomial first and second derivative data](Jorgenson/FLAT_TORUS_SMOOTH_POLYNOMIAL_MILESTONE_20261012.md).
36. [Checked actual C2 differential graph closure equality](Jorgenson/FLAT_TORUS_SMOOTH_CLOSURE_MILESTONE_20261012.md).
37. [Checked actual Euclidean period-coordinate area transport](Jorgenson/FLAT_TORUS_AREA_COORDINATES_MILESTONE_20261012.md).
38. [Checked actual unit-cell projection to Fourier Haar measure](Jorgenson/FLAT_TORUS_CELL_MEASURE_MILESTONE_20261012.md).
39. [Checked actual normalized complex-period quotient area](Jorgenson/FLAT_TORUS_PERIOD_CELL_MILESTONE_20261012.md).
40. [Checked genuine L2 measurable-equivalence unitary](Jorgenson/LP_MEASURE_EQUIV_MILESTONE_20261012.md).
41. [Checked actual complex-period geometric L2 unitary](Jorgenson/FLAT_TORUS_COMPLEX_L2_MILESTONE_20261012.md).
42. [Checked actual complex-cover C2 differential transfer](Jorgenson/FLAT_TORUS_COMPLEX_C2_MILESTONE_20261012.md).
43. [Checked original continuous representatives and geometric area mass](Jorgenson/FLAT_TORUS_COMPLEX_L2_CONTINUOUS_MILESTONE_20261012.md).
44. [Checked actual constant kernel and zero multiplicity](Jorgenson/FLAT_TORUS_ZERO_MODE_MILESTONE_20261012.md).
45. [Checked inverse original-cover C2 derivative construction](Jorgenson/FLAT_TORUS_COMPLEX_C2_INVERSE_MILESTONE_20261012.md).
46. [Checked actual original-complex C2 graph closure](Jorgenson/FLAT_TORUS_COMPLEX_GRAPH_MILESTONE_20261012.md).
47. [Checked actual geometric Fourier basis and spectral equations](Jorgenson/FLAT_TORUS_COMPLEX_SPECTRUM_MILESTONE_20261012.md).
48. [Checked original-complex closed self-adjoint differential operator](Jorgenson/FLAT_TORUS_COMPLEX_CLOSED_MILESTONE_20261012.md).
49. [Checked actual scalar zeta removable formula at zero](Jorgenson/RIEMANN_ZETA_ZERO_REGULARIZATION_MILESTONE_20261012.md).
50. [Checked narrow scalar heat and zeta interface extraction](Jorgenson/HEAT_ZETA_INTERFACE_MILESTONE_20261012.md).
51. [Checked actual torus spectral control and square Mellin inputs](Jorgenson/FLAT_TORUS_ZETA_INPUTS_MILESTONE_20261012.md).
52. [Checked narrow heat-to-spectral-counting proof extraction](Jorgenson/HEAT_SPECTRAL_COUNTING_MILESTONE_20261012.md).
53. [Checked narrow positive spectral gap and heat decay](Jorgenson/HEAT_SPECTRAL_GAP_MILESTONE_20261012.md).
54. [Checked narrow regularized heat Mellin remainder](Jorgenson/HEAT_MELLIN_REMAINDER_MILESTONE_20261012.md).
55. [Checked actual square theta functional-equation data](Jorgenson/SQUARE_THETA_FE_PAIR_MILESTONE_20261012.md).
56. [Checked narrow positive heat Mellin convergence](Jorgenson/HEAT_POSITIVE_MELLIN_CONVERGENCE_MILESTONE_20261012.md).
57. [Checked actual square completed Mellin function](Jorgenson/SQUARE_THETA_COMPLETED_MELLIN_MILESTONE_20261012.md).
58. [Checked positive spectral inverse-power summability](Jorgenson/HEAT_POSITIVE_DIRICHLET_SUMMABILITY_MILESTONE_20261012.md).
59. [Checked actual square Mellin zeta regularization](Jorgenson/SQUARE_ZETA_REGULARIZATION_MILESTONE_20261012.md).
60. [Checked positive spectral Mellin Dirichlet identity](Jorgenson/HEAT_MELLIN_DIRICHLET_MILESTONE_20261012.md).
61. [Checked actual square spectral zeta Dirichlet identity](Jorgenson/SQUARE_SPECTRAL_ZETA_DIRICHLET_MILESTONE_20261012.md).

## Evidence boundary

The 2026-10-12 integer-shear milestone now has a successful five-module
focused build, nine standard-only transitive axiom reports, and two checked
regression examples. Its exact source manifest supersedes historical
draft/uncompiled headers only for those five files. It proves the full
shifted outer-`tsum`/Fubini transport for every integral shear.

The six-module arbitrary-genus one-node closure now also passes, with 13
standard-only axiom reports and three regression examples. It constructs
the actual Gaussian lattice bound, absolute theta/Fubini transport, and
one-node unnormalized log-norm limit from explicit coefficient hypotheses.
Its exact receipt supersedes candidate headers only for those six files.

The new finite-period coercivity producer also passes three standard-only
reports and two examples. Entrywise convergence to a fixed coercive block
now produces the uniform family bound used by the one-node limit. The
fixed limiting coercivity and actual geometric identification remain inputs.

The finite-theta polarization producer also passes four standard-only
reports and two examples. Its exact block determinant supplies the half-log
normalizing factor for the zero-argument theta limit. Actual period-block
identification and limiting positivity remain inputs.

The strict-positive finite quadratic-form producer also passes one
standard-only report and two examples. Compactness now supplies the numeric
coercivity constant required by the convergent-period bridge; geometric
strict positivity remains an explicit input.

The positive-determinant producer also passes two standard-only reports
and two examples. Matrix injectivity and a nonsingular identity-to-matrix
segment now derive the determinant sign from strict quadratic positivity.

The pure-imaginary theta producer also passes three standard-only reports
and two examples. Positivity of its actual summands proves real part at
least one and nonvanishing for this explicit zero-characteristic case.

The flat-coordinate Fourier-mode producer passes thirteen standard-only
reports and two examples. Literal first/second partial differentiation,
integer periodicity and positive nonzero-mode eigenvalues are established.
The quotient, geometric operator/domain and Kronecker determinant remain open.

The quotient Fourier-basis bridge passes three standard-only reports and
two examples. Actual (R/Z)^2 Fourier monomials pull back to the checked
plane waves, and their L2 classes give a complete probability-Haar basis.
Closed operator/domain and geometric normalization remain open.

The unbounded diagonal graph producer passes seven standard-only reports.
It constructs a closed densely defined operator and proves equality of its
graph with the closure of finite eigenpair combinations. Identifying the
actual torus differential graph remains a separate concrete obligation.

The finite trigonometric polynomial producer passes eight standard-only
reports and two examples. Actual finite sums are differentiated, and their
literal coordinate differential values have the computed coefficients.
Connecting their quotient graph to the closed graph remains the next step.

The real diagonal graph is now proved self-adjoint from its actual adjoint
relation and complete-basis expansions. This supplies the operator-theoretic
input once the actual torus differential graph has been identified.

The actual quotient finite-polynomial differential value is now constructed
from real derivatives and proved continuous with the calculated coefficients.
Closing the span of these actual input-output pairs remains the next gate.

The operator is now constructed from the closure of actual differentiated
quotient-polynomial pairs. Its full Fourier-coordinate graph, closedness,
dense domain and self-adjointness are proved. The full smooth-domain
comparison, complex-period metric and area, and Kronecker determinant remain open.

An explicit sum-of-squares coercivity bound now controls the computed
Fourier eigenvalues. The actual heat exponential series is summable at
every positive time, by domination by the checked lattice Gaussian.
The small-time coefficients and determinant evaluation remain open.

The actual two-dimensional isotropic lattice Gaussian now satisfies Poisson
reciprocity and an explicit C/s bound at small positive time. This supplies
the correct-dimensional majorant for the flat Fourier heat series; the
nonrectangular leading coefficient and determinant remain open.

The actual elliptic Fourier heat sum now has an explicit C/t upper bound
for a concrete small-time interval, by the checked Poisson majorant.
This does not yet give the leading coefficient or the determinant.

The actual complex-period coordinate map is now a proved continuous
real-linear equivalence, and its Euclidean pullback supplies the explicit
Gram matrix, determinant and inverse. Quotient and area identifications
remain open.

The continuous inverse-period coordinate map now has kernel exactly
Z+(a+i*b)Z, is surjective onto (R/Z)^2, and yields the actual additive
quotient equivalence. Topological, smooth and measure identification
remain separate.

The actual isotropic square-Gaussian sum now has proved leading term 1/s,
zero constant term and explicit O(s) remainder. Integer-frequency gap,
large-time exponential decay and Poisson produce this expansion. Geometric
normalization and the Kronecker constant remain open.

The actual unit-square Fourier heat sum now has proved leading coefficient
1/(4*pi), zero constant coefficient and explicit O(t) remainder. This
supplies the actual two-term analytic expansion for that computed spectrum;
geometric comparison and Kronecker determinant evaluation remain open.

The literal complex-period quotient is now homeomorphic to the actual
unit-torus Fourier carrier by the constructed coordinate map. Continuity
and openness are proved through actual quotient maps; smooth and area
normalization comparisons remain separate.

Actual circle derivatives now have their proved first- and second-order
Fourier multipliers by integration by parts, including zero frequency.
This supplies an analytic bridge toward the full smooth-domain operator
comparison, with two-dimensional and geometric gates still open.

Both coordinate-order Fubini identities now hold for the actual
probability-Haar torus Fourier coefficients. The actual measure-preserving
product identification and compact integrability are proved.

The exact Fourier multipliers for genuine first partial derivatives
are now proved on both actual quotient-torus coordinates, with no
spectral-identification premise and with zero frequency included.

The Fubini Haar instances now have explicit unique names, preserving the
proved identities while avoiding a public generated-name collision with
the actual closed-operator branch.

The actual analytic Fourier derivative branch and the accepted closed
differential operator now pass a joint ordinary-import audit. Explicit
instance names repair the integration collision without mathematical
changes or modifications to the closed-operator predecessors.

Actual continuous second-coordinate derivatives now produce the literal
Laplacian, its derived Fourier multiplier, and membership of its actual
L2 pair in the accepted closed graph. The derivative hypotheses are
ordinary real HasDerivAt equations; no spectral comparison is assumed.

Actual finite quotient polynomials now construct all continuous first
and second derivatives used by the coordinate Laplacian, and their
resulting differential values equal the existing literal polynomial
values. This supplies genuine smooth-domain approximation inputs.

The full actual C2 coordinate differential graph now has exactly the
accepted self-adjoint operator graph as its closure. Both components are
approximated by genuine differentiated finite quotient polynomials.
Complex-quotient smooth atlas/area and determinant normalization remain
separate geometric and analytic endpoints.

The literal complex-period coordinate map now has its actual Euclidean
area pushforward proved, with determinant b and density |b^{-1}|.
This makes the required geometric normalization explicit.

The actual Euclidean unit-cell quotient projection is now proved
measure-preserving for precisely the probability-Haar measure used by
the complete Fourier basis. The geometric normalization is constructed
from the original quotient map.

The actual normalized Euclidean period-cell measure now descends to the
original complex-period quotient and is carried exactly to probability
Haar by its constructed homeomorphism. This removes the measure
identification premise; L2 and geometric differential transfer remain next.

A genuine L2 pullback unitary is now constructed from any proved measure-preserving measurable equivalence, with inverse and surjectivity derived on actual representatives.

The actual normalized geometric-area L2 space on the original complex-period quotient is now unitarily identified with Fourier L2 by its constructed homeomorphism. Literal representatives and norm preservation are proved.

Ordinary first and second derivatives on the original complex covering plane now produce the actual coordinate C2 data, with a proved literal inverse-Gram Laplacian identity. The raw Euclidean metric and normalized L2 area are recorded separately.

Actual compactness and total normalized geometric-area mass are proved for the complex quotient. Its unitary now identifies every original continuous function with its literal Fourier-coordinate L2 representative.

The actual closed differential operator has precisely the constant kernel, and the complete computed spectral enumeration has zero multiplicity one.

The reverse original-cover derivative construction now passes: actual torus C2 data produce ordinary derivatives on the complex covering plane, with inverse continuous-function maps and the literal differential identity.

The actual original-complex C2 differential graph now has exactly the proved geometric-unitary image of the coordinate closed operator graph as its closure. Both function and differential components use the actual normalized Euclidean quotient area.

The actual geometric L2 space now has its complete Fourier Hilbert basis, and the closure of the original-complex C2 differential graph is characterized by the computed eigenvalue equations.

The original-complex differential operator is now constructed from the actual C2 graph. Its exact graph, closedness, dense domain, Fourier representation and self-adjointness are proved on the actual normalized Euclidean quotient L2 space.

The actual Riemann zeta function now has a proved removable formula at zero and an explicit completed finite value. This is a scalar analytic prerequisite for the future Kronecker calculation, not yet the torus spectral zeta or determinant.

The generic scalar heat/zeta interface is now checked in a one-module closure, with exact unchanged-proof-body provenance and no imports of the unrelated geometric frontier.

The actual torus now supplies every spectral-control field, and the actual square Poisson expansion supplies the complete two-term Mellin input with constant coefficient zero and exact zero multiplicity one. The determinant anchor remains downstream.

The existing generic heat-to-counting proofs now pass in a two-module closure with exact unchanged-body provenance. Finite bounded spectral intervals and the quantitative counting bound are derived from heat control.

The narrow unchanged-body spectral-gap and exponential-decay producers now pass. The positive gap and whole positive-heat tail bound follow from spectral heat control, rather than additional spectral hypotheses.

The narrow regularized heat remainder now has a genuine convergent and holomorphic Mellin transform across zero, with all four audit reports checked. The actual square-torus spectral-zeta evaluation remains open.

The actual square Gaussian theta sum now supplies the full analytic functional-equation data: continuity, rapid decay, Poisson reciprocity and both computed constant terms. No determinant value is assumed.

The positive heat trace now has a checked Mellin integral on Re(s)>1 in a five-module closure. Its small-time and large-time bounds are derived, while Dirichlet interchange remains a separate producer.

The actual square completed Mellin function now has an entire regular part, its functional equation, both residues and a proved finite-part limit. That finite part remains an actual integral to evaluate.

Positive inverse-power summability for p>1 is now derived from the genuine heat integral by finite-sum bounds. It is not supplied as an analytic hypothesis.

The square Mellin zeta regularization is now constructed explicitly, with value -1 at zero and complex differentiability away from1. Identification with the positive spectral Dirichlet series and its determinant evaluation remain separate checks.

The positive heat Mellin transform now equals Gamma(s) times the absolutely convergent positive spectral Dirichlet series on Re(s)>1, with the summability and interchange hypotheses derived.

The explicit square zeta function now agrees with the actual positive Fourier spectral Dirichlet sum on Re(s)>1, completing the analytic continuation construction for that computed spectrum. The eta/Kronecker evaluation and paper-level geometric identifications remain open.

Other forward candidates retain their existing evidence status. Independent
symbolic/numerical checks are not kernel receipts. No full Lean-certified
Theorem 2.4, actual compact homology A-cycle action, or meeting of forward
and reverse proofs is established. The first 2,300-root permitted build
stopped on a memory allocation failure in `FiniteChartGluing` after 29 new
compiler passes; it did not pass as a whole. Parshin sources and dependency
closures reaching them remain excluded. The subsequent focused one-node checks repaired the three older
prerequisites and validated the three new analytic producers and their audit.
Current checks use small import/declaration bisections and preserve passing
artifacts; another full-scope run is not scheduled under that instruction.

## Checked import cleanup

The empty `Main` starter cleanup and two shared geometry import repairs are
now reused from checked Faltings commits `5cccc448` and `03bcf3a5`. All 51
sources in the geometry closure and all three build configurations match
the successful donor binding exactly. The two geometry changes only replace
the umbrella import with explicit dependencies; their mathematical lines
are unchanged. The previously failing `FiniteChartGluing` passes in that
matched donor closure, with 19 affected-source checks accepted. The exact
source-reuse evidence is in
`verification/jorgenson-import-cleanup-20261012/`.

This checked reuse does not turn the earlier interrupted full-scope attempt
into a passing full branch build. Narrow proof checks remain the current
strategy.

## Current critical path

1. Connect the checked arbitrary-genus one-node theta limit to the actual period family and its normalized metric, including the genuine polarization determinant factor. The series proof uses two applications of dominated convergence; quantitative tail or simultaneous multi-node machinery is unnecessary for the adjacent-genus recurrence.
2. Produce the actual compact nonseparating family, integral homology/characteristic transport, normalized period comparison and its Schur/coefficient limits. Abstract coefficient identities do not supply this geometry. The explicit genus-two curve is an optional stepping stone, not the arbitrary-genus endpoint.
3. Supply the matched actual scalar/spin determinant limits of Theorems 3.11/3.12 and the genuine elliptic anchor a(1)=0. The flat-torus spectrum and Kronecker-limit evaluation remain missing; a stored `a1_eq_zero` field does not prove them.
4. Prove the sphere spectral evaluation in Theorem 6.3 and identify the actual composite Deligne metric defect. Reuse original Green/residue insertion and constructed zeta scaling with their remaining geometric hypotheses visible.
5. Complete the original metric comparisons in Theorems 7.3/7.4 and the canonical isometry in Theorem 9.2. Full general-rank IC2 data is an additional paper endpoint beyond the rank-one DRR specialization.

The checked all-integer-shear/Fubini identity remains reusable at its exact
receipt, but it does not replace the arbitrary-genus or geometric producers.
A separating node with nonvanishing limiting theta constant has no log-log
term. The inverse-polarization remainder is reciprocal-logarithmic
`O(1/T)`, not `O(|tau|)`. These corrections do not by themselves disprove
Deligne's final constant formula. Section 9's convention/sign question
remains provisional pending actual tensor/dual and norm normalization.

## Branch and historical-guide notes

At this review, GitHub branch search returned only `jorgenson/branch` among
Jorgenson-named branches. A direct read of the reverse ref named in older
notes returned 404. Forward/reverse names and “live” checks in the dated
milestone reports describe their authoring snapshots; this index does not
assert those refs still exist or that their work was proved.

[CURRENT_WORKFLOW](CURRENT_WORKFLOW.md) and the README's common integration
checkpoints are inherited historical context. Earlier forward milestones
remain useful derivations; use the latest parity report and the two explicit
source corrections when deciding what remains.

All Lean sources, audit material and dated reports are preserved.

