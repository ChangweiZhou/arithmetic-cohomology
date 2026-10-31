# Jorgenson's paper: statement-by-statement status

The paper is J. Jorgenson, *Degenerating hyperbolic Riemann surfaces and an evaluation of the
constant in Deligne's arithmetic Riemann-Roch theorem*. This is the 30 May 2019 version, PDF
SHA-256 `4d5994f70df575f0b87a0a04cc2d96c7d07e45d84e04a669f755dff925c9c9b4`.

**Legend.**

- **Proved**: the referenced declaration is compiled and audited with ordinary axioms.
  This label alone does not prove that a conditional/interface statement is the full printed theorem;
  actual geometric carriers, hypotheses, canonical maps and metrics must also be identified.
- **Proved (input)**: proved from an explicitly named input, which is listed.
- **Open**: not yet formalized.

The paper's own proofs cite external results; those appear under "Cited inputs".

**Source-fidelity gates:** see [the hostile-audit response](HOSTILE_AUDIT_RESPONSE_20261028.md).
In particular D1b still lacks the actual symplectic marking; the cylinder is an infinite
model, not the compact-surface heat trace; grafted metrics are not uniformizing metrics;
and the complex-fibre omegaAdj–Kähler isomorphism is not integral derived duality.
Independent Mumford, intrinsic pairing descent, actual Quillen metrics and all remaining
printed-paper hypotheses remain open until their own geometric producers are checked.

## Section 0–1: Quillen metrics and the Mumford isomorphism

| Item | Status | Lean / notes |
|---|---|---|
| (0.5)–(0.7) spectral zeta, det*, Quillen norm | Proved for the flat torus, P¹ and the spin covers | heat-zeta and determinant modules; no general compact-surface construction yet |
| Prop 1.1 (Polyakov) | j = 0 proved from Seeley's theorem. On X_σ: the Duhamel heat-trace variation is proved (`heatTrace_hasDerivAt`, `heatTrace_sub_eq_integral` in `ForwardJorgensonConformalHeatVariation`; the conformal resolvent family and Hellmann–Feynman are in `ForwardJorgensonConformalDuhamel`). The weighted spectral trace is in `ForwardJorgensonWeightedSpectralTrace`. For the actual determinants: `polyakov_surface_curvature` (`ForwardJorgensonPolyakovSurface`). It proves zero-mode invariance, cutoff matching, the constant term and the curvature law. `ForwardJorgensonPolyakovSurfaceV` constructs V and proves the three hypotheses (`polyakov_surface_V_curvature`, `polyakov_surface_scalar`). `UniformSeeley` is proved (`UniformHeat/Polyakov.lean`, `ComplexFibreSmoothWeight.uniformSeeley`), so `polyakov_surface_curvature_unconditional` holds for any (L, H) with no hypothesis and `polyakov_scalar_unconditional` assumes only that X_σ is connected. The scalar theorem is assembled in `ForwardJorgensonPolyakovSurfaceFinal`: `polyakov_scalar` gives log det(e^Φ A) − log det(A) = log vol₁ − log vol₀ − (1/12π)(∫ΦK₀ + ¼∫ΦΔ₀Φ). The zero modes are proved to be the constants, and the unit metric is proved flat. The only remaining hypothesis is that X_σ is connected. Seeley's coefficient is also proved, now proved on X_σ as a diagonal heat-kernel integral, `exists_complexFibreSeeleyWeightedHeatTraceAsymptotic_of_flat_line` in `ForwardJorgensonSeeleyWeighted`) | `Polyakov.proposition_1_1`, `logDet_variation`, Mellin step `derivValue_neg_t_deriv`. Exact on P¹ and the torus under constant rescaling (Lemma 6.2) |
| Thm 1.2 | Proof formalized from cited inputs; g = 1 proved unconditionally | `theorem_1_2` (`ForwardJorgensonTheorem12`): inputs are Moret-Bailly Thm 2.9 (1.7), Faltings (1.8)–(1.10), Serre duality (1.12) and Deligne's factor. The printed (1.13) needs bracket exponent −1/2. g = 1: `theorem_8_2` |
| Def 1.3, a(0) | Proved | `deligneA0Jorgenson`, metric-independent |

## Section 2: degeneration of holomorphic data

| Item | Status | Notes |
|---|---|---|
| Prop 2.1, 2.2 (Fay period asymptotics) | Open (cited: Fay [F2]) | Wentworth branch: Fay plumbing series |
| Cor 2.3, Thm 2.4 (theta-norm limit) | Proved (input: Prop 2.2), one node, irreducible limit | `corollary_2_3`, `theorem_2_4` (`ForwardRiemannThetaDegeneration`): genus-g theta, dominated convergence of the theta series, Schur complement for det Im Ω. The printed Thm 2.4 constant log 2 must be ½ log 2 (forced by Cor 2.3); it cancels in Thm 3.13 |

## Section 3: proof of Deligne's conjecture

| Item | Status | Notes |
|---|---|---|
| Defs 3.1–3.3, Props 3.4–3.5 | Open (cited: [Lu], [JoLu1]) | Relative spectral theory with cusps |
| Lemma 3.6 (collar length) | Main term proved; input: Wolpert's metric comparison | `ForwardJorgensonCollar`: collar model metric has curvature −1 (`curvature_eq`); circle lengths are minimized at the core (`circleLength_ge`); ℓ/2π = 2π/(−log\|τ\|²) (`core_length`); the ratio form used in Thm 3.13 is `lemma_3_6_ratio` |
| Props 3.8, 3.10, Thm 3.11 | Thm 3.11 deduction proved (inputs: Props 3.8, 3.10, relative Polyakov); compact-endpoint form stated as cited input C3 | `ZetaContinuity.theorem_3_11`. C3 is `CitedInputs.Theorem311Compact` / `CitedInputC3` (`ForwardJorgensonCitedInputs`): c(X_{ℓ,1}) − c(X_{ℓ,0}) → c(X′₁, µ′₁) − c(X′₀, µ′₀) for same-rate grafted plumbing pairs, with µ′ the background metric of the base. That form also cites the sev continuity the paper does not derive (review M3). Printed misprints: see "Misprints" below |
| Thm 3.12 | ℓ → 0 deduction proved (inputs: §4 Thms 4.1, 4.3, 4.5), with the **cusped** endpoint; target shape C4 stated | `ZetaContinuity.theorem_3_12`: ζ′(0) is continuous under uniform heat-trace control (`derivValue_tendsto`, dominated convergence of the finite-part Mellin integral) and additive (`derivValue_sub`). Its limit is the cusped pair (Thm 4.1), not the compact normalizations (review M2; docstring fixed). Target C4 is `CitedInputs.Theorem312Compact` / `TargetC4`. It splits as `Theorem312Cusped` + `SCuspErasing` (Thm 4.2 + r-independence, `SCuspErasingLimit`, `SCuspErasingRIndependence`). The cusped S-operator does not exist yet, so that split is vacuous until it does (`theorem312Compact_iff_exists_cusped`) |
| Thm 3.13, a(g) = (1−g)a(0) | Deduction proved; inputs open | `theorem_3_13`, `adjacent_difference` (`ForwardJorgensonGenusLaw`). The (3.5) theta cancellation is proved from Lemma 3.6. The `OneNodeDegeneration` inputs (Thms 1.2, 2.4, 3.11, 3.12, Lemma 3.6 for actual families) are open |

## Section 4: relative hyperbolic spectral theory for S

| Item | Status | Notes |
|---|---|---|
| Thms 4.1–4.3 (heat-kernel convergence) | Open | Wentworth: frozen-coefficient heat parametrix and Volterra correction |
| Def 4.4, Thm 4.5, Def 4.6 | Open | |

## Sections 5–6: a(0)

| Item | Status | Lean |
|---|---|---|
| Lemmas 5.2, 5.3 | Superseded by a direct spectral proof of Thm 5.1 | |
| Lemma 6.2 on a genus-g surface | Proved for the actual Laplacian on X_σ (Wentworth infrastructure); input: positive total area | `Lemma62Surface.lemma_6_2`, `logDet_scale`, `vol_scale` |
| Thm 5.1 | Proved (spectral input) | `theorem_5_1` |
| Prop 6.1 (Vardi) | Proved (spectral input) | `proposition_6_1`; continuation in `ForwardSphereZetaContinuationCore` |
| Lemma 6.2, (6.3) at g = 0, (6.4) | Proved | `lemma_6_2`, `zetaO_zero_genus_zero`, `volumes_6_4` |
| §6 determinants and structure constants | Proved | `determinants_section_6` (constant **3** for µ_ca; the printed 1 is a typo), `structureConstants_section_6` |
| Thm 6.3 | Proved (spectral input) | `theorem_6_3`, which equals `jorgensonA0` |
| Additional Remark, a(0) = 6c_{Δ^c,Ar} | Proved | `a0_eq_six_cDeltaC_Ar` |

**Spectral inputs discharged** (`ForwardJorgensonA0Unconditional*`): the determinants are defined intrinsically from the eigenspaces of the actual scalar and spin Laplacians and the unique continuation of their spectral zetas; `theorem_5_1_unconditional`, `proposition_6_1_unconditional`, `determinants_section_6_unconditional`, `theorem_6_3_unconditional`, `jorgensonA0_unconditional`, `a0_eq_six_cDeltaC_Ar_unconditional`. Modelling caveats: eigenspaces are C² (scalar) / polynomial (spin) and are shown to exhaust L²; elliptic regularity of L² eigenfunctions is not formalized.

Spectral input for this section:

- Δ_O on the round sphere has eigenvalues n(n+1) with multiplicity 2n+1.
- Δ_S = D²|_S has eigenvalues (k+1)² with multiplicity 2(k+1).
- The scalar spectrum is now proved for the round sphere S² ⊂ ℝ³ (`ForwardSphereSpectrum`):
  spherical harmonics H_n are eigenfunctions with eigenvalue n(n+1); dim H_n = 2n+1; their span is
  dense in C(S²) and in L²(S²); and they are orthogonal across degrees. The existing sphere zeta is
  the spectral zeta of these eigenspaces (`sphereSpectralZeta_eq_spectral`).
- `ForwardSphereSpectrumComplete`: Δ_S is symmetric. Every C² eigenfunction lies in some H_n, so
  the spectrum is exactly {n(n+1)} (`sphere_spectrum_eq`, `sphere_eigenspace_eq`).
- `ForwardSphereStereographic`: under inverse stereographic projection the round metric is
  µ_ah = 4|dz|²/(1+|z|²)². The Laplacian of µ_d = e^d µ_ah has eigenvalues e^{−d} n(n+1)
  (`p1Laplacian_harmonic`). This covers the paper's µ_ah, µ_ca and µ_Ar (`roundDensity_metrics`) and
  their volumes.
- `ForwardSphereSpinSpectrum`: the model spin operator K = σ·L + 1 on ℂ²-valued spherical harmonics
  has K² eigenvalues (k+1)² with multiplicity 2(k+1). This matches the spin tables
  (`dirac_spectral_table`, `spinor_spectral_table`).
- Still open:
  - eigenfunctions that are only L² (elliptic regularity);
  - the model operator K is no longer needed for the eigenvalues. The d-Laplacian on O(−1) for
    µ_ah is computed directly (`ForwardSphereSpinGeometric.Lop_spec`).
- Proved for that operator: the eigenvalue (k+1)² (`Lop_Phi`) and the multiplicity 2(k+1)
  (`ForwardSphereSpinMult.finrank_E`).
- Completeness on polynomial sections is proved (`ForwardSphereSpinComplete`):
  - the sections at each level split as ⊕_j w^{k−j} E_j, eigenspaces with eigenvalues (j+1)²;
  - every polynomial eigen-section has such an eigenvalue;
  - the tables match (`ForwardSphereSpinCompleteTables.spinTable_Vk_top`).
- Full L² spin spectrum proved (`ForwardSphereSpinL2`): symmetry on polynomial sections (`inner_secLp_LopVk`), density (`iSup_Esp_dense`), Hilbert sum `isHilbertSum_Esp` / `spin_L2_spectrum` (eigenvalue (k+1)², dimension 2(k+1)) and `spinBasis : HilbertBasis`.
- Consistency check: both give ζ(0) = (1−g)/3 + d/2 − h⁰ (−2/3 and −1/6).

## Section 7: Faltings and Quillen metrics

| Item | Status | Notes |
|---|---|---|
| Prop 7.1, Thm 7.2 | Thm 7.2 deduction proved (inputs: constancy of (7.7), Thm 1.2); Prop 7.1 cited | `Section7.theorem_7_2`. g = 1 cases of 7.2 proved unconditionally: `theorem_8_2` for all three spin twists |
| Thm 7.3 | Deduction proved (inputs: (7.13) from [J1], (7.14)); g = 1 proved with Faltings' explicit δ | `Section7.theorem_7_3`, `summary_theorem_7_3`; g = 1: `equations_8_8_8_9` |
| Thm 7.4 | Deduction proved (inputs: equal Chern forms, normalization (7.6)) | `Section7.theorem_7_4` |

## Section 8: elliptic curves

| Item | Status | Lean |
|---|---|---|
| Prop 8.1 (small eigenvalue) | Not needed | The route via Wentworth Def 3.2 and the triple product avoids it |
| (8.3), c_{Δ,fl} = log‖η‖⁴ | Proved | `equation_8_3` |
| Thm 8.2, a(1) = 0 | Proved | `theorem_8_2` (Jacobi triple product, theta-null/eta identities, spin determinants) |
| (8.8)–(8.9) | Proved (input: Faltings' explicit genus-one δ) | `equations_8_8_8_9` |

## Section 9: Riemann–Roch metric

| Item | Status | Lean |
|---|---|---|
| Def 9.1, Thm 9.2 | Proved (input: Deligne's (9.1), sign −2r·a) | `theorem_9_2`. The printed +2r·a leaves a 4r·a defect: `theorem_9_2_printed_sign_defect` |
| Thm 9.3 | Proved (spectral input) | `theorem_9_3` |
| Cor 9.4 | O-part proved | `corollary_9_4_O`. The O(1)-part does not follow (ζ_{O(1)}(0) = −7/6) |
| (9.6) | Proved at g = 0 (δ(P¹) := −4 log 2π) and g = 1 | `equation_9_6_genus_zero`, `equation_9_6_genus_one` |
| (9.7) | Proved at g = 0 | `equation_9_7_genus_zero` |
| Final Additional Remark | Not reproducible | It equates a log 2π expression with the number ζ(0) |

## Misprints in the printed paper

Earlier entries are recorded in the tables above:
- the (1.13) bracket exponent;
- the Thm 2.4 constant (log 2 should be ½ log 2);
- the §6 determinant constant (3, not 1);
- the Thm 9.2 sign.

The entries below were each checked against the PDF page image (2026-10-30). They are the
misprints listed in `ROADMAP_REVIEW.md` m4 and M3.

| Place | Printed | Should read | Evidence |
|---|---|---|---|
| Def 1.3 (p. 10) | a(g)/4 = log det Δ_{S,ρ^{1/2}} + ½ c_{Δ,ρ}(P¹) | a(0)/4 = … | The text defines a(0) here; (5.1) on p. 31 repeats the definition with a(0)/4 |
| Prop 3.5 (p. 17) | log vol_{µ₁,µ₀}(X₁; X₀) = vol_{µ₁}(X₁) − vol_{µ₀}(X₀) | … = log vol_{µ₁}(X₁) − log vol_{µ₀}(X₀) | The left side is a logarithm and the right side is not; c is then defined with vol_{µ₁,µ₀} as a ratio |
| Thm 3.11, second display (p. 21), left side | [c_{Δ,µ_{ℓ,0}}(X_{ℓ,0}) − log sev_{µ_{ℓ,1}}(X_{ℓ,1})] − [c_{Δ,µ_{ℓ,1}}(X_{ℓ,1}) − log sev_{µ_{ℓ,0}}(X_{ℓ,0})] | [c_{Δ,µ_{ℓ,1}}(X_{ℓ,1}) − log sev_{µ_{ℓ,1}}(X_{ℓ,1})] − [c_{Δ,µ_{ℓ,0}}(X_{ℓ,0}) − log sev_{µ_{ℓ,0}}(X_{ℓ,0})] | The c indices are swapped against the sev indices; compare the first display |
| Thm 3.11, second display (p. 21), right side | … − [c_{Δ,µ′₁}(X′₁) − log sev_{µ′₀}(X′₀)] | … − [c_{Δ,µ′₀}(X′₀) − log sev(…)] | As printed, the two c terms cancel |
| Thm 3.11, both displays (p. 21), right side | log sev_{µ′ᵢ}(X′ᵢ), sev of the compact normalizations | log sev of the **cusped** limit pair, as in Prop 3.8 | The theorem is derived from Prop 3.8 (whose right side has sev_hyp(X₁; X₀) of the limit surfaces, p. 19) and Prop 3.10 (no sev terms, p. 20). Thm 3.13 uses the form without sev, which needs sev(X_ℓ) → sev(cusped limit); the paper does not derive it (review M3). Cited as C3 in compact-endpoint form |
| Thm 4.5(c) (p. 29) | λ = min{λ_{1,µ₀}(X₀, S), λ_{1,µ₁}(X₀, S)} | … λ_{1,µ₁}(X₁, S) | X₀ appears twice |
| Proof of Thm 3.12 (p. 31) | "… which is unlike the case of Laplacians that act on smooth sections of S (see Proposition 3.8)" | … sections of **O** … | Prop 3.8 is about O. Small eigenvalues can appear for O, while for S they are excluded by h⁰ = 0 (4.21) |

Also found while checking the pages above (not in the review):

| Place | Printed | Should read |
|---|---|---|
| Prop 3.5 (p. 17) | log det*Δ_{µ₁,X₁;µ₀,X₀}[O] = ζ′(0) | −ζ′(0), the sign of (0.6) and of Def 4.6 (p. 30) |
| Prop 3.8 (p. 18) | "Let X_{ℓ,1} and X_{ℓ,2} denote …" | X_{ℓ,0}, which the displays use |
| Prop 3.8, first display (p. 19), right side | det*Δ_{hyp,X₁,X₀}[O] − log[sev_hyp(X₁; X₀)] | log det*Δ_{hyp,X₁,X₀}[O] − … |
| Thm 3.12 (p. 21), right side | log det*Δ_{S,µ′₁}(X₁) − log det*Δ_{S,µ′₀}(X₀) | log det*Δ_{S,µ′₁}(X′₁) − log det*Δ_{S,µ′₀}(X′₀). µ′ᵢ are metrics on the normalizations X′ᵢ, and the endpoint is reached only via cusp erasing (review M2) |
| Def 4.4 and Thm 4.5(b) (p. 29) | K_{µ10,X₀} | K_{µ₀,X₀} |
| Proof of Thm 4.5 (p. 30) | "Part (c) follows from the bounds from part (a) and Theorem 4.5" | The proof cites the theorem it proves; the large-t input is presumably Thm 4.3 |

## The big picture: Jorgenson finishes Deligne

Deligne, *Le déterminant de la cohomologie* (1987), Theorem 11.4, says the metrized Riemann–Roch
isomorphism (11.1.1) is an isometry up to exp(a(X) rk E). There a(X) is pluriharmonic on moduli
and constant for g ≠ 1, 2. Remark 11.5 conjectures a(X) = c·χ(X).

Jorgenson's paper determines the constant: a(g) = (1−g)a(0) (Thm 3.13) for all g, a(1) = 0
(Thm 8.2) and a(0) (Thm 6.3). The joint target is Theorem 11.4 with an explicit constant.

Division of labour, approved by the user:

- **Algebraic parts on `codex/mumford-branch` (RequestProject/Deligne):** Deligne §1.1, §2–4, §6–9.
  These include the Riemann–Roch isomorphism 9.9 and the Deligne pairing.
- **Analytic parts on this branch:**
  - Deligne §1.2–1.4: analytic torsion and the Quillen metric normalization;
  - §5: metrized virtual bundles and Bott–Chern classes;
  - §10: metrizing IC²;
  - §11: Φ, its metric independence (anomaly and Polyakov), additivity, Serre duality, b = 0 and
    constancy;
  - Jorgenson's evaluation of a(g).

The `deligne` hypotheses of `MumfordNormData` (Thm 1.2) and `theorem_9_2` are Deligne's Theorem 11.4.
They are to be proved on this branch from the algebraic isomorphism supplied by `codex/mumford-branch`.

### Deligne analytic status (2026-10-28)

- **Quillen metric convention.** On det H⁰ ⊗ (det H¹)⁻¹ the metric with a local anomaly is
  ‖·‖_{L²}·det′^{−1/2} (`complexFibreIntegratedCohomologySpectralNorm`). Check on L = O under a
  conformal change: ‖1‖²_{L²} = Area, and Polyakov makes log(det′/Area) local, so only ‖·‖²/det′
  is local. So this is the metric of Deligne's Theorem 11.4. `deligneTorsionNorm`
  (‖·‖_{L²}·det′^{+1/2}, `ForwardDeligneQuillenMetric`) has a non-local anomaly for non-constant
  metric changes. Its users (constant rescaling, Serre duality) hold in either convention, but new
  work targets the spectral norm.
- **BGS line-metric anomaly** (`ForwardDeligneLineAnomaly*`). The bgsTwelve instance for
  H ↦ e^f H is proved with `UniformSeeley` discharged
  (`spectralNorm_lineMetric_bgsTwelve_unconditional`). Remaining inputs:
  - `LineSerreDual`, the realization of L′ = ω ⊗ L⁻¹ with H′, the determinant equalities and the
    c₁ pairing;
  - the Serre isometry on H¹ Gram determinants.
- **§10** (`ForwardDeligneIC2{Metric,Independence,Functorial}`): 10.2–10.5 proved in the FamilyForms model (filtration independence, exact sequences, functoriality, curvature). Hypothesis fields: degree-two Bott–Chern transitivity, Lemma 10.6 and the special metric (`RankTwoSpecialMetric`), ddc = (1/2πi)d′d″ for 2.4.4.
- **Lemma 1.3** (`ForwardDeligneDualLine*`):
  - Item (1) is proved.
  - Item (2)(b) and item (3) (complementary sections ≅ H⁰(L′)) are proved from a
    `DerivativeFrameAtlas` for `omegaAdj`.
  - That atlas is now supplied unconditionally (2026-10-30) by
    `OmegaAdjKaehler.omegaAdjDerivativeFrameAtlas`. The types match exactly.
    `ForwardDeligneDualLineActual` restates (2), (3), `serreDualMap` (inner product and norm),
    `hH1_serre` and the BGS line anomaly without the atlas hypothesis. The anomaly still assumes
    `SerreDualRemaining`. It is a non-`module` file, because the OmegaAdjKaehler packet is.
  - Any isomorphism complexLine(omegaAdj) ≅ Kähler sheaf of X_σ supplies that atlas
    (`derivativeFrameAtlasOfKaehlerIso`). That isomorphism is algebraic adjunction base-changed to
    X_σ, so it is requested from `codex/mumford-branch`.
  - Still open: H¹(V′) ≅ conj H⁰(V), H′ from H⁻¹ and A, and J₀/J₁.

### Resume notes (2026-10-28, end of session)

Committed today on this branch. Every item has an audit and a receipt with only
`propext`/`Classical.choice`/`Quot.sound`.

- **Polyakov on X_σ**: `UniformSeeley` proved; `polyakov_scalar_unconditional` assumes only that
  X_σ is connected.
- **a(0)**: unconditional in its spectral inputs (`ForwardJorgensonA0Unconditional*`).
- **P¹ spectra**: the full L² spin spectrum (`ForwardSphereSpinL2`).
- **BGS line-metric anomaly**: proved for the spectral Quillen norm (`ForwardDeligneLineAnomaly*`).
- **Analytic Serre duality on X_σ** (`ForwardDeligneSerreDual*`): the H¹ input of the anomaly is
  proved, and det′ reduces to eigenspace multiplicities.
- **Deligne Lemma 1.3**: proved from a `DerivativeFrameAtlas` for `omegaAdj`
  (`ForwardDeligneDualLine*`).
- **Deligne §10**: 10.2–10.6 (`ForwardDeligneIC2*`, `ForwardDeligneBottChern2*`), including
  Bott–Chern flag transitivity proved exactly.
- **Analytic stack on `LineAtlas`** (`Surface/AtlasPort/**`), instantiated on Codex's plumbing
  fibres: zeta determinant, heat trace, Polyakov, Lemma 6.2.
- **D3 scalar model heat kernels** (`ModelHeat/`): McKean's kernel, the Γ_ℓ periodization, (4.13)
  on compact boxes, and the near-diagonal small-time estimate of p. 26 (`conjKernel_sub_le`, both
  points bounded). This estimate is not (4.14); see `ModelHeat/ConjugateFamily.lean`.

Open, in priority order:

1. **`hconf`/`hline`**: the Hodge map α ↦ H·conj α preserves Laplacian eigenspace multiplicities.
   Three steps are missing:
   - smoothness of degree-one eigenforms;
   - the chart intertwining identity;
   - domain membership.
2. **`curv`/`lap`/`lineLog`**: these need the Laplacian chain rule Δ(g∘T) = |T′|²(Δg)∘T.
3. **`DerivativeFrameAtlas`**: the unconditional actual producer is now checked and integrated
   as `10f8ce229`: `OmegaAdjKaehler.omegaAdjDerivativeFrameAtlas C σ hSmooth`, from the original
   LCI curve and smoothness alone. Six producers, 29 standard-axiom reports and clean exported
   dependent chart types; see `CODEX_STATUS.md` and the atlas integration receipt. The actual
   global complex-fibre scheme-sheaf ω ≅ Kähler isomorphism is also now checked and integrated
   as `bd5aa1830`: `OmegaAdjKaehler.omegaAdjKaehlerIso C σ hSmooth`; six producers and twelve
   ordinary axiom/type reports, with no supplied isomorphism/cover/transition endpoint.
4. **§11 metric independence with the spectral norm** (`ForwardDeligneMetricIndependence*`,
   `deligne_11_2_actual`):
   - Φ is invariant under both kinds of metric change.
   - `ConformalL2Glue` is only a final rewriting step; all its ingredients are proved.
   - Other open inputs: `FibreFormsRealization`, `DeligneRHSPairings` (1.5.1 on X_σ),
     `LineSerreInput`, `reach`, `additive`, `serre`, `link`.
5. **Remaining §10 hypotheses**: the algebraic symmetry ⟨ℓ,m⟩ = ±⟨m,ℓ⟩, the integral-plus-point
   split of the pairing, the transition rule of chart δ² forms, and a family base.
6. **Remaining D3 work**: the heat equation for K_h, the spinor kernel, and the actual (4.14).
   (4.14) is the off-diagonal bound O(e^{−d²_hyp/4t}) as d_hyp → ∞; `conjKernel_sub_le` is the
   near-diagonal estimate above it on p. 26 (checked 2026-10-30).
7. **Degeneration**: actual cycle-integral `OneNodePeriods` and the genuine self-adjoint
   radial spin Laplacian are now checked (see `CODEX_STATUS.md`). Still open: canonical
   topological genus/symplectic marking, radial–angular full-cylinder assembly (angular
   half-mode Fourier completeness and Parseval are now checked), D3
   spin kernels, D4 gluing, D5 cusp theory and D6 all-genus actual family inhabitants.

### Ownership and roadmap (2026-10-30)

Codex is out of tokens, so the Claude session owns the whole branch, `Degeneration/` included. The
remaining work, with its critical path to a hypothesis-free Thm 3.13, is in
`docs/Jorgenson/ROADMAP.md`.

## Inputs handled on other branches

- Faltings' results go to the Faltings branch:
  - the norms (1.8)–(1.10);
  - Prop 7.1 and δ;
  - the [J1]/Faltings relation (7.13);
  - the metric comparison behind Thm 7.4.
- Deligne's algebraic results (the isomorphisms themselves) come from `codex/mumford-branch`. The
  analytic parts are on this branch; see above.

Faltings' results stay named inputs of the Jorgenson deductions here.

## Interface for the Faltings branch

These are the Faltings inputs consumed on this branch. All are over ℂ for a compact connected
Riemann surface X of genus g. Values are logarithms of squared norms (metrics).

1. **Thm 1.2** (`ForwardJorgensonTheorem12.lean`, `structure MumfordNormData`), fields:
   - `eq_1_7`: Moret-Bailly Théorème 2.9.
     log‖α‖²_Fal = −(g/2) log 2π + δ/8 + log‖M(α)‖²_Fal.
   - `eq_1_8`: log‖M(α)‖²_Fal = −(log‖Υ‖²_Fal)/2.
   - `eq_1_9`: log‖α‖²_Fal = −log‖θ‖²(0,Ω), with ‖θ‖² = (det Im Ω)^{1/2}|θ|².
   - `eq_1_10`: log‖Υ‖²_Fal = δ/4 + log|β|².
2. **§7** (`ForwardJorgensonSection7.lean`):
   - `theorem_7_3`: needs (7.13) from [J1] and Faltings' δ definition (7.8), as the equation
     `2 log 2π + c + δ/4 + logThetaSP = R`.
   - `theorem_7_4`: needs h_F = C + h_Q, from equal Chern forms of the Faltings and Quillen
     metrics on O(−Θ), and the normalization (7.6).
   - `summary_theorem_7_3`: needs h_F = δ/4 + h_Θ, which is (7.8).
3. **Genus one** (`ForwardGenusOneWentworthConsistency.lean`): `faltingsDeltaGenusOne` is Faltings'
   explicit δ for elliptic curves.
4. **Already on this branch:**
   - the Arakelov Green function in Lang's normalization, with uniqueness and the metrics (7.2)
     and (7.3) (`ForwardArakelovGreen.lean`);
   - the genus-g Riemann theta and Jorgenson's ‖θ‖² (`ForwardRiemannThetaDegeneration.lean`).

   The Faltings branch can reuse these, or tell us its own names so we can switch to them.

## Cited inputs to discharge

1. Seeley small-time asymptotics and the Polyakov formula (Prop 1.1).
2. Moret-Bailly Thm 2.9 and Faltings' metrics (Thm 1.2, Prop 7.1).
3. Fay's period asymptotics (Props 2.1, 2.2).
4. Wolpert's collar lemma (Lemma 3.6).
5. Jorgenson–Lundelius relative spectral theory (Props 3.4, 3.5, 3.8, 3.10).
6. The heat parametrix on degenerating surfaces (§4).
7. The P¹ spectra.

Foundations: the Wentworth branch's complex-fibre infrastructure (same toolchain). The
differential-geometry repository (`qinz1yang/differential-geometry`) supplies ideas and targeted
code: closed-manifold Laplacian spectrum, Weyl bounds, Euclidean heat kernel, and conformal
Gauss–Bonnet.
