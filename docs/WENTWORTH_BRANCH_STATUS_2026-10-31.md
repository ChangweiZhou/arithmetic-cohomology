# Wentworth branch status: `origin/codex/wentworth-branch`

This is a read-only assessment made on 2026-10-31. I fetched the branch tip `4b9e348c6` (2026-10-15, ChangweiZhou, Codex-driven, `[skip ci]`). No build was run. All Lean evidence below comes from `git show` and `git grep` on the branch.

**The paper.** The attached PDF is R. A. Wentworth, *Precise Constants in Bosonization Formulas on Riemann Surfaces I*, CMP 282 (2008) 339–355. It is about the **scalar** Laplacian for the Arakelov metric and the spin-1 bosonization constant `c_g`. It is not about the torsion of line bundles. The line-bundle/Dolbeault gluing material is in Wentworth's 2012 CAG paper ("W12") and its Addendum. The branch docs track those separately as "W12/Addendum" endpoints.

**History.** The branch shares **no history** with `jorgenson/branch`: `git merge-base` is empty. Its merge-base with `origin/main` is `4a04f034`. It has 1,552 commits since then, 1,143 of them on Oct 10–12. It contains 632 `Wentworth*.lean` files plus about 730 `ComplexFibre*` files.

---

## 1. The paper's structure

| # | Item | Content | Source in paper |
|---|---|---|---|
| (1.1) | Definition | `δ(M) = c_g − 6 log(det'Δ_Ar / area_Ar)`, defining `c_g`. This implicitly asserts the expression depends only on g. | Faltings / [Fl] |
| (1.2) | Key equation | Spin-1 bosonization formula (theta, Riemann divisor, Arakelov–Green function) | cited |
| **Thm 1.3** | **MAIN** | `c_g=(1−g)c_0+g c_1`, `c_1=−8log2π`, `c_0=−24ζ'(−1)+1−6log2π−2log2` | proved in §5 |
| Rem 1.4–1.6 | Remarks | Correction to [W1]. Deligne's constant `a_0 = c_0 − c_1`, so formally `δ(P¹)=0`. Comparison with the literature. | — |
| Thm 1.7 | Cited theorem | `lim (δ(M_t)+ (4g⁺g⁻/g) log|t|) = δ(M⁺)+δ(M⁻)` (delta degeneration) | [W2], [J1] |
| Thm 1.8 | Cited theorem | BFK Theorem B*: `det'Δ_M/area = detΔ_{R⁺}detΔ_{R⁻}·det'N/ℓ(γ)` | [BFK] |
| (2.1)–(2.2) | Definitions | Plumbing family `z⁺z⁻=t` and conformal factors σ_t^±. `Q = det'Δ/area` and the relative Dirichlet determinants. | — |
| (2.3)–(2.4) | Key equations | Polyakov–Alvarez anomaly with boundary terms (curvature, |∇σ|², geodesic curvature, ∂_nσ) | cited [A] |
| **Prop 2.5** | Proposition | Factorization limit of `Q(M_t)(Q_{B_t})² e^{−S⁺−S⁻}·ℓ det'N⁺det'N⁻/(ℓ⁺ℓ⁻det'N)` → `Q(M⁺)Q(M⁻)` | from 1.8 + (2.3) |
| §3 defs | Definitions | Operators T_ε, U^±_ε, V, |V| on L²(S¹). DtN operators P_{R(ε)} and P_{B(ε)}. Inward harmonic continuation E_{R(ε)}. | — |
| Rem 3.1 | Remark | `V(U⁻_ε)⁻¹` and `V(T_ε)⁻¹+|V|` are trace class on L²₀, with norm → 0 | — |
| Rem 3.2 | Remark | `εP_{B(ε)} = |V|` | — |
| **Lemma 3.3** | Lemma | `‖E_{R(ε)}f‖ ≥ ‖f‖`, so E⁻¹ is uniformly bounded | — |
| **Lemma 3.4** | Lemma | E preserves the splitting `ℂ ⊕ L²₀` | — |
| **Prop 3.5** | Proposition | `εP_{R(ε)} = −V(T_ε)⁻¹ + V(U⁻_ε)⁻¹E⁻¹` on L²₀ | — |
| **Cor 3.6** | Corollary | `det'N_t/ℓ(γ_t)` (and the ± versions) → 1/2. Uses (3.7) `ζ_N(0)=−1`, (3.8), and [L, Lemma 4.1] (determinant continuity). | — |
| (4.1)–(4.5) | Definitions and equations | Arakelov measure μ, Arakelov–Green function G, Arakelov metric. Admissibility `Ric = 4π√−1(g−1)μ`. | [Ar, Fl] |
| **Prop 4.6** | Proposition | Uniform plumbing asymptotics of σ_t^± (4.7) and the derivative bound (4.8) | cf. [W2 (8.1)] |
| **Lemma 4.9** | Lemma | Plumbing expansion of abelian differentials (4.10)–(4.14), via (4.15)–(4.17) | [F1 p.40] |
| **Lemma 4.18** | Lemma | Uniform prime-form asymptotics (4.19)–(4.21), via (4.22)–(4.27) | [F1], [W2] |
| (4.28)–(4.29) | Cited | Fay's formula for the Arakelov metric through s(z) and the Riemann constants | [F2] |
| **Prop 5.1** | Proposition | `lim(log Q(M_t) − (2g⁺g⁻/3g) log|t|) = log Q(M⁺)Q(M⁻) − c_0/6` | — |
| **Lemma 5.2** | Lemma | `lim{S⁺+S⁻+(1/3−2g⁺g⁻/3g)log|t|+1}=0`, via (5.3)–(5.8). (5.8) is the corrected normal term. | — |
| [Wb 28] | Cited | Dirichlet disk determinant: `(Q_{B_t})² = 2^{2/3}(2π)^{-1}|t|^{-1/3}exp(−4ζ'(−1)−5/6)` | [Wb] |
| c_1 | Cited | `c_1=−8log(2π)` (genus 1) | [Fl, P] |
| Appendix | Equations | (5.9)–(5.14): t-expansions of differentials, correcting [F1, Eq. 47] | — |

The proof of the main theorem runs as follows:
- Thm 1.3 follows from Prop 5.1, Thm 1.7, (1.1) and c_1.
- Prop 5.1 follows from Prop 2.5, Cor 3.6, [Wb], and Lemma 5.2.
- Lemma 5.2 follows from Prop 4.6, Lemma 4.9 and (4.5).
- Prop 4.6 follows from Lemma 4.18 (which uses Lemma 4.9) and [F2].
- Cor 3.6 follows from Prop 3.5, which uses Lemmas 3.3 and 3.4 and Remarks 3.1 and 3.2.

---

## 2. Status docs and terminal declarations

**The docs.** There are 146 Wentworth docs in `docs/DRR/WENTWORTH_*` and `docs/Wentworth/*`, and 82 receipt directories in `verification/wentworth-*` (latest 2026-10-16). These are the key ones:
- `WENTWORTH_BOSONIZATION_CG_CRITICAL_PATH_2026-10-10.md`: gates G0–G8.
- `WENTWORTH_PAPER_CRITICAL_PATH_2026-10-11.md`
- `WENTWORTH_STATUS_2026-10-12.md`
- `WENTWORTH_END_TO_END_BISECTION_2026-10-12.md`: the best map.
- `WENTWORTH_BISECTION_GAPS_2026-10-12.md`
- `WENTWORTH_ITERATION_GAP_LOG.md`: its latest gap list.
- `docs/Wentworth/CROSS_BRANCH_REUSE_REVERSE_BISECTION_2026-10-13.md`: 10 remaining units, estimated at "50–90 focused iterations".

The docs are unusually honest. Every paper-level result is labelled "conditional consumer" or "missing actual producer". My spot-checks of the Lean source agree with them.

**Hygiene.** There are **0** `sorry`/`admit` lines and **0** `axiom` declarations on the branch; `git grep` only hits the word "axiom" in comments. **However, most of the paper-relevant files have no receipt:**
- The reverse assembly files (`WentworthReverse*`, 41 files) are not covered by any receipt or workflow.
- The forward bridge files (`WentworthForward*`) are likewise uncovered.
- About 155 `WentworthPlumbingOriginal*` files are explicitly "source candidates; user prohibits compilation; none kernel-certified" (per `ITERATION_GAP_LOG`).
- Only 172 of the 632 Wentworth files appear in any `verification/*/receipt.json`.
- Several Oct-13/14 results are only *doc-claimed* as checked, with no receipt directory in the repo. These are `WentworthHaarFiniteSectionLimit`, `WentworthHaarSmallMassDeterminantSeries`, `WentworthPlumbingFiniteFredholmSewing`, `WentworthCircleReducedTwoAbsDInverse` and `WentworthJumpModelRiemannSpecialValues`. Some of these still carry "uncompiled" headers that the docs say are superseded.

### Terminal declarations (exact hypotheses)

**`WentworthReverse.coefficient_for_all_positive_genera`** (`WentworthReversePositiveGenus.lean`) is the Thm 1.3 endpoint.
- Hypotheses: a free `actualC : ℕ → ℝ`; `hOne : actualC 1 = wC1`; `hSplit : ∀ g⁺ g⁻ > 0, actualC(g⁺+g⁻) = actualC g⁺ + actualC g⁻ − wC0 ζd`.
- Conclusion: `actualC g = wCg ζd g` for g > 0.
- **Proof status:** pure induction, correct. It is **conditional**: the genus-one anchor and the recurrence are supplied as hypotheses. ζd is a **free real**, not `deriv riemannZeta (-1)`. No receipt.

**`WentworthReverse.separating_recurrence_from_primary_gates`** (`WentworthReverseAssembly.lean`) derives Thm 1.7 + (1.1) + Prop 5.1 ⇒ the recurrence. All invariants are free functions `α → ℝ` on an arbitrary filter. The hypotheses are:
- `hPlus`, `hMinus`, `hFamily`: (1.1) as `δ + 6 logQ = actualC g`.
- `hDelta`: Thm 1.7.
- `hGluing` plus `hGluingDefect → 0`: Prop 2.5/BFK as a pointwise identity with an o(1) defect.
- `hDisk`: [Wb 28].
- `hJump → −log 2`: Cor 3.6, combined ratio.
- `hAnomalySplit`, `h54`, `h56`, `h57`, `h58`: (5.4), (5.6), (5.7) and (5.8).

**Proof status:** what is genuinely proved is the limit algebra. That includes the exponent cancellation `A_δ = 6A_Q` and the constant check `−log C_disk − 1 + log 2 = −c_0/6`. This is **conditional**: every analytic input is a hypothesis. No receipt.

**`logQ_prop51_from_disk_jump_anomaly`** (`WentworthReverseProposition51.lean`) is Prop 5.1 from D/J/A/G. It is conditional, and it is fine as algebra.

**`anomaly_lemma52_from_four_terms`** (`WentworthReverseAnomaly.lean`) is Lemma 5.2 from (5.4)–(5.8). It is conditional coefficient algebra. `WentworthReverseNormal58` derives the −1 from supplied Stokes/mass data.

**`jumpModelNormalizedDet_actualRiemann_eq_half`** (`WentworthJumpModelRiemannSpecialValues.lean`) proves `exp(−Z'(0))/(2π) = 1/2` with Mathlib's actual `riemannZeta 0` and `deriv riemannZeta 0`. The latter is ported from Jorgenson's `ForwardRiemannZetaDerivativeZero`.
- **Proof status:** proved, unconditional (doc-claimed checked on Oct 13; no receipt dir).
- It is only the **model endpoint** of Cor 3.6. The `Z` is defined *as* `2^{1−s}ζ(s)` arithmetic, so it is not the spectral zeta of an operator.

**`WentworthConstants_Bosonization.bosonizationCgRelation`** is **dangerous**. It is a `Prop` stating `δ = wCg ζd g − 6 log(det/area)`, where `wCg` is the *target closed form*. Assuming it assumes Thm 1.3. `BosonizationData` has six free real fields with positivity proofs, so it is inhabited trivially. It is used only by bookkeeping lemmas (`bosonization_log_form`, `faltings_delta_formula`), which assume `bosonizationAgIdentity`.

### What is actually proved on geometric objects (spot-checked)

**Lemma 3.3, model version.** `WentworthLemma33SharpGraph`, `…SharpInverse` and `…ClosedGraph` prove a sharp graph inequality on ℓ² for an **arbitrary** continuous linear `Q` (not the actual DtN). `WentworthLemma33Counterexample` proves that the paper's "all f ∈ L²" quantifier is literally false for the unbounded E: E only has a proper domain.

**Lemma 3.3, smooth geometric version.** `WentworthCollarL2Estimate.boundaryTrace_norm_outer_le_inner` covers an actual C² harmonic periodic collar field, with the outer-flux sign as a hypothesis. It is receipted. The identification of the flux with minus the cap energy is open.

**Lemma 3.4.** `WentworthCollarMean` and `ComplexFibreScalarExteriorCircleMean` prove the smooth harmonic collar version (receipted).

**Remark 3.2.** `WentworthSmoothDiskDtN.roundDiskNormalTrace_scaled_eq_absD` proves it for C² functions on the round disk (receipted).

**Exterior realization on X_σ.** `ComplexFibreScalarDirichletExteriorRealization.complexFibreScalarDirichletSmoothDatum_exterior_realization`:
- It covers the actual disk-constrained energy minimizer, the Euler equation and a smooth harmonic exterior realization.
- Inputs are a supplied partition P, area density A and chart j, plus `hSmooth`.
- It is receipted (2026-10-11).
- It does **not** give full L²-boundary solvability or an H¹ graph core.

**Prop 3.5, geometric DtN.** These are candidates only:
- `ComplexFibreGeometricExteriorDtNShiftDefect` explicitly assumes `hRegular` (weak-Robin defect regularity). That hypothesis is the open elliptic leaf.
- `…DtNSobolevCore`, `…TwoCircleFourier` and `…FourierTransport` have no receipt.
- `ComplexFibreExteriorContinuationClosure` (the bounded extension of E⁻¹ to the closure of the trace range) is receipted.

**Remark 3.1 / trace-class / Fredholm.**
- `WentworthFourierTransferNuclearCore` proves a norm-summable rank-one series for a one-sector model.
- `WentworthForwardSignedHaar*` covers the two-sided circle, but after an *arbitrary* bounded right factor.
- `WentworthHaarSmallMassDeterminantSeries` and `WentworthHaarFiniteSectionLimit` show finite-section determinants converge to a determinant series for a given rank-one presentation of mass < 1.
- `WentworthPlumbingFiniteFredholmSewing`: the actual angle-exchange isometry preserves finite Fredholm determinants.
- Missing: a trace-class ideal, presentation independence, and identification with the actual jump remainder.

**Plumbing family.** `WentworthPlumbingOriginal*`, about 155 files, build a full-disk plumbing family. It has a quotient topology, a manifold atlas, `t=zw` holomorphic, and a T2 total space. All of it is **uncompiled source**. The node stalk `ℂ{z,w}/(zw)`, flatness and fibre comparison are open (G1C-3D3/3E3b/3F).

**Lemma 4.9.** `WentworthReverseFay*`, `…Laurent*49` and `…AnalyticFamily49` are analytic-division and holomorphic-parameter lemmas that are **given** coefficient bounds. They are uncompiled and are not attached to actual normalized differentials.

**Prop 4.6.** `WentworthReverseActualPeriodMass53`, `…PeriodInverse424` and `…PeriodBounds424` consume *supplied* period-matrix degeneration. These are conditional and uncompiled. There is no theta function, prime form or Arakelov metric family.

**Last two weeks.** Oct 13–16 work was mostly re-certifying `ComplexFibre*` line-bundle infrastructure on X_σ (manifold, Hausdorff, compactness, chart Jacobian, line energies, chart-test pairing). That is the same stack `jorgenson/branch` reuses and has gone beyond. It does not advance any numbered paper item.

---

## 3. Map from paper items to Lean status

| Paper item | Lean status on the Wentworth branch |
|---|---|
| (1.1) c_g well-defined (genus-only) | **Missing.** Hypothesis `GenusConstantRelation`. No Faltings δ is constructed. |
| (1.2) spin-1 bosonization | **Missing.** Only the `Prop` `bosonizationAgIdentity` on free reals. |
| **Thm 1.3** | **Conditional.** `coefficient_for_all_positive_genera`; algebra proved, all inputs assumed, ζ'(−1) a free parameter. |
| Rem 1.5 (Deligne a_0) | Constant algebra only (`WentworthConstants_*`, `deligneA0`). |
| Thm 1.7 (cited) | **Missing / hypothesis** `hDelta` |
| Thm 1.8 BFK (cited) | **Missing.** No Dirichlet-boundary determinants exist anywhere. |
| (2.3)–(2.4) Polyakov–Alvarez | **Missing** (boundary version). The closed-surface Polyakov exists on jorgenson only. |
| Prop 2.5 | **Missing / hypothesis** `hGluing` + `hGluingDefect` |
| Rem 3.1 | **Partial.** Model and rank-one nuclear series; no trace-class identification for the actual operators. |
| Rem 3.2 | **Proved** (smooth round disk) |
| Lemma 3.3 | **Proved** in a corrected form (abstract Q, and smooth geometric collar with a flux-sign hypothesis). The paper's literal statement is shown ill-posed. Proved for arbitrary L² data: **missing**. |
| Lemma 3.4 | **Proved** (smooth harmonic) |
| Prop 3.5 | **Missing.** Candidate files are uncompiled; the H¹ graph core / `hRegular` leaf is open. |
| Cor 3.6 | **Partial.** The model constant 1/2 is proved from actual Riemann ζ values. The geometric jump determinant, (3.7), conformal invariance and [L, Lemma 4.1] are missing. |
| (4.1)–(4.5) Arakelov | **Missing** on this branch. A fixed-pole Green function exists on main/Faltings. |
| Prop 4.6 | **Missing.** Conditional consumers of supplied period data only. |
| Lemma 4.9 | **Partial / conditional.** Series and analytic lemmas from supplied coefficients; uncompiled. |
| Lemma 4.18 (prime form) | **Not started** (0 hits) |
| (4.28) Fay formula (cited) | Not started |
| Lemma 5.2 | **Conditional.** Four-term coefficient algebra; the −1 constant is derived from supplied integrals. |
| [Wb 28] disk determinant | **Missing / hypothesis** `hDisk` (`diskLogConstant` uses free ζd) |
| Prop 5.1 | **Conditional** (`logQ_prop51_from_disk_jump_anomaly`) |
| c_1 = −8 log 2π | **Missing** on this branch (hypothesis `hOne`) |
| Appendix (5.9)–(5.14) | Not started |
| Plumbing family M_t (infrastructure) | **Partial.** About 155 uncompiled source files: topology and atlas. Analytic node, flatness and fibre comparison missing. |

---

## 4. What remains, by priority, with overlap and vacuity notes

Sizes: S ≈ days, M ≈ 1–2 weeks, L ≈ 1–2 months, XL ≈ a quarter or more (focused agent time at this repo's pace).

1. **Certify what exists.** **Size: S–M.**
   - Run focused checks plus `#print axioms` on `WentworthReverse{Genus,PositiveGenus,Proposition51,Anomaly,Assembly}`, `WentworthForwardReverseJumpBridge` and `WentworthJumpModelRiemannSpecialValues`. These files are small and likely compile, but have no receipts.
   - Decide whether to compile or archive the 155 `PlumbingOriginal*` candidates.
   - Instantiate ζd with the actual `deriv riemannZeta (-1)`. Jorgenson's `ForwardZetaPrimeNegOneAnchor` can be ported.

2. **Genus-one anchor c_1.** **Size: M.** **Already done on jorgenson**: `ForwardGenusOneWentworthConsistency` checks c_1 against the Kronecker/Arakelov torus determinant, with Faltings' δ(E) as a named input. Port it back.

3. **Prop 3.5, the actual exterior DtN.** **Size: L.** This is on the forward critical path. It needs:
   - the H¹ graph-core / `hRegular` elliptic regularity leaf;
   - complexification of E⁻¹;
   - attaching the collar Fourier identity on the true maximal domain.

4. **Cor 3.6, the zeta determinant of the jump operator N_t → ½.** **Size: XL.**
   - N_t is a first-order pseudo-differential operator on γ_t. Its zeta determinant needs either ΨDO heat/zeta theory on the circle, or the BFK route.
   - Also needed: (3.7) `ζ_N(0) = −1` via scaling, the trace-class ideal, and [L, Lemma 4.1] (ζ-det vs. Fredholm-det continuity).
   - Nothing on jorgenson covers ΨDO determinants. Jorgenson's closed-surface heat/zeta stack does not apply to boundary operators.

5. **BFK gluing (Thm 1.8) and Dirichlet-boundary Laplacian determinants.** **Size: XL.** This is not started on either branch. A paper-relative formalization could *cite* it, but the Dirichlet heat/zeta determinant on surfaces with boundary still has to be *defined* for the statement to be non-vacuous. **Size: L just for the definitions** (domain, compact resolvent, heat-trace asymptotics with boundary).

6. **Polyakov–Alvarez with boundary (2.3)–(2.4).** **Size: L–XL.**
   - **Partial overlap:** jorgenson has closed-surface Polyakov (`AtlasScalarPolyakov`, `ForwardJorgensonPolyakovSurfaceFinal`, `plumbing_polyakov_scalar`) and `UniformSeeley`.
   - The boundary terms (geodesic curvature, ∂_nσ) need a boundary heat-kernel expansion that neither branch has.
   - The closed-surface determinants `Q(M_t)` and `Q(M±)`, and det' via zeta continuation (`ComplexFibreIntegratedHeatZetaContinuation`/`ZetaDeterminant`), are more complete on jorgenson. Reuse them.

7. **[Wb 28] Dirichlet disk determinant.** **Size: L.** One route is Bessel-zero zeta. The other is the hemisphere plus Polyakov–Alvarez plus the sphere determinant. Jorgenson has `ForwardJorgensonGenusZero` and the sphere-zeta and ζ'(−1) cores, which make the second route partially reusable. Citing it is cheap, but it is a statement about an undefined object until item 5 is done.

8. **Arakelov metric family: (4.1)–(4.5), Lemma 4.9, Lemma 4.18, Prop 4.6.** **Size: XL.**
   - **Partial overlap on jorgenson:**
     - `Jorgenson/Degeneration/Plumbing*` (one-node plumbing family with charts, compactness and metric limits);
     - `Fay{Normalized,Complete}PlumbingForms` and `FayBPeriod*` (normalized differentials and period asymptotics, which bear directly on Lemma 4.9 and (4.24));
     - `ForwardArakelovGreen`, `ForwardActualThetaMetric`, `ForwardFayDeterminant`.
   - Jorgenson's family is set up for a pair of base charts on one X. Taking X = M⁺ ⊔ M⁻ would give the separating case, but this needs checking. It is far more mature than the Wentworth `PlumbingOriginal*` sources.
   - The prime form (4.22) and Fay's formula (4.28) are not started anywhere I saw. Citing them still requires theta and prime-form definitions.

9. **Lemma 5.2 on actual data.** **Size: M,** once items 6 and 8 exist. The algebra is done.

10. **(1.1) existence of a genus-only c_g, and Thm 1.7 (delta degeneration).** **Size: XL each if proved.** Realistically they stay cited. They then require a constructed Faltings δ (and det'Δ_Ar) so that `GenusConstantRelation` is about real objects. Jorgenson's `ForwardJorgensonCitedInputs` takes the same cited-input stance.

11. **Final assembly.** **Size: S.** Instantiate `separating_recurrence_from_primary_gates` and `coefficient_for_all_positive_genera` with the constructed objects.

Items **not** needed for the W08 main theorem: the line-metric anomaly, analytic Serre duality and Deligne line anomaly on jorgenson. They matter for W12 and the Addendum only.

### Vacuity risks

- **`bosonizationCgRelation` is circular.** It assumes `δ = wCg − 6 logQ` with `wCg` the target formula. Never use it as an input to a "Thm 1.3" claim. `BosonizationData` is free reals.
- **All reverse-assembly inputs are free functions `α → ℝ`, `actualC` is free, and ζd is free.** The theorems are correct but carry no geometric content. Any instance with consistent made-up numbers satisfies the hypotheses. The content lives entirely in `hDelta`, `hGluing`, `hDisk`, `hJump`, `h54`–`h58` and `hFamily`.
- **The Cor 3.6 "½" is the model.** `jumpModelZetaPrimeZero` is defined by the product-rule formula, not as the spectral zeta of `2|V|`, and no operator determinant is involved.
- **Lemma 3.3 and the Green/Lax–Milgram files are for arbitrary `Q`.** The bounded-perturbation and nuclear statements are for an arbitrary bounded right factor.
- **Supplied geometric data on X_σ.** The partition P, area density A and metric H are free. The Arakelov normalization is never selected.
- **Uncompiled sources.** The ~155 `PlumbingOriginal*` files and many 10-12/10-13 candidates may not elaborate. The docs say so explicitly.

---

## 5. Overall assessment

**How close the branch is.** It is far from a full formalization.
- **Proved, mostly in model form:**
  - the paper's *algebraic skeleton*: (Thm 1.7 + (1.1) + Prop 5.1 ⇒ recurrence ⇒ Thm 1.3) and (D + J + A + BFK ⇒ Prop 5.1), with the constant ledger `c_0`/`a_0` and the D/J/A smoke test;
  - the model value ½ in Cor 3.6;
  - smooth versions of Lemma 3.3, Lemma 3.4 and Remark 3.2;
  - a real but partial start on the exterior boundary problem on the actual curve X_σ.
- **Not proved for actual geometric objects:** none of the paper's analytic statements (Prop 2.5, Prop 3.5, Cor 3.6, Prop 4.6, Lemma 4.9, Lemma 4.18, Lemma 5.2, Prop 5.1).
- **Not defined:** none of the determinants appearing in them (Dirichlet-boundary det, det'N_t, the Arakelov metric family, Faltings δ).
- **Estimate:** roughly **10–15% of the analytic content**, and **under 5% if the cited inputs (1.1), Thm 1.7, Thm 1.8, (2.3), [Wb], [F2], [L] and c_1 must be proved rather than cited.**

**Critical path**, which agrees with the branch's own docs:
1. Define the Dirichlet-boundary and jump-operator determinants (item 5 definitions) and certify the plumbing family (better: port jorgenson's Degeneration family).
2. In parallel:
   - (a) Prop 3.5, then Cor 3.6: the trace-class ideal and determinant continuity;
   - (b) the Arakelov family: Lemma 4.9, Lemma 4.18, Prop 4.6, then Lemma 5.2;
   - (c) Polyakov–Alvarez with boundary plus the [Wb] disk determinant.
3. Then Prop 2.5 and Prop 5.1, and finally Thm 1.3, with Thm 1.7, (1.1) and c_1 cited or ported.

The longest pole is Cor 3.6, because it needs the ζ-determinant of a ΨDO and its Fredholm comparison. The plumbing/Arakelov branch (Prop 4.6 via Lemma 4.18) is about as long.

**Total remaining work.**
- *Paper-relative* version (Thms 1.7 and 1.8, Polyakov–Alvarez (2.3), [Wb 28], [F2], [L, Lemma 4.1] and (1.1) cited as named hypotheses about genuinely *constructed* objects): about **3 XL + 3 L + several M**. That is roughly 6–9 months of focused agent effort at this repo's pace. It is consistent with the branch's own "50–90 focused iterations".
- *Self-contained* version (proving BFK, boundary Polyakov–Alvarez, the disk determinant, delta degeneration and the Faltings/bosonization relation): several more XL items, likely over a year.

**The single best lever is reuse from `jorgenson/branch`:**
- the closed-surface zeta/det' with UniformSeeley/Polyakov;
- the genus-one consistency module;
- ζ'(−1);
- the Degeneration/Fay plumbing family and normalized forms;
- the Arakelov Green and theta metric modules.

The two branches have no common history, so this has to be a selective file port, not a merge.
