import FaltingsRRM5ceClose
import FaltingsArakelovAlgebraicMeromorphicCurrent

/-! # M5ce-close: the two Green Props from the local form of the Green frame log-norms

`ℓ_c = m5ceGreenFrameLogNorm … w c` is the Green log-norm of the frame `eOmega⁻¹(dz_c)` of
`O(omega_rel)` on the frame domain `U_c`; `D_w = m5ceComplexDivisor w` is `omega_rel` on `X_w`
(`Σ_p n_p Σ_{x ∈ p_w} x`) and `G` the multiplicative Green function.

* `m5ce_log_current_of_localFormOn` (one fibre): if `u` has the local form
  `u = D(y) log |Φ_y − Φ_y(y)| + H` (`H` real, smooth, harmonic) near every point of a set `S`,
  then `∫ u Δ_F φ = −Σ_x D_x φ(x)` for every smooth `φ` supported in `S` (partition of unity).
* **`ArakelovOmegaRelGreenFrameLocalForm`** (named Prop, the datum dictionary): near every
  `y ∈ U_c`, `ℓ_c = Σ_{x ≠ y} n_x log G(x,·) + D_w(y) · R + H` with `H` real smooth harmonic
  and `R` continuous at `y`, equal to `log G(y,·) − log |Φ_y − Φ_y(y)|` off `y` (the Green
  regular part). Off `supp D_w` this says `ℓ_c = log ‖1_{D_w}‖_G + log |holomorphic unit|`.
* `m5ce_greenFrame_admissibleOn`: from it, `ℓ_c` is admissible on `U_c` of degree
  `deg D_w = Σ_p n_p deg p` (`m5ceComplexDivisor_degree`), for every area density.
* **`arakelovOmegaRelGreenAdmissible_of_localForm`** (when `μ_A(X_w) = 1`, the normalisation
  built into the Prop's constant `deg · V`) and **`arakelovOmegaRelGreenContinuous_of_localForm`**.
* `arakelovOmegaLogRatioConstant_muAr_of_localForm`: M5ce-close at `μ_Ar` from the local form
  (`μ_Ar(X_w) = 1` is `arakelovArakelovArea_real_univ`).

Note: for `μ_A(X_w) ≠ 1` the literal `ArakelovOmegaRelGreenAdmissible` is not the Green
curvature (that is `deg/V`, `m5ce_greenFrame_admissibleOn`); it is only used at `μ_Ar`.
-/
/-! # CONTINUATION NOTE — UPDATE 5 (latest; supersedes UPDATE 4 (b)–(d))

The ANALYTIC side of `ArakelovPrincipalGreenIsometry` is CLOSED in `rr/FaltingsPrincipalFinal.lean`
(built, root added, axioms `propext, Classical.choice, Quot.sound`), for an LCI curve `C`:
* `arakelovPFOpen C hregular f = m5ceOffOpen C (div f, 0)` (`U_f`), `arakelovPFSection` (`T_f`,
  the `m5ceListSection` of `O(div f)` on `U_f`).
* **`ArakelovPrincipalIsoGerm C hregular hdim f`** (named ALGEBRAIC Prop, the only remaining input):
  `∃ e : O(div f) ≅ O_X, ∀ x ∈ U_f, algebraMap (germ_x (e.hom.app U_f T_f)) = f`.
* `arakelovPrincipal_isoRatio_off`: for such `e`, `ρ_e(q) = e^{-c_w(f)}` when the centre of `q` is
  in `U_f` (Green expansion via `arakelovPrincipal_greenExpansion_pointwise_of_current` +
  `arakelovPrincipalLogAbsCurrent_holds` + `arakelovPrincipalLogAbsContinuous_holds`).
* `arakelovPrincipal_isoRatio_eq`: `ρ_e ≡ e^{-c_w(f)}` everywhere (continuity + isolated support
  points + no isolated points of `X_w`). NO harmonic/mean-value argument is needed once `e(T) = f`.
* `arakelovPrincipalGreenIsometry_of_isoGerm`, `arakelovPrincipal_pair_eq_zero_isoGerm` (M5b
  without `hS`), `Noether.faltingsTheorem7a_genusOne_isoGerm` (Theorem 7(a), genus one, without `hS`).
Why the algebraic Prop cannot be avoided: `ArakelovPrincipalGreenIsometry` is `∃ e`; for an
arbitrary iso `e₀` one only gets `ρ_{e₀} ≡ |a|_w e^{-c_w}` with `a = e₀(T)/f`, and the A05 degree
then equals `−deg p · Σ_w ε_w log|a|_w`, which vanishes only if `a ∈ Γ(X,O_X)^×` (product formula on
`𝓞_K^×`); proving that needs the orders of `e₀(T)` at the VERTICAL primes too, i.e. the same
algebra as below. So no weaker per-place statement suffices for M5b.
REMAINING (pure sheaf algebra) to prove `ArakelovPrincipalIsoGerm f`:
(A) Local frame form of `T`: for every `x ∈ X` there are `W ∋ x` and `b ∈ Γ(O(div f), W)` a frame
    (`a ↦ a·b` bijective on every `W' ≤ W`) with `T|_{W∩U_f} = φ_x · b|_{W∩U_f}`,
    `φ_x = ∏_{p} π_{p,x}^{d_p}` (`π_{p,x}` = `frrCanonicalLocalEq`, i.e. `ι(b_p)` for a frame
    `b_p` of `I_p` from `localFrames_of_locallyRankOne`). Pieces: negative `1 = π⁻¹ b_p`
    (`m5ceNegUnit_spec`, `ι` injective); positive `1_p = π κ⁻¹ c` for any frame `c` of `O(p)`,
    `κ = contraction(b_p ⊗ c)` a unit (`m5ce_positiveSection_contraction`); tensors of frames are
    frames (`sheafTensorSection`, `sheafTensorSection_map`); induct as in `m5ce_listCoordinate_one`.
(B) An iso `e₀ : O(div f) ≅ O_X` (`actualRRDivisorSheaf_principal`, `divisorSheaf (d,0)` is
    `finiteSheafList d d.support.toList`) maps a frame on `W` to a unit of `Γ(W)`; so
    `germ(e₀ T) = φ_x · unit` and `germ(e₀ T)/f` is a unit of every stalk
    (`frrCanonical_krull_step` gives `f/φ_x` a stalk unit).
(C) Stalk units everywhere ⇒ `a ∈ Γ(X, ⊤)ˣ` (`frrCanonical_spread_unit` + gluing, germs injective by
    `frrCanonicalGermK_injective`); `e := e₀ ≪≫ (mult. by a⁻¹)` (e.g. `frrCanonicalGaugeIso` on the
    one-element cover with `chartOneIso`), then `germ(e T) = f`.
-/
/-! # CONTINUATION NOTE — UPDATE 4

M5ce-close is CLOSED in `rr/FaltingsRRM5ceClosed.lean` (built, ~100 s, root added, axioms
`propext, Classical.choice, Quot.sound`):
* generic `m5ce_pv_res`, `m5ce_pv_frame_ne_zero` (Fr); predicate `M5ceFrameAt M d y` (section near the
  centre, `pv_y ≠ 0`, Green norm continuous at `y`), `m5ce_frame_res`, `m5ce_frameAt_tensor`,
  `m5ce_unitFrameAt`; `m5ce_negativeFrameAt`, `m5ce_positiveFrameAt` (P, via the dual relation),
  `m5ce_powerFrameAt`, `m5ce_intFrameAt`, **`m5ce_listFrameAt`** (every `(d, ps)`, every point; LCI `C`).
* (F) `m5ce_coord_section_eq` (coordinate of `pv s` = `b(q) ·` coordinate of `eOmega⁻¹ dz_c`),
  `m5ce_greenFrameLogNorm_continuousAt`, **`arakelovOmegaRelGreenContinuous_holds`** (any `P, A`),
  `arakelovOmegaRelGreenAdmissible_holds` (if `μ_A(X_w) = 1`), **`arakelovOmegaLogRatioConstant_muAr_closed`**,
  **`Noether.faltingsNoether_theorem6_lambda_closed`** (Theorem 6 without the two M5ce Props).
* For an ARBITRARY iso `e : O(D) ≅ O_X` (general `d, ps`): `m5ceIsoRatio … e q` (`ρ`), `m5ce_isoRatio_pos`,
  `m5ce_isoRatio_spec` (`|e(v)| = ρ(q) · ‖v‖_Green`, the two `coreNorm`s of `ArakelovPrincipalGreenIsometry`),
  `m5ce_isoRatio_continuousAt`.
REMAINING for `ArakelovPrincipalGreenIsometry f` (rr/FaltingsPrincipalFinal.lean NOT written):
(a) The Prop is stated for a `ProjectiveFlatRelativeCurve C`; the frames need an LCI curve (the negative
    support step uses `actualRRCanonicalSelected_exists_chart`). Prove it for `C₀ = C.toProjectiveFlat…`
    of an LCI `C` (enough for Theorem 7(a): `X.C` is LCI); the M5b restatement then takes LCI `C`.
    By `m5ce_isoRatio_spec` the Prop for `e` is `∀ w q, ρ_e(q) = exp(-c_w(f))`.
(b) Off the support (`U = m5ceOffOpen`-analogue for `dv f`): with `T = m5ceListSection … U (dv f) ps`
    (`m5ce_listCoordinate_one`, coefficient `m5ce_listCoef_away`), the proof of
    `m5ce_isoRatio_continuousAt` gives `ρ_e(q) = |h(q)| · coef_q`, `h = m5cePointEval (ι.app U (e.hom.app U T))`;
    with `arakelovPrincipal_greenExpansion_pointwise` (`log|f| = Σ n_x log G(x,·) − c_w(f)`, cf.
    `m5ce_log_listCoef`) this is `log ρ_e = log |h/f| − c_w(f)` off the support.
(c) Constancy: `log ρ_e + c_w(f)` is continuous on `X_w` (`m5ce_isoRatio_continuousAt`) and equals
    `log|h/f|` off a finite set, where `h/f` is chart-analytic and nonvanishing
    (`RR.m5ce_chartAnalyticAt_pointEval`, `RR.m5ce_logNorm_harmonic_of_chartAnalyticAt`; algebraic
    meromorphy of `f`: rr/FaltingsArakelovAlgebraicMeromorphic*.lean). Removable singularity as in
    `m5ce_greenFrameLocalForm_of_continuousAt`, then `RR.arakelovWeakHarmonic_eq_mean` ⇒ `ρ_e ≡ λ_w e^{-c_w(f)}`.
(d) Normalisation `λ_w = 1`: needs the ALGEBRAIC identification `h = a · f` on `U` with `a ∈ Γ(X, O_X)^×`
    (= `O_K^×`), i.e. `e ∘ (mult. by f)⁻¹ ∈ Aut(O_X)`; then use `e' = a⁻¹ • e`. Candidate input:
    `frrZ_divisorSheaf_H0Equiv` (rr/FaltingsZetaH0NegativeDegree.lean, SOURCE ONLY, not built). Without (d)
    only an isometry up to constants `λ_w > 0` is reachable; the A05 degree would then need
    `Σ_w mult_w · log λ_w = 0`, which again is the product formula for the unit `a`.
Then M5b / Theorem 7(a) without `hS`: `arakelovPrincipal_pair_eq_zero_isometry`,
`faltingsTheorem7a_genusOne_isometry` (rr/FaltingsPrincipalUnconditional.lean) with the isometry.
-/
/-! # CONTINUATION NOTE — UPDATE 3 (supersedes UPDATE 2's item (N))

(N) is DONE in `rr/FaltingsRRM5ceGreenSupportNegative.lean` (built, 33 s, root added, axioms standard):
* `m5ce_supportGreen_factor` (+ `_generic`): near `y = x_j`, `G(y,q) = ‖t(q)‖ · c(q)`, `c` continuous at
  `y`, `c y = RR.horizontalGreenCoefficient j` (hker recovered from the stored `ker.ideal (D a) = (t)`).
* generic: `m5ce_chartAnalyticAt_continuousAt`, `m5ce_pointEval_continuousAt`, `m5ce_range_of_center`,
  `m5ce_pointEval_res`, `m5ce_pointEval_mul`, `m5ce_norm_continuousAt_of_factor`,
  `m5ce_continuousAt_of_isOpenEmbedding`.
* `m5ceDatumNorm C σ M d U s q` := `‖(d q).coordinate (m5cePv ι q M U _ s)‖ / (d q).coefficient` if the
  centre of `q` is in `U` (else 0); `m5ceDatumNorm_of_mem`.
* `m5ce_negativeCoefficient_at_support`, `m5ce_allGreen_split`,
  `m5ce_negativeNorm_continuousAt_support`, `m5ce_negativeNorm_continuousAt_away`, and
  **`m5ce_negativeNorm_continuousAt`**: for EVERY prime `p`, point `y`, section `s ∈ Γ(I_p, U)` with
  centre `y ∈ U`, `m5ceDatumNorm … (RR.primeNegative p) (RR.primeNegativePointGreenDatum …) U s` is
  continuous at `y`.
* (RY) DONE (same file): `m5ceFibreNorm C σ F coord coef V S` (Green norm of `S ∈ Γ(F, V)` on
  `X_σ`), **`m5ce_fibreNorm_continuousAt_of_frame`** (one section `S₀`, `S₀(y) ≠ 0`, Green norm
  continuous at `y` ⇒ every section's Green norm continuous at `y`), `m5ceDatumNorm_eq_fibreNorm`,
  predicate **`M5ceGreenContinuousAt C σ M d y`** (all Y-sections of `ι^*M` near `y`) and
  **`m5ce_greenContinuousAt_of_frame`** (an X-section `s` with `pv_y s ≠ 0` and continuous
  `m5ceDatumNorm` suffices).
REMAINING (no further analysis needed; all sheaf bookkeeping):
(Fr) X-frames: `LocallyRankOne M` (def: `∀ x, ∃ U ∋ x, Nonempty (M.restrict U.ι ≅ 𝒪)`) gives
     `T ∈ Γ(M, U)` with `pv_q T ≠ 0` for all `q` over `U` (`actualPointCoordinates_generator` after
     `TraceFramePointNorms.pointSection_comp`); restriction: `geometricComplexPointSection_restrict`.
(P)  `O(p)`: `m5ce_positiveCoordinate_pointSection` (valid at EVERY q) gives
     `N₊(s) = ‖ev(contraction(e ⊗ s))‖ / N₋(e)` for a negative frame `e` (coefficient of the positive
     datum is the inverse: `RR.primePositivePointGreenDatum_eq_1`); then (RY).
(T)  tensor: `m5ce_tensorCoord_pv` (coordinates multiply on pure tensors), coefficients multiply
     (`nfm% actualRRTensorPointGreenDatum.eq_1`); frames `T_M ⊗ T_N`; then (RY). Induct over
     `RR.primePowerPointGreenDatum_eq_1/2`, `RR.integerPrimePointGreenDatum_eq_1/2`,
     `RR.finiteSheafListPointGreenDatum_eq_1/2` (general `d, ps`).
(F)  `ℓ_c q = log (e^{-ω_w} · NY(S'))` with `S'` the Y-section `(ι^* eOmega.inv)(omegaAdjKaehlerIso⁻¹ dz_c)`
     on `cotangentFrameDom c`, then `ArakelovOmegaRelGreenContinuous`, then
     `arakelovOmegaLogRatioConstant_muAr_of_continuous`. For the principal isometry, (T) for
     `(dv f, (dv f).support.toList)` gives continuity of the left side; the off-support agreement
     still has to be assembled: the Green expansion `log|f| = Σ n_x log G(x,·) − c_w(f)` off the
     support is `arakelovPrincipal_greenExpansion_pointwise` (rr/FaltingsArakelovPrincipalGreen.lean,
     under `ArakelovPrincipalLocalStructure`; its replacement by `ArakelovPrincipalLogAbs*` is in
     rr/FaltingsArakelovPrincipalLocal.lean and rr/FaltingsArakelovAlgebraicMeromorphicContinuity.lean),
     the datum off the support is `m5ce_listCoef_away` + `m5ce_listCoordinate_one`; what is missing
     is the comparison of `e : O(div f) ≅ O_X` with the unit frame `m5ceListSection` (a regular unit
     times `f`).
Still not written: rr/FaltingsRRM5ceClosed.lean, rr/FaltingsPrincipalFinal.lean.
-/
/-! # CONTINUATION NOTE — UPDATE 2 (supersedes everything below)

Step 3 is REDUCED to continuity in `rr/FaltingsRRM5ceGreenSupport.lean` (built, 38 s, root added):
`m5ce_mem_primePoints_of_range` (centre on `closure p` ⇒ point of `p_w`, `p` horizontal),
`m5ce_mem_primePoints_of_not_off`, `m5ce_offOpen_punctured` (isolation of support points),
**`m5ce_greenFrameLocalForm_of_continuousAt`** (if `ℓ_c` is continuous at `y`, the body of the Prop
holds at `y`; any `y`, by Riemann's removable singularity for
`k(z) = e^{−ω} b(Φ⁻¹z)⁻¹ (z − z₀)^{n_y}`), **`arakelovOmegaRelGreenFrameLocalForm_of_continuous`**
(`ArakelovOmegaRelGreenContinuous ⇒ ArakelovOmegaRelGreenFrameLocalForm`),
`arakelovOmegaRelGreenAdmissible_of_continuous`, **`arakelovOmegaLogRatioConstant_muAr_of_continuous`**
(M5ce-close at `μ_Ar` from `ArakelovOmegaRelGreenContinuous` ALONE).

REMAINING (the single analytic-algebraic input): `ArakelovOmegaRelGreenContinuous`, i.e. continuity of
`ℓ_c` at the support points (off the support it follows from `m5ce_greenFrameLocalForm_off`). Plan,
stated for a GENERAL divisor `(d, ps)` so that it also gives `ArakelovPrincipalGreenIsometry f`
(both sides of the isometry are continuous in `t`, and they agree off the support):
(N)  Negative factor at a support point. `p` horizontal, `y = q[j]`, `sx : Γ(I_p, Vc)`, centre
     `y ∈ Vc`; `N(q) = ‖χ_q(pv_q sx)‖ / coef_q` is continuous at `y`. Ingredients (all built):
     at `y`: `actualRRCanonicalSelected_exists_chart` + `actualRRCartierFactor_frameRatio_atChart`
     + `actualRRNegativeCoordinate_at_support` (rr/FaltingsRRHorizontalTraceFrameCartierFactor{Frame,
     Instance}.lean; copy the pattern of `actualRRTraceFrameCartierFactor_holds`): coordinate
     `= l(y)` where `ι(sx) = l · t` on `W₁` (`t` = equation of `horizontalGreenData`);
     coefficient `horizontalGreenCoefficient · horizontalOtherGreenProduct`
     (`complexFibreCartierGreenNormCoefficient … t 0`). Off `y`: `m5ce_negativeCoordinate_pointSection`
     (coordinate `= ev_q(ι sx) = l(q) t(q)`), `m5ce_negativeCoef_away` (`∏_k G(x_k, q)`).
     Limit: `complexFibreCartierGreen_section_eventuallyEq` (ComplexFibreCartierGreenWeight.lean):
     `G(y, ψ⁻¹ z) = ‖E z t‖ · coef(z)` near `0` INCLUDING `0`, `coef` smooth
     (`complexFibreCartierGreen_positive_smooth_near_pole`). Its `hker` follows from the stored
     `ker.ideal U = (t)` because `ψ.symm 0` does not depend on the stored `r`
     (`mapOfLE_restrictChart_symm`, `mapOfLE` injective; cf. the end of
     `actualRRHorizontalPoint_exists_originalGreenFrame`). `arakelovPrimePoints_nodup` turns
     `horizontalOtherGreenProduct_eq` into `∏_{k ≠ j}`.
(P)  Positive factor: dual (`m5ce_positiveCoordinate_pointSection`, `actualRRCartierFactor_positive_dual`).
(T)  Pure tensors: norms multiply (`m5ce_tensorCoord_pv`, `m5ce_tau_pointSection`); build a frame
     `T` of `O(D)` near `centre y` from a local generator of `I_p` (chart availability gives
     `e : I_p|U ≅ O_U`) and the unit sections `m5ceNegUnit`/`m5cePositiveSection` of the other primes.
(F)  `v = (a(v)/a(T)) · T` (`RR.m5ce_coord_ratio`) with `a(T_y) ≠ 0` (coordinate `l(y) ≠ 0` by
     `RR.arakelovComplexPointUniformizer_holds`, `arakelovUniformizer_chartCoefficient_simpleZero`).
Not written (would need a sorry): rr/FaltingsRRM5ceClosed.lean, rr/FaltingsPrincipalFinal.lean.
-/
/-! # CONTINUATION NOTE — UPDATE (supersedes the "NEXT" items below)

Steps 1 (2b assembly with `D_w(y) = 0`) and 2 (sum rewrite) are DONE in
`rr/FaltingsRRM5ceGreenOffSupport.lean` (built, 16 s, root added):
`m5ceOffOpen` (`U_off`), `m5ceComplexDivisor_mem_support`, `m5ceComplexDivisor_eq_zero_of_off`,
`m5ce_greenRegularPart` (continuous Green regular part `R` at any `y`, from
`arakelovGreenDiagonalRegularization_holds`), `m5ce_negCoef_pos`, `m5ce_log_negCoef`,
**`m5ce_log_listCoef`** (`log coef_q = −log ‖1_{D_w}‖_G(q)` off the support),
`m5ceKaehlerUnitSection`/`m5ceKaehlerCoef` (fixed regular function `b`),
**`m5ce_coord_frame_mul_eval`** (`coord(eOmega⁻¹ dz_c) · b = 1`; uses the Kähler cotangent frame
as second coordinate, so no `localFrames_of_locallyRankOne` needed),
`m5ce_greenFrameLogNorm_off`, and **`m5ce_greenFrameLocalForm_off`**: the full body of the Prop
at every `y` with centre in `U_off`.

REMAINING: step 3 (centre(y) = p for a horizontal `p ∈ supp`, i.e. `y = x_j ∈ p_σ`), then the
final file. For `q ≠ y` near `y` the off-support formula already applies (points near `y` are away),
so only the VALUE at `y` must be matched: `ℓ_c(y) = Σ_{x≠y} n_x log G(x,y) + n_y R(y) + H(y)`.
Useful facts found: `complexFibreMultiplicativeGreen_chart_eventuallyEq`
(RequestProject/Archimedean/ComplexFibreMultiplicativeGreen.lean): near `y`,
`G(y,·) = ‖z − z(y)‖ · exp(−Re LRP_y(·))` with `LRP_y = complexFibreLogRegularPart … y` smooth, so
take `R = −Re LRP_y` (continuous everywhere). The support datum coefficient is
`horizontalGreenCoefficient · horizontalOtherGreenProduct` (`RR.horizontalSupportPointGreenDatum_coefficient`)
and the pole coefficient is `exp(−Re LRP_y(y)) / ‖(E t)'(ξ)‖`
(`complexFibreCartierGreenNormCoefficient_pole`, ComplexFibreCartierGreenWeight.lean). The missing
piece is the selected support coordinate (`RR.horizontalSupportCoordinatesAt`, chosen chart of
`RR.horizontalSupportChartFamily`): show `coord_y(v) = lim_{q→y} ι(v_q)/t(q)` with `t` the local
equation of `horizontalGreenData`. Then use `ArakelovComplexPointUniformizer`
(`RR.arakelovComplexPointUniformizer_holds`) for the simple zero of `t`. Coordinator request: state
this support-point lemma for a GENERAL divisor `d, ps` (not only `omega_rel`), so that it also closes
`ArakelovPrincipalGreenIsometry f` (rr/FaltingsPrincipalUnconditional.lean).
-/
/-! # CONTINUATION NOTE (for the next worker on `ArakelovOmegaRelGreenFrameLocalForm`)

Status: this file reduces `ArakelovOmegaRelGreenAdmissible` / `…Continuous` (and M5ce-close at
`μ_Ar`) to the named Prop `ArakelovOmegaRelGreenFrameLocalForm` below. The datum dictionary
needed to PROVE that Prop is being built in
* `rr/FaltingsRRM5ceGreenNegativeAway.lean` (done): negative horizontal datum off `p_σ`
  (coordinate = ideal functional, coefficient `∏_j G(x_j,q)`), and the COEFFICIENT of the whole
  recursion off the support: `m5ce_listCoef_away`:
  `coef_q(O(D)) = ∏_{p ∈ ps} (m5ceNegCoef p q)^(−d_p)`.
* `rr/FaltingsRRM5ceGreenCoordinates.lean` (done): the coordinate LAYERS:
  `m5ce_negativeCoordinate_away` (ideal functional, also vertical), `m5ce_positiveCoordinate_eq`
  (`χ₊(t) = ev(τ(χ₋⁻¹ 1, t))`), `m5ce_tensorCoordinate_tau`. For point values of pure tensor
  SECTIONS use the existing generic `TraceFramePointNorms.receiver_pointSection_tmul`,
  `pointMap_section`, `pointSection_comp` (rr/FaltingsRRHorizontalTraceFramePointTensor.lean,
  built) and `geometricComplexPointSection_smul`.

* `rr/FaltingsRRM5ceGreenChartAnalytic.lean` (done, built, 9 s): `RR.M5ceChartAnalyticAt y F`
  (`F = g ∘ Φ_y` near `y`, `g` holomorphic), closed under const/mul/inv/div/`Finset.prod`,
  `.eventually_ne`; `RR.m5ce_chartAnalyticAt_pointEval` (point evaluation `RR.m5cePointEval V T`
  of a regular function on `V ⊆ X_σ`), `RR.m5ce_chartAnalyticAt_value` (value `RR.m5ceValue U b`
  of `b ∈ Γ(X, U)`), `RR.m5ce_logNorm_harmonic_of_chartAnalyticAt` (`F y ≠ 0` ⇒ `log ‖F‖ = Re H`
  near `y` inside any open `S`, `H` real, `Δ_F H = 0`), `RR.m5ce_coord_ratio`
  (`e x = e t · (a x / a t)` for two coordinates of a line).
* `rr/FaltingsRRM5ceGreenSectionCoordinates.lean` (done, built, 20 s): `m5cePv f p M U hU s` (point
  value of `f^* s`); `m5ce_unitEval_pointSection`, `m5ce_unitCoord_pointSection`,
  `m5ce_unitHomCoord_pointSection` (unit coordinates of point values = `actualPointEvaluation`);
  `m5ce_tau_pointSection` (`τ(pv a, pv b) = pv(a ⊗ b)`); factor layers off the support:
  `m5ce_negativeCoordinate_pointSection` (`χ₋(pv e) = ev(ι(e))`),
  `m5ce_positiveCoordinate_pointSection` (`χ₊(pv s) · χ₋(pv e) = ev(contraction(e ⊗ s))`),
  `m5ce_negativeUnitSection` (on `U` disjoint from `closure p`, `I_p` has a section `e` with
  `ι(e) = 1`), `m5cePositiveSection` (`1_p` on `U`) with `m5ce_positiveSection_contraction`, and
  **`m5ce_negativeCoordinate_one`, `m5ce_positiveCoordinate_one`**: both factor coordinates are `1`.

* `rr/FaltingsRRM5ceGreenUnitFrame.lean` (done, built, 17 s): **2a' is DONE**.
  `m5ce_orderedPoint_center` (centre of `horizontalOrderedPoint p j` is `p.1`, any `σ`),
  `m5ce_away_of_disjoint`, the sections `m5ceNegUnit`, `m5cePowerSection`, `m5ceIntSection`,
  `m5ceListSection C hregular hdim U d ps : Γ(finiteSheafList d ps, U)`, and
  **`m5ce_listCoordinate_one`**: if `U` misses `range (primeImmersion p)` for all `p ∈ ps` and
  `centre q ∈ U`, the datum coordinate of `m5cePv ι q.val _ U hU (m5ceListSection … d ps)` is `1`.
  (Generic helper `m5ce_tensorCoord_pv`; to pass through the private `if positive` sheaf types,
  use `exact (m5ce_tensorCoord_pv …).trans …` rather than `rw`.)
  NEXT: 2b' below (for `O(omega_rel)`: `d = omega_rel.1`, `ps = omega_rel.1.support.toList`,
  `U = (⋃_{p ∈ supp} range (primeImmersion p))ᶜ`, closed since each range is `closure {p}`),
  then the sum rewrite `∏_p (m5ceNegCoef p q)^(-d_p)` ↦ `Σ_x D_w(x) log G(x,q)` (use
  `RR.arakelovPrimePoints` = `primeHorizontalOrderedPoints` for `σ = w.embedding`,
  `arakelovPrimePoints_center`, `arakelovPrimePoints_nodup`), then step 3 with
  `RR.arakelovComplexPointUniformizer_holds C` (rr/FaltingsArakelovComplexPointUniformizer.lean,
  built), then the final file.

SIMPLIFIED PLAN for 2a/2b (replaces the old one below for the off-support case):
2a'. Let `U ∋ centre(y)` be the complement of `⋃_{p ∈ supp} range(primeImmersion p)`. Build
    `T_D ∈ Γ(O(D), U)` by the list recursion: `primePower true n`: `1_p ⊗ (… ⊗ 1)`,
    `primePower false n`: `e ⊗ (… ⊗ 1)`, list: `sheafTensorSection` of the factors. By
    `receiver_pointSection_tmul` + the two `_one` lemmas + `m5ce_unitCoord_pointSection` (unit
    layer, `map_one`), the datum coordinate of `pv(T_D)` at every away `q` over `U` is `1`.
    Still needed: `centre(horizontalOrderedPoint p j) ∈ range(primeImmersion p)` (so points over
    `U` are `m5ceAway`), and the unfolding of `finiteSheafListPointGreenDatum` coordinates
    (`RR.finiteSheafListPointGreenDatum_eq_2`, `nfm% actualRRTensorPointGreenDatum.eq_1`, the
    coordinate is `nst% actualRRArithmeticTensorPointCoordinates` = receiver for `ι`, `q.val`).
2b'. `v_q = eOmega⁻¹(dz_c(q))` is the point value of a section `s` of `ι^*O(D)` on the frame
    domain (`pointIso_inv_section`, `pointMap_section`). Take any trivialization `A'` of
    `ι^*O(D)` on `W ∋ y` (`localFrames_of_locallyRankOne` + `pullback_locallyRankOne`); with
    `a = actualPointCoordinates … A'`, `m5ce_coord_ratio` gives
    `coord(v_q) = coord(pv T_D) · a(v_q)/a(pv T_D) = a(v_q)/a(pv T_D)`; both are
    `m5cePointEval` of regular functions (`arakelovPointCoordinates_section`), so chart-analytic;
    `a(pv T_D)(y) ≠ 0` since `coord(pv T_D) = 1`. Then `m5ce_greenNorm` = `|coord| / coef`,
    `m5ce_listCoef_away` and `m5ce_logNorm_harmonic_of_chartAnalyticAt` give the local form with
    `D_w(y) = 0`. `dz_c(q) ≠ 0` (generator, `actualPointCoordinates_generator`) gives `coord ≠ 0`.

Remaining plan (item numbers as in the coordinator's request):
2a. Off support, for an arithmetic local frame `T = ⊗ T_p` of `O(D)` on an affine `U ∋ centre(y)`
    (negative factor: frame `e_p` of `I_p`; positive factor: frame `f_p` of `O(p)`), the datum
    coordinate of `T(q)` is `∏ ι(e_p)(q)^{n} · ∏ (ev(e_p ⊗ f_p)(q)/ι(e_p)(q))^{n}` by induction on
    the insertion list (`receiver_pointSection_tmul` + the two layer lemmas + `pointMap_section`
    for the ideal functional), i.e. the value at `q` of a regular function on `U`, hence (through
    `arakelovValue_eq_chartCoefficient`, rr/FaltingsArakelovAlgebraicMeromorphicLocalFormPoints)
    holomorphic in the chart.
2b. The frame `eOmega⁻¹(dz_c)` is the point value of an algebraic section of `ι^* O(D)` on the
    frame domain (dz_c = point value of the cotangent frame of the complex fibre's Kähler sheaf,
    `arakelovOmegaFrameDifferential`; transport by `omegaAdjKaehlerIso` and `eOmega`); write it
    as `h · ι^*T` with `h` a regular unit on an open of `X_σ` (holomorphic).
    Then off support `ℓ_c = log |h · coord(T)| − ω_w + Σ_x D_w(x) log G(x,·)`
    (`m5ce_listCoef_away`; rearrange `∏_p ∏_j` into `Σ_x D_w(x)` using
    `RR.arakelovPrimePoints` = `primeHorizontalOrderedPoints`), and
    `arakelovChartLogNorm_harmonicExtension` gives `H`.
3.  At a support point `y ∈ p_σ` the negative coordinate is the SELECTED SUPPORT coordinate and
    the coefficient the regularized pole coefficient times the other Green factors
    (`actualRRHorizontalSupportPointGreenDatum`); show it equals the limit, i.e. supplies the
    value `R(y)` of the Green regular part in the Prop (simple zero of the local equation:
    `ArakelovComplexPointUniformizer`, rr/FaltingsArakelovAlgebraicMeromorphicLocalFormPoints).
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean ArithCoh.Faltings
open ArithCoh.Jorgenson.OmegaAdjKaehler ArithCoh.Jorgenson.DeligneDualLine
open scoped Classical BigOperators Topology ContDiff Manifold
namespace ArithCoh.Faltings.RiemannRochConstruction

/-! ### One fibre: local currents glue on a set -/

section OneFibre
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance m5ceLFTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance m5ceLFMeasurableSpace : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)

variable
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

local notation "Pt" => ComplexRationalPoint C σ
local notation "μ" => complexFibreGlobalAreaMeasure C σ hSmooth
  (SheafOfModules.unit C.X.ringCatSheaf) P A
local notation "LF" => complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A
local notation "Sm" => complexFibreSmoothScalarSubmodule C σ hSmooth

/-- **Local currents glue on a set.** -/
theorem m5ce_log_current_of_localFormOn (u : Pt → ℝ) (D : Pt →₀ ℤ) (S : Set Pt)
    (h : ∀ y ∈ S, ∃ W : Set Pt, IsOpen W ∧ y ∈ W ∧
      W ⊆ (arakelovGreenPoleChart C σ hSmooth y).source ∧
      (∀ x ∈ D.support, x ∈ W → x = y) ∧
      ∃ H : Sm, (∀ q, (H.val q).im = 0) ∧ (∀ q ∈ W, (LF H).val q = 0) ∧
        ∀ q ∈ W, q ≠ y → u q = (D y : ℝ) * Real.log ‖arakelovGreenPoleChart C σ hSmooth y q -
          arakelovGreenPoleChart C σ hSmooth y y‖ + (H.val q).re)
    (φ : Sm) (hφS : tsupport φ.val ⊆ S) :
    Integrable (fun q => ((u q : ℝ) : ℂ) * (LF φ).val q) μ ∧
      (∫ q, ((u q : ℝ) : ℂ) * (LF φ).val q ∂μ) = -(D.sum fun x n => (n : ℂ) * φ.val x) := by
  haveI : CompactSpace Pt := complexRationalPoint_compactSpace C σ
  have hloc : ∀ y : Pt, ∃ W : Set Pt, IsOpen W ∧ y ∈ W ∧ ∀ ψ : Sm, tsupport ψ.val ⊆ W →
      tsupport ψ.val ⊆ tsupport φ.val →
        Integrable (fun q => ((u q : ℝ) : ℂ) * (LF ψ).val q) μ ∧
        (∫ q, ((u q : ℝ) : ℂ) * (LF ψ).val q ∂μ) = -(D.sum fun x n => (n : ℂ) * ψ.val x) := by
    intro y
    by_cases hy : y ∈ tsupport φ.val
    · obtain ⟨W, hWo, hyW, hWs, hWD, H, hH, hHW, hu⟩ := h y (hφS hy)
      exact ⟨W, hWo, hyW, fun ψ hψ _ =>
        (RR.arakelovLog_localCurrent C σ hSmooth P A u D y W hWs hWD H hH hHW hu).2 ψ hψ⟩
    · refine ⟨(tsupport φ.val)ᶜ, (isClosed_tsupport _).isOpen_compl, hy, fun ψ hψ hψφ => ?_⟩
      have hz : ∀ q, q ∉ tsupport ψ.val := fun q hq => hψ hq (hψφ hq)
      have hfun : (fun q => ((u q : ℝ) : ℂ) * (LF ψ).val q) = fun _ => 0 := by
        funext q
        rw [arakelovFaltingsLaplacian_eq_zero_of_notMem_tsupport (A := A) ψ q (hz q), mul_zero]
      have hψ0 : ∀ q, ψ.val q = 0 := fun q => image_eq_zero_of_notMem_tsupport (hz q)
      rw [hfun]
      refine ⟨integrable_zero _ _ _, ?_⟩
      simp [Finsupp.sum, hψ0]
  choose W hWo hyW hloc using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W hWo
    (fun y _ => Set.mem_iUnion.mpr ⟨y, hyW y⟩)
  let U : t → Opens Pt := fun i => ⟨W i.1, hWo i.1⟩
  have hU : (⨆ i, U i) = ⊤ := by
    apply top_unique
    intro q _
    obtain ⟨y, hy, hq⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ q))
    exact Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hq⟩
  letI := complexFibreChartedSpace C σ hSmooth
  obtain ⟨ρ, hρ⟩ := complexFibre_exists_smoothPartition C σ hSmooth U hU
  have hsum : ∀ x, ∑ i : t, ρ i x = 1 := fun x => by
    rw [← finsum_eq_sum_of_fintype]; exact ρ.sum_eq_one (Set.mem_univ x)
  let φi : t → Sm := fun i => RR.arakelovSmoothRealMul C σ hSmooth (ρ i) (ρ i).contMDiff φ
  have hφi_val : ∀ i x, (φi i).val x = (ρ i x : ℂ) * φ.val x := fun _ _ => rfl
  have hφi_supp : ∀ i, tsupport (φi i).val ⊆ W i.1 := by
    intro i
    have hsub : tsupport (fun x => ((ρ i x : ℝ) : ℂ)) ⊆ tsupport (ρ i) :=
      closure_mono (fun x hx h => hx (by simp [h]))
    change tsupport (fun x => ((ρ i x : ℝ) : ℂ) * φ.val x) ⊆ W i.1
    exact (tsupport_mul_subset_left.trans hsub).trans (hρ i)
  have hφi_suppφ : ∀ i, tsupport (φi i).val ⊆ tsupport φ.val := fun i => by
    change tsupport (fun x => ((ρ i x : ℝ) : ℂ) * φ.val x) ⊆ _
    exact tsupport_mul_subset_right
  have hφ_sum : φ = ∑ i : t, φi i := by
    apply Subtype.ext
    funext x
    rw [Submodule.coe_sum, Finset.sum_apply]
    simp only [hφi_val, ← Finset.sum_mul]
    push_cast [← Complex.ofReal_sum, hsum x]
    simp
  let LFh : Sm →+ Sm :=
    { toFun := LF
      map_zero' := by
        have h0 := complexFibreSmoothScalarFaltingsLaplacian_add C σ hSmooth A 0 0
        rw [add_zero] at h0
        exact (left_eq_add.mp h0)
      map_add' := complexFibreSmoothScalarFaltingsLaplacian_add C σ hSmooth A }
  have hLF_sum : ∀ q, (LF φ).val q = ∑ i : t, (LF (φi i)).val q := by
    intro q
    conv_lhs => rw [hφ_sum]
    change (LFh (∑ i : t, φi i)).val q = _
    rw [map_sum, Submodule.coe_sum, Finset.sum_apply]
    rfl
  have hi := fun i : t => hloc i.1 (φi i) (hφi_supp i) (hφi_suppφ i)
  have hfun : (fun q => ((u q : ℝ) : ℂ) * (LF φ).val q) =
      fun q => ∑ i : t, ((u q : ℝ) : ℂ) * (LF (φi i)).val q := by
    funext q
    rw [hLF_sum q, Finset.mul_sum]
  rw [hfun]
  refine ⟨integrable_finset_sum _ fun i _ => (hi i).1, ?_⟩
  rw [integral_finset_sum _ fun i _ => (hi i).1]
  simp only [fun i => (hi i).2]
  rw [Finset.sum_neg_distrib]
  congr 1
  simp only [Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [hφi_val, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← Complex.ofReal_sum, hsum x, Complex.ofReal_one, one_mul]

end OneFibre

/-! ### The M5ce data -/

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance m5ceLFTopologyW (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
local instance m5ceLFMeasurableSpaceW (w : InfinitePlace K) :
    MeasurableSpace (ComplexRationalPoint C₀ w.embedding) :=
  borel (ComplexRationalPoint C₀ w.embedding)
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K,
    PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding))
  (omega_rel : RR.Divisor C.toProjectiveFlatRelativeCurve)
  (eOmega : RR.divisorSheaf C.toProjectiveFlatRelativeCurve hregular hdim omega_rel ≅ omegaAdj C)

/-- `omega_rel` on `X_w`: `Σ_p n_p Σ_{x ∈ p_w} x`. -/
def m5ceComplexDivisor (w : InfinitePlace K) : ComplexRationalPoint C₀ w.embedding →₀ ℤ :=
  ∑ p ∈ omega_rel.1.support, omega_rel.1 p •
    ((RR.arakelovPrimePoints C₀ hregular hdim p w).map fun x => Finsupp.single x (1 : ℤ)).sum

/-- `deg D_w = Σ_p n_p deg p`. -/
theorem m5ceComplexDivisor_degree (w : InfinitePlace K) :
    arakelovDivisorDegree (m5ceComplexDivisor C hregular hdim omega_rel w) =
      ∑ p ∈ omega_rel.1.support, (omega_rel.1 p : ℝ) * RR.primeGenericDegree C₀ hregular hdim p := by
  let φ : (ComplexRationalPoint C₀ w.embedding →₀ ℤ) →+ ℝ := AddMonoidHom.mk'
    (fun D => arakelovDivisorDegree D) (fun a b => by
      change Finsupp.sum (a + b) (fun _ n => (n : ℝ)) =
        Finsupp.sum a (fun _ n => (n : ℝ)) + Finsupp.sum b (fun _ n => (n : ℝ))
      rw [Finsupp.sum_add_index'] <;> intros <;> push_cast <;> ring)
  have hsingle : ∀ x, φ (Finsupp.single x 1) = 1 := fun x => by
    change arakelovDivisorDegree (Finsupp.single x (1 : ℤ)) = 1
    unfold arakelovDivisorDegree
    rw [Finsupp.sum_single_index] <;> simp
  change φ _ = _
  unfold m5ceComplexDivisor
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_zsmul, zsmul_eq_mul, map_list_sum, List.map_map]
  congr 1
  have hl : ((RR.arakelovPrimePoints C₀ hregular hdim q w).map (φ ∘ fun x =>
      Finsupp.single x (1 : ℤ))).sum = ((RR.arakelovPrimePoints C₀ hregular hdim q w).length : ℝ) := by
    simp only [Function.comp_def, hsingle, List.map_const', List.sum_replicate, nsmul_eq_mul,
      mul_one]
  rw [hl]
  by_cases hqh : ((C.toProjectiveFlatRelativeCurve).f q.1).asIdeal = ⊥
  · exact RR.arakelovPrimePoints_length C₀ hregular hdim q hqh w
  · rw [RR.primeGenericDegree_vertical C₀ hregular hdim q hqh]
    simp [RR.arakelovPrimePoints, dif_neg hqh]

/-- **Named Prop (the datum dictionary for `O(omega_rel)`): local form of the Green frame
log-norms.** Near every `y ∈ U_c`, `ℓ_c = Σ_{x ≠ y} n_x log G(x,·) + D_w(y) · R + H` with `H`
real, smooth and `Δ_F`-harmonic, and `R` continuous at `y` and equal to the Green regular part
`log G(y,·) − log |Φ_y − Φ_y(y)|` off `y`; no other point of `supp D_w` is nearby. -/
def ArakelovOmegaRelGreenFrameLocalForm : Prop :=
  ∀ (w : InfinitePlace K) (c y : ComplexRationalPoint C₀ w.embedding),
    y.val default ∈ cotangentFrameDom C₀ w.embedding hSmooth c →
    ∃ W : Set (ComplexRationalPoint C₀ w.embedding), IsOpen W ∧ y ∈ W ∧
      W ⊆ {q | q.val default ∈ cotangentFrameDom C₀ w.embedding hSmooth c} ∧
      W ⊆ (arakelovGreenPoleChart C₀ w.embedding hSmooth y).source ∧
      (∀ x ∈ (m5ceComplexDivisor C hregular hdim omega_rel w).support, x ∈ W → x = y) ∧
      ∃ (H : complexFibreSmoothScalarSubmodule C₀ w.embedding hSmooth)
        (R : ComplexRationalPoint C₀ w.embedding → ℝ),
        (∀ q, (H.val q).im = 0) ∧
        (∀ q ∈ W, (complexFibreSmoothScalarFaltingsLaplacian C₀ w.embedding hSmooth (A w) H).val q
          = 0) ∧
        ContinuousAt R y ∧
        (∀ q ∈ W, q ≠ y → R q = Real.log (complexFibreMultiplicativeGreen C₀ w.embedding hSmooth
            (P w) (A w) (hConnected w) y q) -
          Real.log ‖arakelovGreenPoleChart C₀ w.embedding hSmooth y q -
            arakelovGreenPoleChart C₀ w.embedding hSmooth y y‖) ∧
        ∀ q ∈ W, m5ceGreenFrameLogNorm C hregular hdim hSmooth P A hConnected omega_rel eOmega w c q =
          (∑ x ∈ (m5ceComplexDivisor C hregular hdim omega_rel w).support.erase y,
            (m5ceComplexDivisor C hregular hdim omega_rel w x : ℝ) *
              Real.log (complexFibreMultiplicativeGreen C₀ w.embedding hSmooth (P w) (A w)
                (hConnected w) x q)) +
          (m5ceComplexDivisor C hregular hdim omega_rel w y : ℝ) * R q + (H.val q).re

/-- `log ‖1_D‖ = Σ_{x ≠ y} n_x log G(x,·) + n_y log G(y,·)`. -/
theorem m5ce_greenLogNorm_split (w : InfinitePlace K)
    (D : ComplexRationalPoint C₀ w.embedding →₀ ℤ) (y q : ComplexRationalPoint C₀ w.embedding) :
    arakelovGreenLogNorm C₀ w.embedding hSmooth (P w) (A w) (hConnected w) D q =
      (∑ x ∈ D.support.erase y, (D x : ℝ) * Real.log (complexFibreMultiplicativeGreen C₀
        w.embedding hSmooth (P w) (A w) (hConnected w) x q)) +
      (D y : ℝ) * Real.log (complexFibreMultiplicativeGreen C₀ w.embedding hSmooth (P w) (A w)
        (hConnected w) y q) := by
  unfold arakelovGreenLogNorm
  rw [Finsupp.sum]
  by_cases hy : y ∈ D.support
  · rw [Finset.sum_erase_add _ _ hy]
  · rw [Finset.erase_eq_of_notMem hy, Finsupp.notMem_support_iff.mp hy, Int.cast_zero, zero_mul,
      add_zero]

variable {C hregular hdim hSmooth P A hConnected omega_rel eOmega}

/-- **Admissibility of the Green frame log-norms, degree `deg D_w`** (any area density). -/
theorem m5ce_greenFrame_admissibleOn
    (hL : ArakelovOmegaRelGreenFrameLocalForm C hregular hdim hSmooth P A hConnected omega_rel eOmega)
    (w : InfinitePlace K) (c : ComplexRationalPoint C₀ w.embedding) :
    ArakelovAdmissibleOn C₀ w.embedding hSmooth (P w) (A w)
      {q : ComplexRationalPoint C₀ w.embedding |
        q.val default ∈ cotangentFrameDom C₀ w.embedding hSmooth c}
      (m5ceGreenFrameLogNorm C hregular hdim hSmooth P A hConnected omega_rel eOmega w c)
      (arakelovDivisorDegree (m5ceComplexDivisor C hregular hdim omega_rel w)) := by
  intro φ hφ
  set D := m5ceComplexDivisor C hregular hdim omega_rel w
  set ℓ := m5ceGreenFrameLogNorm C hregular hdim hSmooth P A hConnected omega_rel eOmega w c
  set gL := arakelovGreenLogNorm C₀ w.embedding hSmooth (P w) (A w) (hConnected w) D
  set LF := complexFibreSmoothScalarFaltingsLaplacian C₀ w.embedding hSmooth (A w)
  let u : ComplexRationalPoint C₀ w.embedding → ℝ := fun q => ℓ q - gL q
  have hloc : ∀ y ∈ {q : ComplexRationalPoint C₀ w.embedding |
      q.val default ∈ cotangentFrameDom C₀ w.embedding hSmooth c},
      ∃ W : Set (ComplexRationalPoint C₀ w.embedding), IsOpen W ∧ y ∈ W ∧
        W ⊆ (arakelovGreenPoleChart C₀ w.embedding hSmooth y).source ∧
        (∀ x ∈ (-D).support, x ∈ W → x = y) ∧
        ∃ H : complexFibreSmoothScalarSubmodule C₀ w.embedding hSmooth,
          (∀ q, (H.val q).im = 0) ∧ (∀ q ∈ W, (LF H).val q = 0) ∧
          ∀ q ∈ W, q ≠ y → u q = ((-D) y : ℝ) *
            Real.log ‖arakelovGreenPoleChart C₀ w.embedding hSmooth y q -
              arakelovGreenPoleChart C₀ w.embedding hSmooth y y‖ + (H.val q).re := by
    intro y hy
    obtain ⟨W, hWo, hyW, -, hWs, hWD, H, R, hH, hHW, -, hR, hℓ⟩ := hL w c y hy
    refine ⟨W, hWo, hyW, hWs, fun x hx => hWD x (by simpa using hx), H, hH, hHW, ?_⟩
    intro q hq hqy
    change ℓ q - gL q = _
    rw [show ℓ q = _ from hℓ q hq,
      show gL q = _ from m5ce_greenLogNorm_split C hSmooth P A hConnected w D y q,
      hR q hq hqy, Finsupp.neg_apply, Int.cast_neg]
    ring
  obtain ⟨hiu, heu⟩ := m5ce_log_current_of_localFormOn C₀ w.embedding hSmooth (P w) (A w) u (-D) _
    hloc φ hφ
  obtain ⟨hiG, heG⟩ := arakelovGreenLogNorm_current C₀ w.embedding hSmooth (P w) (A w)
    (hConnected w) D φ
  have hfun : (fun q => ((ℓ q : ℝ) : ℂ) * (LF φ).val q) =
      fun q => ((u q : ℝ) : ℂ) * (LF φ).val q + ((gL q : ℝ) : ℂ) * (LF φ).val q := by
    funext q
    change ((ℓ q : ℝ) : ℂ) * _ = (((ℓ q - gL q : ℝ)) : ℂ) * _ + _
    push_cast
    ring
  rw [hfun]
  refine ⟨hiu.add hiG, ?_⟩
  rw [integral_add hiu hiG, heu, heG, Finsupp.sum_neg_index (fun _ => by simp)]
  simp only [Int.cast_neg, neg_mul]
  rw [Finsupp.sum, Finsupp.sum, Finset.sum_neg_distrib]
  ring

/-- **`ArakelovOmegaRelGreenAdmissible` from the local form**, when every (nonempty) `X_w`
has `μ_A(X_w) = 1`. -/
theorem arakelovOmegaRelGreenAdmissible_of_localForm
    (hL : ArakelovOmegaRelGreenFrameLocalForm C hregular hdim hSmooth P A hConnected omega_rel eOmega)
    (hV : ∀ w : InfinitePlace K, Nonempty (ComplexRationalPoint C₀ w.embedding) →
      Measure.real (complexFibreGlobalAreaMeasure C₀ w.embedding hSmooth
        (SheafOfModules.unit C.X.ringCatSheaf) (P w) (A w)) univ = 1) :
    ArakelovOmegaRelGreenAdmissible C hregular hdim hSmooth P A hConnected omega_rel eOmega := by
  intro w c
  by_cases hne : Nonempty (ComplexRationalPoint C₀ w.embedding)
  · have h := m5ce_greenFrame_admissibleOn hL w c
    rw [m5ceComplexDivisor_degree] at h
    rw [hV w hne, mul_one]
    exact h
  · haveI : IsEmpty (ComplexRationalPoint C₀ w.embedding) := not_nonempty_iff.mp hne
    intro φ _
    have hμ : complexFibreGlobalAreaMeasure C₀ w.embedding hSmooth
        (SheafOfModules.unit C.X.ringCatSheaf) (P w) (A w) = 0 := Measure.eq_zero_of_isEmpty _
    rw [hμ]
    simp

/-- **`ArakelovOmegaRelGreenContinuous` from the local form.** -/
theorem arakelovOmegaRelGreenContinuous_of_localForm
    (hL : ArakelovOmegaRelGreenFrameLocalForm C hregular hdim hSmooth P A hConnected omega_rel eOmega) :
    ArakelovOmegaRelGreenContinuous C hregular hdim hSmooth P A hConnected omega_rel eOmega := by
  intro w c y hy
  obtain ⟨W, hWo, hyW, -, -, -, H, R, -, -, hRc, -, hℓ⟩ := hL w c y hy
  set D := m5ceComplexDivisor C hregular hdim omega_rel w
  set G := complexFibreMultiplicativeGreen C₀ w.embedding hSmooth (P w) (A w) (hConnected w)
  refine ContinuousAt.continuousWithinAt ?_
  have hF : ContinuousAt (fun q => (∑ x ∈ D.support.erase y, (D x : ℝ) * Real.log (G x q)) +
      (D y : ℝ) * R q + (H.val q).re) y := by
    have hs : ContinuousAt (fun q => ∑ x ∈ D.support.erase y, (D x : ℝ) * Real.log (G x q)) y := by
      refine tendsto_finset_sum _ fun x hx => ?_
      have hxy : y ≠ x := fun h => (Finset.mem_erase.mp hx).1 h.symm
      exact continuousAt_const.mul ((complexFibreMultiplicativeGreen_continuous C₀ w.embedding
        hSmooth (P w) (A w) (hConnected w) x).continuousAt.log (complexFibreMultiplicativeGreen_pos
          C₀ w.embedding hSmooth (P w) (A w) (hConnected w) x y hxy).ne')
    exact (hs.add (continuousAt_const.mul hRc)).add
      (Complex.continuous_re.comp
        (complexFibreSmoothScalar_continuous C₀ w.embedding hSmooth H)).continuousAt
  refine hF.congr ?_
  filter_upwards [hWo.mem_nhds hyW] with q hq
  exact (hℓ q hq).symm

/-- **M5ce-close at `μ_Ar` from the local form** of the Green frame log-norms (the conditions of
`arakelovOmegaLogRatioConstant_muAr` other than the two Green Props). -/
theorem arakelovOmegaLogRatioConstant_muAr_of_localForm
    (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
    (hg : ∀ w : InfinitePlace K, 0 < complexFibreAnalyticGenus C₀ w.embedding hSmooth)
    (hBerg : ∀ w : InfinitePlace K, ArakelovGreenBergmanIdentity C w.embedding hSmooth (P w)
      (arakelovMuAr C w.embedding hSmooth hGI (hg w))
      (complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI))
    (hGaga : ∀ w : InfinitePlace K, ArakelovGagaH1UnitFinrank C w.embedding hSmooth)
    (hL : ArakelovOmegaRelGreenFrameLocalForm C hregular hdim hSmooth P (m5ceMuAr C hSmooth hGI hg)
      (m5ceConnected C hSmooth hGI) omega_rel eOmega) :
    ArakelovOmegaLogRatioConstant C hregular hdim hSmooth P (m5ceMuAr C hSmooth hGI hg)
      (m5ceConnected C hSmooth hGI) omega_rel eOmega
      (m5ceLogRatioMean C hregular hdim hSmooth P (m5ceMuAr C hSmooth hGI hg)
        (m5ceConnected C hSmooth hGI) omega_rel eOmega) :=
  arakelovOmegaLogRatioConstant_muAr C hregular hdim hSmooth P omega_rel eOmega hGI hg hBerg hGaga
    (arakelovOmegaRelGreenAdmissible_of_localForm hL fun w hne =>
      arakelovArakelovArea_real_univ C w.embedding hSmooth (P w)
        (complexFibreHolomorphicOneFormsBasePointFree_of_geomIrred C₀ w.embedding hSmooth hGI (hg w)))
    (arakelovOmegaRelGreenContinuous_of_localForm hL)

end ArithCoh.Faltings.RiemannRochConstruction
