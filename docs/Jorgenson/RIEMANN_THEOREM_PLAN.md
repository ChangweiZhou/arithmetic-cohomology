# Riemann's theorem for chain markings: formalization plan (Faltings item 1)

Date: 2026-10-31. Base: `jorgenson/branch` @ `c3cdb1bf1` plus the vendored Theta files (see
`FALTINGS_SUPPORT_SCOPE.md` §0). Faltings branch read at `origin/claude/gifted-allen-66nogn` @ `1ff6f9ec7`
(`THETA_PACKAGE_PLAN.md` §(b)4, T7, T8, T10, "T6 follow-up").

## 0. Targets (frozen, proved verbatim)

* `ArithCoh.Theta.NondegChainMarking.RiemannClassical m p₀` (`Theta/Surface/FaltingsThetaPic.lean`).
  It has three fields: `riemann_theorem` (Θ = W_{g−1} + c), `theta_stabilizer` and `jacobi_inversion`.
* `ArithCoh.Theta.NondegChainMarking.RiemannVanishingMult h` (`Theta/Surface/FaltingsThetaVanishing.lean`).

These are needed for every `m : NondegChainMarking (complexFibrePartitionHolAtlas C σ hSmooth P) κ`.
Such markings exist by `nonempty_nondegChainMarking_xSigma`.

**Scope flag (proved).** `RiemannClassical` is **false in genus 0**. See
`NondegChainMarking.not_riemannClassical_of_genus_eq_zero` in `Theta/Support/RiemannGoodSet.lean`. The reason:

* For empty `κ`, `θ ≡ 1`, so `Θ = ∅`.
* With natural subtraction, `Fin (genus S - 1) = Fin 0`, so `W_{g−1} + c = {c} = Jac`.

So the deliverable is `riemannClassical (hg : 0 < genus S)`. Faltings uses g ≥ 1 throughout.
`RiemannVanishingMult h` needs no extra hypothesis, since `h` itself forces `g ≥ 1`.

**Main design decision.** The plan is proved for an *arbitrary* compact, Hausdorff, preconnected `M`
with `S : FiniteHolAtlas M` and `m : NondegChainMarking S κ`. X_σ is then the instance
`S = complexFibrePartitionHolAtlas …`. This works because every input below exists on the abstract atlas:

* Stokes: `formWedge_dForm_eq_zero`, in `Surface/WedgeIntegral.lean`.
* The Bergman/(β) normalisation: `formInner_normalizedBasis`, in `Surface/HarmonicConstant.lean`.
* Lifts of AJ: `abelJacobi_chart_lift`, in `Surface/AbelJacobiCurvature.lean`.
* Quasi-periodicity of θ.

None of the X_σ frame-chart machinery is needed. That includes `complexFibreRR_residue_theorem` and
`complexFibreAnalyticRiemannRoch_of_genus_pos`.

## 1. Route, and why it needs no polygon, no Riemann–Roch and no Abel (⇐)

Notation:

* `f_e(p) = θ(AJ(p) − e)`, read on local lifts `L` of AJ (`IsAJLiftChain`).
* `U = {e : f_e ≢ 0}` (`goodSet`).
* `D_e`, the zero divisor of `f_e`.
* `ψ = 1 − Σ_q χ_q`, where the `χ_q` are chart bumps around the finitely many zeros.

1. **Multivaluedness without cuts.** Two lifts differ by a locally constant lattice vector `a + Ωb`, and
   `θ(z + a + Ωb) = c_b(z) θ(z)` with `c_b` holomorphic and non-vanishing. Zero sets and orders are
   therefore well defined (R1, done). The logarithmic derivative jumps by `−2πi⟨b,·⟩`. The real-analytic
   correction `2πi⟨Y⁻¹ Im L, ·⟩` (Y = Im Ω) jumps by `+2πi⟨b,·⟩`, because `Y⁻¹ Im(a + Ωb) = b`.
   So `G_k := ∂_k log θ(L − e) + 2πi (Y⁻¹ Im(L − e))_k` is a single-valued function on `M ∖ D_e` (R2, done).
   This is the only use of the marking loops, through (γ) (`loopPeriodVec_mem_periodLattice`). No loop
   is ever cut along, and no intersection number of two loops is used.
2. **Residues by cutoffs instead of contours.** On closed `M`, Stokes `∫_M d(ψG_k) ∧ ω = 0` replaces the
   boundary of the polygon. The singular part lives in the planar terms `∫ ∂̄χ_q · (…)`. These are
   evaluated by Cauchy–Pompeiu (`complexFibreRR_cauchyPompeiu`) and by planar Stokes against analytic
   functions (`integral_localDbar_test_mul_analytic_eq_zero`).
3. **Degree g.** `Σ ord = −2i Σ_k ∫_M ∂̄y_k ∧ ω_k`. Since `∂̄ Im L_l = (i/2) conj ω_l`, this equals
   `Σ_{kl} (Y⁻¹)_{kl} ⟨ω_k, ω_l⟩ = tr(Y⁻¹Y) = g`.
4. **Sum of zeros.** Moving `e`, the lift of `AJ(D_e)` is the planar cutoff integral
   `S_j(e) = −π⁻¹ Σ_q ∫ ∂̄χ_q L_j f_e'/f_e`. It is holomorphic in `e`, and the same Stokes computation
   gives `∂S_j/∂e_k = −2i ∫_M ∂̄y_k ∧ ω_j = δ_{jk}`. So `AJ(D_e) − [e]` is locally constant on `U`.
   `U` is connected (R1, done), hence `AJ(D_e) = [e] − κ₀`.
5. **Jacobi inversion.** `U` is dense (done) and the image of `M^g` is compact.
6. **Θ ⊆ W_{g−1} + κ₀.** This is Mumford's minimal-`s` argument. It needs (4), Jacobi inversion and the
   identity theorem on `M^n`, iterated from the one-variable identity theorem (done).
7. **W_{g−1} + κ₀ ⊆ Θ.**
   * Some `e ∈ U` has `D_e` reduced. Take `e` maximising the number of distinct zeros: near it the
     pattern is constant, and `d AJ(D_e) = I` forces `g` distinct points.
   * Near such `e`, `e ↦ D_e` is a continuous local inverse of `Ψ = ajSum`, and `Ψ` is a local
     biholomorphism (IFT). So the realised tuples contain an open set of `M^g`.
   * Each realised `E` gives `Σ_{i<g} AJ(E_i) + κ₀ ∈ Θ`, from `f_e(E_g) = 0` and the evenness of θ.
     The identity theorem on `M^{g−1}` then spreads this to every tuple.
8. **Trivial stabiliser.** Take `e ∈ U ∩ (U + t)` with `D_e` reduced. If `Θ + t = Θ`, then `D_{e−t}` has the
   same support of size `g`, hence `D_{e−t} = D_e` and `t = 0`.
9. **Vanishing with multiplicities.** This is (4) with `κ = riemannConstant h = κ₀`, by
   `riemannConstant_unique`.

Compared with `THETA_PACKAGE_PLAN.md` T8/T10:

* T8c (Abel ⇐ via Arakelov Green reciprocity / MBerg) is **not** needed.
* T9 (RR) is **not** needed.
* T8b (Abel ⇒) is not needed for the targets.

Steps 7–8 replace the "h⁰(D) = 1 for general D" input by the IFT plus the identity theorem on `M^n`.
jacobian-claude's `exists_meromorphic_of_oneChain` (the Abel ⇐ engine) and RR remain the fallback for
step 7 if the IFT route stalls. In that case: `h⁰(K − E) = 0` for general `E`, by
`complexFibreAnalyticRiemannRoch_of_genus_pos`; then `AJ(D_e) = AJ(E)` gives `D_e ~ E`, hence `D_e = E`.

## 2. Dependency DAG (files under `RequestProject/Theta/Support/`)

```
R1 RiemannLift ──┬─> R4 RiemannCluster ─┬─> R6 RiemannDegree ──> R7 RiemannZeroSum ─┬─> R8 RiemannJacobi
R1' RiemannGoodSet┘        ↑            │                          ↑                ├─> R9 RiemannThetaSubW (needs R9a)
R2 RiemannLogDeriv ────────┼────────────┴─> R5 RiemannStokes ──────┘                ├─> R10 RiemannWSubTheta (R9a, IFT)
R3 RiemannPlanarResidue ───┘                                                        ├─> R11 RiemannStabilizer (R10)
R9a RiemannIdentityProduct (from R1) ───────────────────────────────────────────────┴─> R12 RiemannAssembly (+ X_σ)
```

### R1 `RiemannLift.lean`: done (this session)

Every item here is proved, and the audit shows the standard axioms only.

| Lean name | statement (abridged) | uses |
|---|---|---|
| `eventually_eq_zero_of_tendsto_periodLattice` | lattice-valued `f → 0` ⇒ eventually `f = 0` | `periodLattice_discreteTopology` |
| `riemannTheta_add_periodLattice_fun` | `∃ c, Differentiable c ∧ (∀z, c z ≠ 0) ∧ θ(z+v) = c z θ z` | `riemannTheta_add_lattice` |
| `exists_isAJLiftChain_ball`, `exists_isAJLiftChain_at` | lifts with `L' = (ω_j)` on chart discs | `abelJacobi_chart_lift` |
| `IsAJLiftChain.eventually_sub_eq` | `∀ᶠ w in 𝓝 z, L₁ w − L₂ w = L₁ z − L₂ z` | the above |
| `IsAJLiftChain.analyticOrderAt_eq` | the order of `θ(L(·) − e)` does not depend on the lift | `analyticOrderAt_mul` |
| `thetaPullbackOrderChain_eq` | `thetaPullbackOrderChain = analyticOrderAt` on any lift (chosen chart) | — |
| `thetaPullbackOrderChain_eq_of_chart` | the same on any lift in **any** chart containing `p` | `transition_deriv_ne_zero`, `analyticOrderAt_comp_of_deriv_ne_zero` |
| `thetaPullbackOrderChain_eq_zero_iff` | order `0` ⇔ `AJ p − [e] ∉ Θ` | `mk_mem_thetaDivisor_iff` |
| `continuous_abelJacobi` | AJ is continuous | lifts |
| `thetaZeros`, `thetaZeros_isClosed` | `{p ∣ AJ p − [e] ∈ Θ}`, closed | `thetaDivisor_isClosed` |
| `thetaPullbackOrderChain_eq_top_iff` | order `⊤` ⇔ eventually in `thetaZeros` | charts |
| `eventually_not_mem_thetaZeros` | finite order ⇒ isolated zero | isolated zeros (Mathlib) |
| `thetaPullbackOrderChain_ne_top` | **identity theorem on M**: `f_e ≢ 0` ⇒ all orders finite | clopen argument |
| `finite_thetaZeros` | `f_e ≢ 0` ⇒ zero set finite | `IsCompact.finite` |

### R1′ `RiemannGoodSet.lean`: done

| Lean name | statement |
|---|---|
| `countable_riemannTheta_line_zeros` | the zeros of `t ↦ θ(z + t v)` are countable if `θ z ≠ 0` |
| `dense_riemannTheta_ne_zero` | `Dense {z ∣ θ z ≠ 0}` |
| `isPreconnected_riemannTheta_ne_zero` | `IsPreconnected {z ∣ θ z ≠ 0}` (`Set.Countable.isPathConnected_compl_of_one_lt_rank`) |
| `goodSet m p₀ := {e ∣ ∃ p, AJ p − [e] ∉ Θ}` | — |
| `isOpen_goodSet`, `dense_goodSet`, `isPreconnected_goodSet` | — |
| `not_riemannClassical_of_genus_eq_zero` | `genus S = 0 → ¬ m.RiemannClassical p₀` |

### R2 `RiemannLogDeriv.lean`: done (the Jac-level part)

| Lean name | statement |
|---|---|
| `thetaFactor Ω b z`, `hasFDerivAt_thetaFactor` | `exp(−πi bᵀΩb − 2πi bᵀz)` and its derivative |
| `fderiv_riemannTheta_add_lattice` | `Dθ(z+a+Ωb)u = c_b(z)(Dθ(z)u − 2πi θ(z)⟨b,u⟩)` |
| `thetaLogDeriv_add_lattice` | `∂_u log θ` jumps by `−2πi⟨b,u⟩` |
| `imMat_inv_mulVec_imVec_lattice` | `Y⁻¹ Im(a+Ωb) = b` |
| `thetaLogDerivCorr`, `thetaLogDerivCorr_add_periodLattice` | the corrected log-derivative is periodic |

**Still to do in R2 (surface part), about 0.5–1k lines:**

```lean
/-- `G_u(p) = thetaLogDerivCorr Ω (ℓ − e) u` for any lift `ℓ` of `AJ p` (well defined off the zeros). -/
def NondegChainMarking.corrLogDeriv (m) (p₀) (e u : κ → ℂ) (p : M) : ℂ
theorem corrLogDeriv_eq_of_lift (h : m.IsAJLiftChain p₀ i U L) (hz : z ∈ U) (hθ : θ(L z − e) ≠ 0) :
  m.corrLogDeriv p₀ e u ((S.chart i).symm z) = thetaLogDerivCorr m.periodMatrix (L z − e) u
theorem corrLogDeriv_chart (h) (hz) (hθ) :  -- the decomposition used by R5/R6
  thetaLogDerivCorr Ω (L z − e) (ω z) = deriv (fun w => θ(L w − e)) z / θ(L z − e) + 2πi·thetaImCorr Ω (L z − e) (ω z)
theorem localDbar_thetaImCorr (h) (hz) :  -- ∂̄ y = (i/2) Y⁻¹ conj ω
  localDbar (fun w => thetaImCorr Ω (L w − e) u) z = (I/2) * ∑ k, ((Y⁻¹ *ᵥ conj ω(z)) k) * u k
```

Uses: `thetaLogDerivCorr_add_periodLattice`, `IsAJLiftChain.sub_mem_periodLattice`, the chain rule (`L' = ω`).

### R3 `RiemannPlanarResidue.lean`: planar cutoff residue calculus, 1–2k lines, medium

```lean
/-- Argument principle with weight, cutoff form. -/
theorem integral_localDbar_mul_logDeriv {χ : 𝓓(Ω₀, ℂ)} {P : Finset ℂ} (hχ1 : ∀ a ∈ P, ∀ᶠ z in 𝓝 a, χ z = 1)
    {f h : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω₀) (hh : AnalyticOnNhd ℂ h Ω₀)
    (hzero : ∀ z ∈ tsupport χ, f z = 0 → z ∈ P) (hfin : ∀ a ∈ P, analyticOrderAt f a ≠ ⊤) :
    ∫ z, localDbar χ z * (h z * deriv f z / f z) = -π * ∑ a ∈ P, (analyticOrderNatAt f a : ℂ) * h a
theorem integral_localDbar_mul_deriv_eq_zero  -- ∫ ∂̄χ · H' = 0 for H analytic on supp ∂̄χ
theorem integral_localDbar_mul_smooth  -- ∫ ∂̄χ · s = −∫ χ ∂̄s for C¹ s on a nbhd of tsupport χ
```

Proof: subtract `Σ_a n_a h(a)/(z − a)`. The difference is analytic on `Ω₀` (removable singularity), so
`integral_localDbar_test_mul_analytic_eq_zero` applies. Then apply `complexFibreRR_cauchyPompeiu` at each `a`.

Uses: `Archimedean/ChartHolomorphicTestStokes.lean`, `Archimedean/ComplexFibreAnalyticRRLocal.lean` (planar
statements, importable as `module`s), Mathlib `analyticOrderAt` and the `dslope` removable singularities.

### R4 `RiemannCluster.lean`: zeros near `e₀ ∈ U`, Hurwitz-type continuity, 1.5–3k lines, medium–high

Data for `e₀ ∈ goodSet`:

* the finite zero set `Z(e₀)`;
* chart discs `B(z_q, R_q)`, pairwise disjoint in `M`;
* bumps `χ_q`, equal to 1 on `B(z_q, R_q/2)`;
* lifts `L_q` on `B(z_q, R_q)`.

```lean
structure ZeroCharts (m) (p₀) (e₀ : κ → ℂ) where ...       -- the data above, chosen
theorem eventually_zeros_subset (e₀ ∈ goodSet) : ∀ᶠ e in 𝓝 e₀,
    thetaZeros m p₀ e ⊆ ⋃ q, (S.chart (i q)).symm '' ball (z q) (R q / 2)   -- tube lemma
def localCount (Z : ZeroCharts …) (q) (e) : ℂ := -π⁻¹ * ∫ z, localDbar (χ q) z * deriv (f_e) z / f_e z
theorem localCount_eq (…) : localCount Z q e = Σ_{p ∈ zeros in disc q} thetaPullbackOrderChain …   (R3)
theorem continuousAt_localCount, eventually_localCount_eq   -- integer-valued + continuous ⇒ constant
def localSum (Z) (q) (h : ℂ → κ → ℂ) (e) := -π⁻¹ * ∫ ∂̄χ_q · h · f_e'/f_e
theorem hasFDerivAt_localSum  -- differentiation under ∫ (`hasFDerivAt_integral_of_dominated_of_fderiv_le`;
                              -- the integrand is supported in the compact annulus where f_e ≠ 0)
theorem deriv_localSum_eq     -- ∂_{e_k} localSum (L_j) = π⁻¹ ∫ ∂̄χ_q ω_j · (−∂_k log θ)(L − e) (R3, `_deriv_eq_zero`)
```

### R5 `RiemannStokes.lean`: complex Stokes on the abstract atlas, 1.5–3k lines, medium

```lean
/-- `∫_M ∂̄F ∧ ω` (complex, through a smooth chart partition), dA-normalised. -/
def dbarWedge (P : SmoothChartPartition S) (F : M → ℂ) (ω : holForms S) : ℂ :=
  ∑ i, ∫ z in (S.chart i).target, ρ_i(φᵢ⁻¹ z) * localDbar (F ∘ φᵢ⁻¹) z * ω.1 i z
theorem dbarWedge_eq_zero (hF : ChartSmooth S (re ∘ F)) (hF' : ChartSmooth S (im ∘ F)) : dbarWedge P F ω = 0
theorem sum_cutoff_eq (Z : ZeroCharts …) (G : M → ℂ) (smooth off zeros) (ω) :
  Σ_q ∫ localDbar (χ q) z * G(φ_q⁻¹ z) * ω_{i q}(z) = dbarWedge P (ψ·G) ω  (rearranged: = ∫_M ψ ∂̄G ∧ ω)
```

Proof: `F = u + iv`, `ω = α + iβ`. Then `dF ∧ ω` splits into four real wedges, each 0 by
`formWedge_dForm_eq_zero`, with `α = realPartForm ω` and `β = realPartForm (−I • ω)` (closed). The pointwise
identity is `cw (dF) (reMulCLM a) …`. The `ChartSmooth` of transported bumps comes from `chartExt_spec`.

Uses: `Surface/Stokes.lean`, `Surface/WedgeIntegral.lean`, `Surface/DolbeaultReduction.lean`.

### R6 `RiemannDegree.lean`: `Σ ord = g`, 1–2k lines, medium

```lean
theorem sum_thetaPullbackOrderChain_eq_genus (e) (he : e ∈ m.goodSet p₀) :
  ∑ p ∈ (finite_thetaZeros e he).toFinset, m.thetaPullbackOrderChain p₀ e p = (genus S : ℕ∞)
def zeroDivisor (e) (he) : Fin (genus S) → M      -- enumeration with multiplicity (Multiset.toList, length g)
theorem card_zeroDivisor_eq_order : ∀ p, ((univ.filter fun j => zeroDivisor e he j = p).card : ℕ∞) = order p
```

Proof:

* Apply R3 with `h = 1` in each disc.
* By R2, `f'/f = Σ_k G_k ω_k − 2πi Σ_k y_k ω_k`.
* Use R5 for `G_k` and the planar `integral_localDbar_mul_smooth` for `y_k ω_k`.
* With `localDbar_thetaImCorr` this gives `Σ ord = Σ_{kl} (Y⁻¹)_{kl} formInner ω_k ω_l`.
* `formInner_normalizedBasis` makes that `tr (Y⁻¹ Y) = g` (`Matrix.nonsing_inv_mul`). This is the constant
  check done in §1(3).
* This also discharges the Faltings-side `ThetaPullbackDegree`, the chain version of
  `Surface/ResearchProps.lean`.

### R7 `RiemannZeroSum.lean`: `AJ(D_e) = [e] − κ₀`, 1.5–3k lines, high (the core)

```lean
theorem hasFDerivAt_zeroSumLift : near e₀ ∈ U, a holomorphic lift S(e) of ajSum (zeroDivisor e) with DS = id
theorem eventually_ajSum_zeroDivisor_sub_const (e₀ ∈ U) : ∀ᶠ e in 𝓝 e₀, ajSum (zeroDivisor e) − [e] = ajSum (zeroDivisor e₀) − [e₀]
def riemannConst₀ (m) (p₀) : Jac := ajSum (zeroDivisor e₁) − [e₁]   -- any e₁ ∈ U (e.g. from dense_goodSet)
theorem ajSum_zeroDivisor (he : e ∈ U) : m.ajSum p₀ (zeroDivisor e he) = Jac.mk _ e − riemannConst₀ m p₀
```

Uses:

* R4 (`deriv_localSum_eq`, summed over clusters);
* R5 with `G = G_k` and `ω = ω_j`, plus `localDbar_thetaImCorr`;
* `formInner_normalizedBasis`, which gives `δ_jk`;
* `isPreconnected_goodSet` (locally constant ⇒ constant: `IsPreconnected.constant`-type on the open set).

Hardest analytic points: R4's differentiation under the integral, and the bookkeeping that the cluster
lifts `L_q` sum to a lift of `ajSum`.

### R8 `RiemannJacobi.lean`: Jacobi inversion, about 0.3k lines, low

```lean
theorem jacobi_inversion (hg) : ∀ x : Jac, ∃ P : Fin (genus S) → M, m.ajSum p₀ P = x
```

The image `range (ajSum)` is compact (by `continuous_abelJacobi`) and contains `Jac.mk '' U − κ₀`.
That set is dense, since `dense_goodSet` and `Jac.mk` is surjective, continuous and open.

### R9a `RiemannIdentityProduct.lean`: identity theorem on `M^n`, 1–2k lines, medium

```lean
theorem infinite_of_isOpen_nonempty : IsOpen V → V.Nonempty → V.Infinite       -- charts to ℂ
theorem eq_univ_of_interior_thetaZeros_nonempty : (interior (thetaZeros m p₀ e)).Nonempty → thetaZeros m p₀ e = univ
theorem thetaProduct_zero_of_interior (ε : Fin n → ℤˣ) (e) :
  (interior {P : Fin n → M | Σ ε_i AJ(P_i) − [e] ∈ Θ}).Nonempty → ∀ P, Σ ε_i AJ(P_i) − [e] ∈ Θ
```

The proof is an induction on `n`, one variable at a time, on box neighbourhoods (`Set.pi`). `ε_i = −1` is
reduced to `+1` by `thetaDivisor_neg`.

### R9 `RiemannThetaSubW.lean`: `Θ ⊆ W_{g−1} + κ₀`, 1–2k lines, medium

This is Mumford's minimal-`s` argument (§1(6)):

* Let `s` be minimal with `G_s(x,y) = θ(Σ_{i≤s}AJ x_i − Σ_{i≤s} AJ y_i − e) ≢ 0`; `s ≤ g` by R8.
* Good `(x, y)` are dense in `M^{2s}`, by R9a.
* For good `(x, y)`, `e′ := e + Σ_{i≤s}AJ y_i − Σ_{i<s} AJ x_i ∈ U` and `y_s ∈ D_{e′}`.
* Hence `e ∈ W_{g−1} + κ₀ + Σ_{i<s}(AJ x_i − AJ y_i)`. Let `y_{<s} → x_{<s}`; `W_{g−1}` is compact.

### R10 `RiemannWSubTheta.lean`: `W_{g−1} + κ₀ ⊆ Θ`, 2–4k lines, **high**

```lean
theorem exists_reduced (hg) : ∃ e ∈ U, Function.Injective (zeroDivisor e he)
theorem isOpen_realised : ∃ O : Set (Fin g → M), IsOpen O ∧ O.Nonempty ∧ ∀ E ∈ O, ∃ e he, zeroDivisor e he = E
theorem W_add_subset_theta : ∀ P : Fin (g−1) → M, m.ajSum p₀ P + κ₀ ∈ Θ
```

For `exists_reduced`, take `e` maximising the number of distinct zeros. Near it each cluster is a single
point `z_q(e) = localSum(z)/n_q`, which is holomorphic by R4. Then `D(ajSum) = Σ_q n_q ω(z_q) ⊗ dz_q`
has rank ≤ #clusters. Since it equals `I_g`, there are `g` clusters.

`isOpen_realised` uses:

* continuity of `e ↦ D_e` (R4);
* the local injectivity of `Ψ = ajSum` in lifted chart coordinates. Mathlib's IFT
  `HasStrictFDerivAt.toOpenPartialHomeomorph` applies because the derivative `(ω_j(P_k))` is invertible,
  as `DΨ ∘ DΦ = I`.

`W_add_subset_theta`: each `E ∈ O` gives `ajSum (E ∘ castSucc) + κ₀ ∈ Θ`, by evenness and `f_e(E_last) = 0`.
Then R9a on `M^{g−1}` spreads this to every tuple (`g = 1` is direct).

### R11 `RiemannStabilizer.lean`: about 0.3–0.6k lines, low

```lean
theorem theta_stabilizer : ∀ t, (∀ x, x ∈ Θ ↔ x + t ∈ Θ) → t = 0
```

Pick a reduced `e` in the open set of R10 with `e − t̃ ∈ U` (`dense_goodSet`). The zero sets of `f_e` and
`f_{e−t̃}` coincide, so both divisors are reduced on the same `g` points (R6), and R7 gives `t = 0`.

### R12 `RiemannAssembly.lean`: about 0.3k lines

```lean
theorem NondegChainMarking.riemannClassical (m : NondegChainMarking S κ) (p₀ : M) (hg : 0 < genus S) :
    m.RiemannClassical p₀
theorem NondegChainMarking.riemannVanishingMult (m) (p₀) (h : m.RiemannClassical p₀) :
    RiemannVanishingMult h        -- κ = riemannConstant h = riemannConst₀ by riemannConstant_unique
theorem xSigma_riemannClassical [Nonempty (ComplexRationalPoint C σ)] (hConnected) {κ} [Fintype κ] [DecidableEq κ]
    (m : NondegChainMarking (complexFibrePartitionHolAtlas C σ hSmooth P) κ) (p₀)
    (hg : 0 < genus (complexFibrePartitionHolAtlas C σ hSmooth P)) : m.RiemannClassical p₀
theorem xSigma_riemannVanishingMult … (h : m.RiemannClassical p₀) : RiemannVanishingMult h
```

On X_σ the instances come from the local ones of `FaltingsThetaPic.lean` (`complexRationalPoint_compactSpace`,
`_t2Space`) and `hConnected`.

## 3. Size and risk

| layer | lines | risk | status |
|---|---|---|---|
| R1, R1′ | 0.6k | — | **done** |
| R2 | 0.2k + 0.5–1k | low | **done** |
| R3 | 1–2k | medium | **done** (0.35k) |
| R4 | 1.5–3k | medium–high | **done** (0.4k, `RiemannParamInt`, plus the tube lemma) |
| R5 | 1.5–3k | medium | **done** (0.45k) |
| R6 | 1–2k | medium | **done** (1.3k) |
| R7 | 1.5–3k | high | **done** (1.3k) |
| R8 | 0.3k | low | **done** (0.03k) |
| R9a, R9 | 2–4k | medium | **done** (0.3k) |
| R10 | 2–4k | high | **done** (0.7k, with R10a) |
| R11, R12 | 0.6–1k | low | **done** (0.2k) |
| **total** | **13–27k** | | |

**Hardest analytic steps:**

* R4: parameter-dependent cutoff integrals, the dominated differentiation and the Hurwitz-type constancy.
* R7: the bookkeeping of cluster lifts.
* R10: reducedness of a generic `D_e` and the IFT step.
* R5: four-wedge Stokes on the partition atlas, and the `ChartSmooth` of `ψ·G` (`G` is real-analytic only
  off the zeros; `ψ` kills them).

**Not available, and avoided:**

* cutting X_σ along chart loops, a polygon or a dissection: replaced by (R2) + (R5);
* singular homology and intersection numbers;
* Sym^g as a manifold and invariance of domain: replaced by the IFT on `M^g` and the identity theorem;
* Sard: replaced by the max-distinct-points argument;
* RR and Abel (⇐): not needed.

## 4. Next steps (in order)

1. R2 surface part (`corrLogDeriv`, `localDbar_thetaImCorr`) and R3 (planar residues). Both are
   self-contained and can be checked with `lake env lean`.
2. R5 (complex Stokes) and R6 (degree g). R6 is the first milestone the Faltings side can use (`ThetaPullbackDegree`).
3. R4 and R7 (sum of zeros), then R8 (Jacobi inversion: field 3).
4. R9a, R9, R10 (field 1), R11 (field 2), R12 (assembly and the X_σ corollaries).

## 5. Progress (phase 2, 2026-10-31)

**R2, R3 and R5 are done. R6 is done: `Σ ord = g` is proved, and `zeroDivisor` is built.**
All of it holds on the abstract atlas. There is no `sorry` and no `axiom`. The audit
`AxRiemann2.lean` covers 124 new declarations and shows the standard three axioms only.
`AxRiemann1.lean` (58 declarations) was re-run after the rename below and is still clean.

| layer | file(s) | main results |
|---|---|---|
| R2 (regularity) | `RiemannThetaDeriv.lean` | weighted theta series `thetaW` and `hasFDerivAt_thetaW`; `fderiv_riemannTheta_apply`; `differentiable_fderiv_riemannTheta_apply` (z ↦ Dθ(z)u is holomorphic; this avoids Hartogs); `localDbar_ofReal_im`; **`localDbar_thetaImCorr`** |
| R3 | `RiemannPlanarResidue.lean`, `RiemannPlanarParts.lean` | `exists_analyticOnNhd_update` (removable singularities at finitely many points); `integral_localDbar_mul_inv_sub`; **`integral_localDbar_mul_logDeriv`** (argument principle with weight, cutoff form); `localDbar_mul`; **`integral_localDbar_mul_smooth`** (integration by parts) |
| R5 | `RiemannStokes.lean`, `RiemannLocalize.lean`, `RiemannBump.lean` | **`sum_integral_dbar_mul_holForm_eq_zero`** (complex Stokes ∫_M ∂̄F∧ω = 0, from `formWedge_dForm_eq_zero`); `localDbar_comp_holo`; **`sum_partition_integral_eq_chart`** (localisation of 2-forms); `chartPull`, `chartSmooth_chartPull` |
| R6 | `RiemannDegreeAux.lean` | `corrDensity` (∂̄G_k∧ω_k), its cocycle and continuity; **`sum_corrDensity_eq`** (= −πg, via `formInner_normalizedBasis`); `contDiffAt_thetaLogDerivCorr_comp` |
| R6 | `RiemannZeroDisc.lean` | `ZeroDisc`, **`exists_zeroDiscs`** (pairwise disjoint chart discs with lifts and isolated zeros); bumps `bumpM` |
| R6 | `RiemannDegreeLocal.lean`, `RiemannDegree.lean` | ∂̄ calculus; `contDiffAt_G_comp`, `localDbar_G_comp`; `psi`, `Fk`, `chartSmooth_re_F`/`_im_F`; **`localDbar_F_mul`** (pointwise ∂̄F_k ω_k = ∂̄G_k∧ω_k − Σ_q cutDensity_q); `cutDensity_cocycle`, `continuousOn_cutDensity`, `sum_integral_cutDensity` |
| R6 | `RiemannDegreeChart.lean` | **`sum_integral_cutDensity_chart`** (= −π ord_q); **`sum_thetaPullbackOrderChain_eq_genus`**: `e ∈ goodSet → Σ_{q ∈ Z} thetaPullbackOrderChain p₀ e q = genus S`; `zeroMultiset`, **`zeroDivisor e he : Fin (genus S) → M`**, **`card_zeroDivisor_eq`** (each point occurs with its order: the multiplicity clause of `RiemannVanishingMult`) |

**Rename.** In `RiemannLogDeriv.lean`, `thetaFactor` became `thetaAutFactor`, with `_ne_zero` and
`hasFDerivAt_` renamed to match. The reason: another worker's untracked `Theta/Support/ThetaModularCharacterization.lean`
declares `ArithCoh.Theta.thetaFactor`. Also `setIntegral_density_change_complex` became
`setIntegral_density_change_cplx`, because the vendored `Surface/ChordPairing.lean` already declares that name.

**Deliverable form (from the Faltings session).** R12 must state, on X_σ with `0 < genus`:

* for **every** `NondegChainMarking m` and **every** base point `p₀`: `m.RiemannClassical p₀`;
* for **every** proof `h : m.RiemannClassical p₀`: `RiemannVanishingMult h`.

This is how the R12 signatures above are written. `riemannConstant h` is then identified with `κ₀` by
`riemannConstant_unique`, so the vanishing statement does not depend on which `h` is given.

**Next (R4/R7).** The R6 machinery carries over directly.

* The derivative `∂_{e_k} AJ(D_e)` is the same cutoff/Stokes computation with `ω_j` in place of
  `ω_k`. That is, `cutDensity` and `corrDensity` with mixed indices; `sum_corrDensity_eq` becomes
  `Σ_l (Y⁻¹)_{kl} Y_{jl} = δ_{jk}`.
* It also needs the parameter-dependent local sums `−π⁻¹ ∫ ∂̄χ_q h f_e′/f_e`. These require three things:
  * that they are holomorphic in `e`, by differentiation under the integral, since the integrand is
    supported on the fixed annulus where `f_e ≠ 0`;
  * the tube-lemma statement that, for `e` near `e₀`, the zeros stay in the discs where `χ_q = 1`;
  * integration by parts for `∫ ∂̄χ · H′`.
* Then `isPreconnected_goodSet` gives `AJ(D_e) = [e] − κ₀`, and R8 (Jacobi inversion) follows from
  `dense_goodSet` and compactness.

## 6. Progress (phase 3, 2026-10-31): **Riemann's theorem is proved**

**All layers R4–R12 are done**, in 2.85k lines across eight new files. The targets are proved verbatim, on the abstract atlas and on X_σ, in
the final form required by the Faltings session. There is no `sorry` and no `axiom`. The audit
`AxRiemann3.lean` covers every declaration of the eight new modules (fully qualified `#print axioms`)
and shows `[propext, Classical.choice, Quot.sound]` only.

### Final statements (`RiemannAssembly.lean`)

```lean
-- any compact, Hausdorff, preconnected M with S : FiniteHolAtlas M
theorem NondegChainMarking.riemannClassical (m : NondegChainMarking S κ) (p₀ : M)
    (hg : 0 < genus S) : m.RiemannClassical p₀
theorem NondegChainMarking.genus_pos_of_riemannClassical (h : m.RiemannClassical p₀) : 0 < genus S
theorem NondegChainMarking.riemannConstant_eq_riemannConst₀ (h : m.RiemannClassical p₀) :
    riemannConstant h = m.riemannConst₀ p₀
theorem NondegChainMarking.riemannVanishingMult (h : m.RiemannClassical p₀) : RiemannVanishingMult h
-- X_σ (local instances as in FaltingsThetaPic.lean)
theorem xSigma_riemannClassical [hConnected : PreconnectedSpace (ComplexRationalPoint C σ)]
    {κ : Type w} [Fintype κ] [DecidableEq κ]
    (m : NondegChainMarking (complexFibrePartitionHolAtlas C σ hSmooth P) κ)
    (p₀ : ComplexRationalPoint C σ)
    (hg : 0 < genus (complexFibrePartitionHolAtlas C σ hSmooth P)) : m.RiemannClassical p₀
theorem xSigma_riemannVanishingMult [hConnected : PreconnectedSpace (ComplexRationalPoint C σ)]
    {κ : Type w} [Fintype κ] [DecidableEq κ] {m} {p₀} (h : m.RiemannClassical p₀) :
    NondegChainMarking.RiemannVanishingMult h
```

### Files and main results

| layer | file | main results |
|---|---|---|
| R7 (abstract), R8 | `RiemannZeroSumConst.lean` | `zeroSumDefect`, `HasZeroSumLift` (holomorphic local lift of `e ↦ AJ(D_e)` with `DT(e₀) = id`), `HasZeroSumLift.hasFDerivAt_of_mem` (two lifts differ by a locally constant lattice vector), **`exists_ajSum_zeroDivisor_eq`** (lifts everywhere ⇒ `AJ(D_e) = [e] − κ₀`, via `isPreconnected_goodSet`), `continuous_ajSum`, **`jacobi_inversion_of_ajSum_zeroDivisor`** (dense `U` + compact image) |
| R7 (Stokes) | `RiemannZeroSumMix.lean` | `corrDensityMix`, **`sum_corrDensityMix_eq`** (`∫_M ∂̄G_k∧ω_j = −π δ_{jk}`), `cutDensityMix`, `localDbar_F_mul_mix`, `sum_integral_cutDensityMix`, `integral_cutDensityMix_chart`, **`sum_integral_localDbar_logDeriv_mix`** (`Σ_q ∫ ∂̄χ_q ω_j ∂_k log θ(L_q − e) = −π δ_{jk}`) |
| R4 (planar) | `RiemannParamInt.lean` | `continuous_smul_of_continuousAt_tsupport`, **`hasFDerivAt_integral_mul_comp_sub`** (differentiation under a cutoff integral), `localDel`, **`integral_localDbar_mul_deriv_eq_zero`** (`∫ ∂̄χ F′ = 0`, via `∂̄χ∂F = ∂(F∂̄χ) − ∂̄(F∂χ)`), `fderiv_thetaW_apply`, **`contDiff_thetaW`**/`contDiff_riemannTheta` (θ is `C^∞`, no Hartogs), **`fderiv_fderiv_riemannTheta_symm`**, **`fderiv_thetaLogDeriv_symm`** |
| R4, R7 | `RiemannZeroSumLift.lean` | `ZeroDisc.inner`, **`eventually_thetaZeros_subset`** (tube lemma), `mem_ball_half_of_theta_eq_zero`, `tubeSet`, `zerosIn`, `integral_localDbar_L_logDeriv` (argument principle per disc), `ajSum_zeroDivisor_eq_sum`, `zeroSumFin`, **`mk_zeroSumFin`** (bookkeeping), `zeroSumT` (integral form), `zeroSumT_eq`, `mk_zeroSumT`, `hasFDerivAt_integral_gW`, `differentiableAt_zeroSumT`, `ZeroDisc.sum_integral_gW_fderiv`, **`hasFDerivAt_zeroSumT`** (`DT(e₀) = id`), **`hasZeroSumLift`**, `riemannConst₀`, **`ajSum_zeroDivisor`** (`AJ(D_e) = [e] − κ₀`), **`jacobi_inversion`** |
| R10a, R11 | `RiemannReduced.lean` | `locSum` (weighted local sums), `locSum_eq`, `hasFDerivAt_locSum`, `card_thetaZeros_eq_sum`, `cntIn`, **`eventually_cntIn_eq`** (Hurwitz), `nZeros`, **`exists_reduced`** (max-distinct-zeros + rank argument `id = Σ_q n_q ω(c_q) ⊗ Da_q`), **`theta_stabilizer`** |
| R9a, R9 | `RiemannThetaSubW.lean` | `infinite_of_isOpen_nonempty`, `forall_abelJacobi_add_mem_of_isOpen`, `sgnJ`, `sgnSum`, **`forall_sgnSum_mem_of_box`** (identity theorem on `M^ι`), `dense_sgnSum_not_mem`, `exists_ajSum_eq_add`, **`theta_subset_W`** (Mumford's minimal-`s` argument) |
| R10 | `RiemannWSubTheta.lean` | `zerosIn_eq_singleton`, **`exists_box`** (local inverse of `Ψ(z) = Σ_q L_q(z_q)` near a reduced `e`, via `ContDiffAt.toOpenPartialHomeomorph`), **`W_subset_theta`**, **`riemann_theorem_const`** (`Θ = W_{g−1} + κ₀`) |
| R12 | `RiemannAssembly.lean` | the final statements above |

### Deviations from the plan (simplifications)

* **R7.** The derivative `DT = id` is computed only at the *centre* `e₀` of the discs, where the R6 discs
  apply verbatim. At other points of the tube, `DT = id` follows because two local lifts differ by a
  locally constant lattice vector (`HasZeroSumLift.hasFDerivAt_of_mem`). So no off-centre Stokes is needed.
* **R4.** `∂_e (f′/f) = −∂_z (∂_k θ/θ)(L − e)` uses `second_derivative_symmetric`. That only needs `Dθ` to be
  differentiable, which follows from `θ ∈ C^∞` (`contDiff_thetaW`, by induction through weighted theta series).
* **R10/R11.** `exists_reduced` reuses the R7 machinery with general weights (`locSum`). The trivial
  stabiliser then needs only a reduced divisor, together with R6 and R7.
* **R9a** is proved for an arbitrary finite index type with signs. R9 uses `ι = Fin s ⊕ Fin s`; R10 uses
  `ι = {q : Z // q ≠ q₀}`.

### Next steps

* None for the frozen targets. Optional cleanups: deduplicate `card_thetaZeros_eq_sum` against the
  bookkeeping in `mk_zeroSumFin`, and express `zeroSumT` through `locSum`.
* The Faltings side can now discharge every `RiemannClassical`/`RiemannVanishingMult` hypothesis on X_σ
  with `xSigma_riemannClassical` and `xSigma_riemannVanishingMult` (needs `0 < genus`).
