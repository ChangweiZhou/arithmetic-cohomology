# Design spike: how to discharge C4 (and maybe C3), cusp route vs gluing route (2026-10-31)

This was a read-only spike. No repo files were edited and nothing was built. One scratch `lake env lean` run checked Mathlib names: `IsCoercive.continuousLinearEquivOfBilin` exists but is **real** Lax–Milgram only; `fourierBasis` exists; `Real.coth` does not.

**Sources read:**
- the paper, pp. 19–31;
- `ROADMAP.md` (adopted plan, the gluing paragraph, and "Action before D4");
- `ROADMAP_REVIEW.md` (M2, M3, M4);
- `FEASIBILITY_CITED_INPUTS.md`, `S_CUSP_SPIKE.md`, `WENTWORTH_BRANCH_STATUS_2026-10-31.md`;
- `ForwardJorgensonCitedInputs.lean`.

**Lean code inspected:**
- `ModelHeat/Spin*` (`SpinProfile`, `SpinCollarLimit`);
- `Surface/SpinPolyakov*.lean`, `AtlasScalarPolyakov`, `AtlasPlumbingPolyakov`;
- `Degeneration/PlumbingFiniteAtlas`, `PlumbingNeckMetric`, `PlumbingGraft`;
- the AtlasPort file list, `HeatTwoTermZetaDerivative`;
- the `Archimedean/Wentworth*` files that are present on this branch.

---

## 0. Verdict

**Recommend the gluing route (B), in a specific "relative / double-difference" form.**

In this form the route never needs:
- Dirichlet ζ-determinants or the ζ-determinant of a Dirichlet-to-Neumann (DtN) map;
- the absolute BFK constant;
- boundary heat asymptotics;
- Polyakov–Alvarez with boundary terms;
- any uniform-in-ℓ heat-kernel estimate.

The degeneration enters only through explicit Fourier formulas on an exactly flat Neveu–Schwarz (NS) cylinder.

| | (A) Cusp route | (B) Gluing route, relative form |
|---|---|---|
| C4 size | 30–50k lines, 9–14 person-months | 20–30k lines, 6–9 person-months |
| Research-level risk | Yes: Thm 4.3/(4.18) at large t, the parametrix identification, r-independence for S | None found. Engineering risk: transport of pieces between surfaces, and a minimal trace-class library |
| Gives C3? | No. O on cusps needs continuous spectrum and Eisenstein series (the JoLu route, XXL) | Yes, for about +3–5k lines (1–1.5 person-months): zero-mode bookkeeping at λ→0 |
| Reuses existing work | `ModelHeat/Spin*`, UniformHeat, Degeneration spin collar | Spin and scalar Polyakov (exist), AtlasPort heat/ζ, Degeneration plumbing charts, Mathlib Lax–Milgram and `fourierBasis` |
| Shared with Wentworth | Little | Dirichlet problems as forms, Poisson/DtN/Krein formula, circle-Fourier DtN models, nuclear operators. Not the absolute BFK, Polyakov–Alvarez with boundary, or the disk determinant |

---

## 1. Corrections to the ROADMAP's gluing paragraph (checked here)

1. **The DtN map is conformally invariant for the scalar Laplacian only, not for S.**
   - Write s = f·(dz)^{1/2}. Its energy is ∫|∂̄s|² = ∫ |∂_z̄ f|² · h dx dy, with h = |(dz)^{1/2}|² = ρ^{-1/2}.
   - So the S-Dirichlet problem depends on the conformal factor.
   - It reduces to a scalar problem only where the metric is flat, i.e. log h is harmonic. There h = |e^k|² and the gauge f = e^{-k}F turns it into the scalar Laplacian.
   - On |dz|²/|z|² the gauge is z^{1/2}, which is exactly the NS twist.
   - **So for S the Polyakov step to a flat neck is essential, not cosmetic.**
2. **The rank-one ~1/L term is scalar only.** In the flat cylinder frame (dζ)^{1/2}, ζ = log z, the S operator is ¼ times the flat Laplacian on θ-antiperiodic functions.
   - The modes are ν ∈ ½+ℤ, so |ν| ≥ ½ and there is **no zero mode** (confirmed).
   - For a cylinder of length L, the per-mode DtN block is k·[[coth kL, −csch kL],[−csch kL, coth kL]], with k = |ν|, or k = √(ν²+λ) at spectral parameter λ.
   - Its distance from the half-cylinder value k·I is O(k e^{−kL}). The sum over modes is O(e^{−L/2}) = O(|τ|^{1/2}·const).
   - Scalar: ν ∈ ℤ, and the ν = 0 block is (1/L)[[1,−1],[−1,1]], rank one, i.e. O(1/log(1/|τ|)).
3. **For S, "cap" and "half-cylinder" DtN maps differ.**
   - For the scalar Laplacian, the DtN of a disk equals the DtN of a half-cylinder (= |D|), because the puncture is removable.
   - For S they differ by a smoothing operator, since the problem is not conformally invariant. So the fibre's limiting DtN, N_out + N_hc, is **not** the base's N_out + N_disk.
   - Fix: compare the fibre not with (X, A) but with X carrying a **capped-cylinder metric of the same neck length**, cap_L. Return from cap_L to (X, A) by closed-surface Polyakov.
4. **"The divergences are identical and cancel."** In the relative form below, the divergent quantities never appear:
   - det_D(annulus);
   - the BFK constant;
   - the log L of the scalar zero mode, which is absorbed by c = log det′ − log vol.
5. **Does the same-rate pair hypothesis suffice?** Yes.
   - `MatchedMarkedDisks` plus a common τ make the neck metrics identical (`neckDensity` reads A only on the unit disks).
   - Both spin lines are NS on the neck. The global B-holonomy sign (G7) is invisible locally.
   - Two further things are needed:
     - an explicit unitary identification of the two spin lines over the neck charts (gauge bookkeeping, S–M);
     - h⁰(Xᵢ, S) = 0.
   - Hyperbolicity of the neck is **not** used at all.

---

## 2. Route B in detail: the relative (double-difference) gluing argument for S

### 2.1 The four comparison surfaces (for each n, with τ = τ n)

**Step 1: Polyakov.** On each fibre, replace the grafted metric by the flat-neck metric:
- |dz|²/|z|² on {|τ|/r₂ ≤ |z| ≤ r₂};
- a fixed τ-independent interpolation for r₂ ≤ |z| ≤ r₁ < ¼;
- unchanged elsewhere.

The conformal weight Φ_τ is supported in the neck chart (`Sum.inr ()`), where the data (τ, A|unit disks) are identical for i = 0, 1. The spin Polyakov formula (`SpinPolyakov.spin_polyakov_of_noZeroModes`) gives
log det Δ_S(flat) − log det Δ_S(grafted) = Y/(24π).
Here Y = `spinLocal` is a local integral, so Y₁ = Y₀ and the pair difference is unchanged.

**Step 2: Polyakov on the bases.** On (Xᵢ, Aᵢ), replace the metric in the marked disks by cap_L:
- the same flat collar |dz|²/|z|² on r₀ ≤ |z| ≤ r₂;
- a flat cylinder continuing to length L/2;
- a fixed rotationally symmetric **convex cap** (K ≥ 0).

The weight is supported in the marked unit disks with matched data, so the pair difference is unchanged **for every L**.

**Result.** Let L = log(r₀²/|τ|) and cut along Σ = C₁ ⊔ C₂ = {|z| = r₀} ⊔ {|w| = r₀}. Then
- fibᵢ = X°ᵢ ∪_Σ Ann_L,
- capᵢ = X°ᵢ ∪_Σ (Cap_{L/2} ⊔ Cap_{L/2}),

with X°ᵢ isometric (with its spin line) inside fibᵢ and capᵢ. Then

> `Theorem312Compact` ⟸ DD_n := [log det fib₁ − log det fib₀] − [log det cap₁ − log det cap₀] → 0.

### 2.2 The exact identity, at fixed n

**(a) Heat side.** Let D(t) = Σ± θ_j(t), the double difference of the four closed-surface heat traces.
- The two-term coefficients cancel in D: the leading term because area is additive over pieces, and the constant term because it is a local curvature integral.
- So D(t) = O(t^ε) as t → 0, and D decays exponentially as t → ∞ (h⁰ = 0 on all four).
- The finite-part formula (`HeatZetaBridge.twoTermZetaDerivativeValue` is linear in θ) then gives
  DD = −∫₀^∞ D(t) dt/t = −∫₀^∞ T(λ) dλ, with T(λ) = ∫₀^∞ e^{−λt} D(t) dt (Tonelli).

**(b) Krein / Poisson formula.** This is the core of BFK's own proof (BFK, JFA 107, 1992; from memory). For each closed surface M_j with cut Σ:
- (Δ+λ)^{-1} − (Δ_D+λ)^{-1} = P(λ) R(λ)^{-1} P(λ)*;
- dR/dλ = P*P;
- here R(λ) = N_out(λ) + N_in(λ), and P is the λ-harmonic extension.

Hence Tr((Δ+λ)^{-1} − (Δ_D+λ)^{-1}) = Tr(R^{-1}R′). The Dirichlet operators split over components, and **cancel exactly** in Σ±:
- X°₁ appears + then −;
- X°₀ appears − then +;
- Ann_L appears + then −;
- Cap appears − then +.

Therefore

> T(λ) = Σ_{i} ±[Tr(R_{f,i}^{-1}R′_{f,i}) − Tr(R_{c,i}^{-1}R′_{c,i})],
> where R_{f,i} = N_out,i + N_ann,L and R_{c,i} = N_out,i + N_cap,L/2.

No ζ-determinant of a DtN map is needed, no Fredholm determinant, and no λ→∞ constant-fixing step: the identity is an equality of convergent integrals.

### 2.3 The limit n → ∞ (explicit Fourier analysis on Σ)

1. **Annulus.** ‖N_ann,L(λ) − N_hc(λ)⊕N_hc(λ)‖_nuc ≤ Σ_ν C κ_ν e^{−κ_ν L}, with κ_ν = √(ν²+λ). This is explicit.
2. **Cap.** With a convex cap, Lichnerowicz gives ∂̄*∂̄ = ½(∇*∇ + R/4). So the cap's own Laplace-type DtN satisfies b_ν ≥ 0.
   - Propagating through a flat cylinder of length T gives N_ν = κ(1−r)/(1+r), with |r| ≤ e^{−2κT}((κ−b)/(κ+b) ∈ [−1,1]).
   - So |N_cap,T − N_hc| ≤ 4κ e^{−2κT}, per mode. This is elementary given b ≥ 0.
3. **Differences.**
   - R_{f,i} − R_{c,i} = N_ann − N_cap. It is independent of i, and nuclear with norm → 0, integrably in λ.
   - R_{f,i}^{-1} − R_{c,i}^{-1} = −R_f^{-1}(N_ann − N_cap)R_c^{-1}.
   - The R′ terms are handled in the same way.
4. **Uniform invertibility of R_{·,i}(λ) for λ ≥ 0.**
   - R_{·,i} → R_∞,i = N_out,i + N_hc⊕N_hc.
   - A kernel element of R_∞,i gives an S-harmonic section on X° ∪ half-cylinders that decays like e^{−|ν|t}. Integrating ∂̄ by parts (the boundary terms vanish) shows it is holomorphic.
   - In the frame (dz)^{1/2} it is bounded at the punctures, so it is removable. So it lies in H⁰(Xᵢ, S) = 0.
   - Fredholmness: N_out − |D| is smoothing, by the flat-collar Fourier expansion.
   - As by-products: R_{f,i}(0) is invertible, so h⁰(fibᵢ, S) = 0 for small τ (this need not be assumed); and h⁰(capᵢ) = h⁰(Xᵢ) by conformal invariance (`complexFibreZeroModeCount_conformal_eq`).
5. **Conclusion.** Dominated convergence gives ∫₀^∞|T_n(λ)| dλ → 0. So DD_n → 0, and `Theorem312Compact` holds.
   - Rate: O(L e^{−L/2}) for S.

### 2.4 Components (new vs existing), sizes

| # | Component | Status | Size |
|---|---|---|---|
| B1 | Spin Polyakov on fibres and bases | **Exists**: `spin_polyakov`, `spin_polyakov_of_noZeroModes`, modulo the named `SpinHodgeStar`. Missing: a locality lemma (`spinLocal` of a weight supported in one chart equals an explicit chart integral), plus the IsSpinMetric glue for `plumbingSpinAnalytic*`. Shared with C1′, C2 and Route A | M (2–3 wk) |
| B2 | Flat-neck weight on `finitePlumbingAtlas` and capped weight on the base (`ComplexFibreSmoothWeight`) | New; uses `neckDensity` and `endCutoff` | S–M |
| B3 | Double-difference ζ identity: Σ± log det = −∫ D dt/t, given Σ± leading = Σ± constant = 0 | New. Abstract over `TwoTermExpansion` and `twoTermZetaDerivativeValue`; identifying the coefficients as area and local curvature integrals is shared with M8/normalization | M |
| B4a | Abstract Krein lemma: real Hilbert V, coercive forms q_λ, surjective trace γ, V₀ = ker γ. Then G − G_D = P R^{-1} P*, R′ = P*P, Tr identity | New, pure functional analysis. Mathlib Lax–Milgram is ℝ-only, so realify | M (1–1.5k lines) |
| B4b | Collar Fourier analysis on the exact flat NS collar: trace γ on the AtlasPort form domain, explicit extension E with P = E + exponentially smoothing, mapping properties of R, R^{-1}R′ nuclear | New. Heaviest analytic piece; no elliptic regularity needed (separation of variables in the collar) | L |
| B4c | Dirichlet operator on M∖Σ as the form restricted to ker γ: compact resolvent (inherited from M), spectrum, heat trace, component splitting, transport of the X° piece between fibᵢ and capᵢ (`metricExteriorInclusion`) | New. The transport is the main **engineering risk**; Route A needs the same transport for its parametrix | L |
| B4d | Tr(G − G_D) = Σ(eigenvalue differences) = Laplace transform of θ − θ_D (min-max λ_j ≤ μ_j, Tonelli) | New | M |
| B5 | Minimal nuclear-operator library on ℓ² (Σ rank-ones with summable norms, trace via a basis, cyclicity with bounded operators) | New. Mathlib has no trace class | S–M (1–2k) |
| B6 | Explicit NS annulus and cap DtN models, uniform invertibility, dominated convergence | New, elementary | M |
| B7 | Assembly to `Theorem312Compact` / `TargetC4` | New | S |
| **Total C4** | | | **20–30k lines, 6–9 person-months** |
| B-C3 | Scalar version: ν = 0 rank-one block, det′ / log vol at λ→0 (the poles cancel in Σ±), c-form Polyakov (`surfaceStructureConst_conformal`, exists), connected X° | Add-on. For the scalar, N_cap = N_hc exactly | +3–5k, 1–1.5 person-months |

**Risks (B).** None is research-level; every step is a standard pattern.
- **(R1)** `SpinHodgeStar` stays a named input. It is shared by every route, and by J itself.
- **(R2)** Transport of AtlasPort objects across `Fiber B τ` and `X`.
- **(R3)** The positive-compact trace lemma in B4d.
- **(R4)** The cancellation of the two-term coefficients in the double difference. ζ(0) genus formulas are not formalized; use locality instead.
- **(R5)** The removable-singularity / identity-theorem step for spin sections in B6.

The literature is used only for orientation (BFK's λ-variation). The argument above is self-contained, so nothing rests on unverified sources.

---

## 3. Route A (cusp route): components and risks

| # | Component | Status | Size / risk |
|---|---|---|---|
| A1 | D3-S: an actual weight-½ hyperbolic heat kernel on ℍ satisfying `SpinProfile` and solving the heat equation | `SpinCollarLimit` (4.13)/(4.14) is done **conditionally** on `SpinProfile`. The kernel itself (Fay [F1] p. 33, unverified) is missing. Even the scalar `heatKernel` is not proved to solve the heat equation (`McKean.lean:35`) | L |
| A2 | D4: parametrix (4.8) on plumbing fibres with uniform Volterra bounds (4.15)–(4.17), and identification with the AtlasPort heat kernel (uniqueness) | UniformHeat and the `Frozen*` Volterra machinery exist for plane families / fixed surfaces. Missing: degenerating-collar uniformity and the identification | XL |
| A3 | Thm 4.3: uniform large-t bound / λ₁ | **Risk:** (4.15)–(4.17) are only valid for t ≤ T. The model S-kernel on A_ℓ has spectrum down to 0, because the confining potential (k/(ℓ cosh r))² → 0 in the funnels, so (4.18)'s e^{−λ₁t} cannot come from the Volterra series. A new argument is needed (IMS localization plus NS confinement plus h⁰ = 0 compactness) | M–L, research-adjacent |
| A4 | Minimal cusped S-operator: self-adjoint, compact resolvent from the confining form bound, trace class, Tr = ∫K | New noncompact stack; AtlasPort is `[CompactSpace]`-only | L |
| A5 | Thm 4.1 plus trace and relative-ζ convergence, giving `Theorem312Cusped` (pair differences, because of the t^{-1/2} cusp term) | New | L |
| A6 | Thm 4.2 for μ^{(r)} (Def 3.9 metrics are *cusped*, so this lives on noncompact surfaces), giving `SCuspErasingLimit` | New, reuses A2 | L |
| A7 | r-independence (`SCuspErasingRIndependence`): rerun A2 and A5 for modified collar profiles | Never stated for S in the paper (M2) | M, research-adjacent |
| **Total C4** | | | **30–50k lines, 9–14 person-months** |
| C3? | No. O on cusps needs continuous spectrum, Eisenstein series and sev continuity (M3) | | XXL |

---

## 4. Hybrids considered

- **H1: BFK only on the exactly rotationally symmetric collar.** This is what Route B above does.
  - The cut circles sit in the exact flat region produced by Polyakov, so every inner DtN is Fourier-diagonal and explicit. The only non-explicit DtN, N_out,i, enters only through uniform invertibility.
  - Cutting instead inside the *hyperbolic* model region (`graftDensity_central`: exact model for |z| ≤ ¼) avoids the fibre Polyakov step. But the inner DtNs then become radial-ODE solutions (`SpinRadialOperator`) with no closed form. Not recommended.
- **H2: a compact-only heat route (fallback if B4 stalls).**
  - Compare each fibre with the *separating* plumbing of Xᵢ with two fixed spheres at p₁ and p₂, at the same τ.
  - That surface is biholomorphic to Xᵢ (it is a disk replacement), so closed-surface Polyakov makes its pair difference **equal** to the base pair difference for every τ.
  - The double heat-trace difference then tends to 0 by parametrix comparison.
  - This removes A4, A6 and A7, which avoids the cusped operator, Thm 4.2 and r-independence. It still needs A1–A3 for two families, including the uniform large-t bound.
  - Size 22–35k lines, 7–10 person-months. It does not give C3.
- **H3: a flat-neck heat route.** Rejected. The limit surface has continuous spectrum [1/16, ∞) for S, and the number of eigenvalues grows with L, so there is no uniform large-t control. BFK localizing to Σ is what removes this.

---

## 5. Sharing with the Wentworth branch

Route B produces:
- the form-level Dirichlet problem on surfaces with boundary;
- the trace map, Poisson operator, DtN map and Krein formula (the heart of BFK Thm 1.8 / Prop 2.5);
- circle-Fourier DtN models (Rem 3.2, Lemmas 3.3–3.4, the Prop 3.5 collar asymptotics);
- a nuclear-operator library (Rem 3.1).

It does **not** produce what Wentworth needs for the *absolute* formulas:
- Dirichlet ζ-determinants and boundary heat asymptotics;
- the ζ-determinant of the DtN map (Cor 3.6);
- Polyakov–Alvarez with boundary;
- the disk determinant [Wb 28].

Upgrading B4 to absolute BFK is a further XL. The branches share no history, so all reuse is by selective file port in either direction.

---

## 6. Recommendation and first milestone (weeks 1–2)

**Adopt Route B for C4 now. Plan C3 via B-C3 afterwards.**

- Freeze new work on D3-S/D4. Keep `ModelHeat/Spin*` as the H2 fallback.
- Keep C3 cited for M0 until B-C3 lands.

**Milestone G0, "gluing skeleton with concrete objects".** All files go in a new `RequestProject/Jorgenson/Gluing/` directory, and all objects are concrete (anti-vacuity).

1. **`Gluing/NSCylinderDtN.lean`** (week 1). The explicit models, written with `Real.exp` (Mathlib has no `coth`):
   ```lean
   def annulusDtN (κ L : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
     !![κ * (1 + Real.exp (-2*κ*L)) / (1 - Real.exp (-2*κ*L)),
        -(2 * κ * Real.exp (-κ*L)) / (1 - Real.exp (-2*κ*L));
        -(2 * κ * Real.exp (-κ*L)) / (1 - Real.exp (-2*κ*L)),
        κ * (1 + Real.exp (-2*κ*L)) / (1 - Real.exp (-2*κ*L))]
   def capDtN (κ T b : ℝ) : ℝ :=
     let r := Real.exp (-2*κ*T) * (κ - b) / (κ + b); κ * (1 - r) / (1 + r)
   theorem norm_annulusDtN_sub_le {κ L : ℝ} (hκ : 0 < κ) (hL : 1 ≤ κ * L) :
     ‖annulusDtN κ L - κ • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 8 * κ * Real.exp (-κ * L)
   theorem abs_capDtN_sub_le {κ T b : ℝ} (hκ : 0 < κ) (hT : 0 ≤ T) (hb : 0 ≤ b) :
     |capDtN κ T b - κ| ≤ 4 * κ * Real.exp (-2 * κ * T)
   theorem nsMode_sum_le (L : ℝ) (hL : 1 ≤ L) (λ : ℝ) (hλ : 0 ≤ λ) :
     ∑' ν : ℤ, (let κ := Real.sqrt ((ν + 1/2)^2 + λ); κ * Real.exp (-κ * L))
       ≤ C * (1 + λ) * Real.exp (-(L/2 + Real.sqrt λ * L / 2))   -- C explicit
   ```
   Also prove the scalar counterpart: the ν = 0 block equals (1/L)·[[1,−1],[−1,1]].
2. **`Gluing/DoubleDifferenceZeta.lean`** (week 1). For four `eigenvalue` families with `SpectralControl`, `TwoTermExpansion` Eⱼ and empty `ZeroIndex`:
   ```lean
   theorem doubleDifference_twoTermZetaDerivativeValue
     (hlead : E₁.leading - E₀.leading - F₁.leading + F₀.leading = 0)
     (hconst : E₁.constantTerm - E₀.constantTerm - F₁.constantTerm + F₀.constantTerm = 0) :
     twoTermZetaDerivativeValue e₁ E₁ a - twoTermZetaDerivativeValue e₀ E₀ a
       - twoTermZetaDerivativeValue f₁ F₁ a + twoTermZetaDerivativeValue f₀ F₀ a =
     ∫ t in Ioi 0, (spectralTrace e₁ t - spectralTrace e₀ t
                     - spectralTrace f₁ t + spectralTrace f₀ t) / t
   ```
   Include the integrability side lemma. Watch the sign convention: log det = −twoTermZetaDerivativeValue.
3. **`Gluing/FlatNeckMetric.lean`** (week 2). Define:
   - `flatNeckWeight B τ S hcharts hfirst hsecond A : ComplexFibreSmoothWeight (plumbingLineAtlas …)`, with support in the neck chart;
   - `flatFibreSpinLogDet`;
   - `cappedBaseWeight S hcharts A e₁ e₂ (L : ℝ)`, supported in the marked charts;
   - `cappedBaseSpinLogDet`.

   Prove the support lemmas, and that the neck charts of the two pair members carry identical (area, metric, weight) data under `MatchedMarkedDisks`.
4. **`Gluing/PairPolyakov.lean`** (week 2). The gate theorem:
   ```lean
   theorem spinLocal_eq_chartIntegral_of_tsupport_subset … :
     SpinPolyakov.spinLocal P A W = ∫ z in (𝔛.chart i).target, chartAnomalyDensity A W i z
   theorem theorem312Compact_of_flatCapDoubleDifference
     (hHodge₁ : SpinHodgeStar (plumbingSpinLineAtlas …₁) …) (hHodge₀ : …)
     (hBase₁ : BaseSpinNoHarmonic …₁) (hBase₀ : BaseSpinNoHarmonic …₀)
     (hFib : ∀ᶠ n in atTop, FibreSpinNoHarmonic …(τ n)…)   -- removed later via B6
     (hdd : Tendsto (fun n => flatFibreSpinLogDet …₁ (τ n) - flatFibreSpinLogDet …₀ (τ n)
              - (cappedBaseSpinLogDet …₁ (neckLength (τ n)) - cappedBaseSpinLogDet …₀ (neckLength (τ n))))
              atTop (𝓝 0)) :
     Theorem312Compact B₁ S₁ hcharts₁ A₁ B₀ S₀ hcharts₀ A₀ τ P₁ e₁₁ e₂₁ he₁₁ he₂₁ P₀ e₁₀ e₂₀ he₁₀ he₂₀
   ```

**Exit criterion.** Items 1–2 should take about a week. If item 4's locality/transport bookkeeping exceeds 2 weeks, re-estimate B4c, since it needs the same transport.

**Next (weeks 3–6).** `Gluing/KreinForm.lean` (B4a, abstract and self-contained), then B5 (nuclear operators), then B4b/B4c.

---

## 7. Unverified or open points

- The exact BFK statement and constant (JFA 107, 1992), Lee's and Kirsten–Lee's constant formulas, and Wentworth W12. None of these is used by the relative argument.
- Lichnerowicz sign convention for ∂̄*∂̄ on K^{1/2}, i.e. ½(∇*∇ + R/4). Check it in coordinates before choosing the cap. Fallback: any rotationally symmetric cap, with b_ν bounded below by the radial ODE.
- Whether AtlasPort's two-term remainder exponent is at least some ε > 0 for spin lines. `TwoTermExpansion.exponent_pos` suggests yes.
- `SpinHodgeStar` remains a named input on every route.
