# C2 (`Jo : CitedJoLuOnPairs`) plan (2026-11-13)

**Naming.** In the M0v6 list, "C2" is the input `Jo`. In the Lean sources and in older docs it is
called **C3**: JoLu Thm 3.11 in compact-endpoint form. Do not confuse it with the old "C2 = genus-2
constancy" of the 2026-10-31 table in `ROADMAP.md`. That one is discharged by the tower closure.

## 1. The definition (verbatim)

`ForwardJorgensonM0v2.lean`:

```lean
structure CitedJoLuOnPairs (S : SupplyOfPairs) where
  c3 : ∀ n, (S.geom n).pair.C3
```

`Degeneration/GeometricPairOneNode.lean`:

```lean
def C3 : Prop :=
  CitedInputs.Theorem311Compact p.B₁ p.S₁ p.hcharts₁ p.hfirst₁ p.hsecond₁ p.A₁
    p.B₀ p.S₀ p.hcharts₀ p.hfirst₀ p.hsecond₀ p.A₀ p.τ
```

`ForwardJorgensonCitedInputs.lean`:

```lean
def Theorem311Compact : Prop :=
  Tendsto (fun n => plumbingStructureConst B₁ (τ n) S₁ hcharts₁ hfirst₁ hsecond₁ A₁ -
      plumbingStructureConst B₀ (τ n) S₀ hcharts₀ hfirst₀ hsecond₀ A₀) atTop
    (𝓝 (baseStructureConst S₁ hcharts₁ A₁ - baseStructureConst S₀ hcharts₀ A₀))
```

Both sides use `Lemma62Surface.structureConst 𝔛 P A H = logDet − Real.log vol`, where
`logDet = log complexFibreIntegratedZetaDeterminant`, i.e. log det*Δ with the zero mode removed.
The operator is the AtlasPort scalar Laplacian ∂̄*∂̄ on the trivial line.

- On the fibre `Fiber Bᵢ (τ n)`: the grafted metric `finitePlumbingMetric` (via
  `plumbingLineAtlas/Partition/Area/UnitMetric`).
- On the base: `baseAtlasMetric Sᵢ hchartsᵢ Aᵢ`.

The pairs come from `GeometricPairData n`, so the bases `Xᵢ` are compact and **connected**. The pair
has the same rate (common `τ n → 0`) and is matched (`MatchedMarkedDisks`: `A₁ = A₀` on both marked
unit disks).

## 2. Mathematical content

This is Jorgenson–Lundelius relative O-theory (JoLu1/JoLu2, Lundelius; Thm 3.11 of Jorgenson
2019) in the compact-endpoint form that the proof of Thm 3.13 uses. Take two same-rate
non-separating one-node degenerations with isometric collars. Then the scalar structure constants
c = log(det*Δ/vol) satisfy

  c(X_{ℓ,1}) − c(X_{ℓ,0}) → c(X′₁, μ′₁) − c(X′₀, μ′₀).

In other words, the divergent collar contribution to log det*Δ (Wolpert/JoLu: the ℓ-dependent
terms, including the small eigenvalues) is the same for both members and cancels. The printed
theorem keeps sev terms and has cusped endpoints. The compact form also needs cusp erasing and
small-eigenvalue continuity (review M3). This statement is not theta degeneration (that is C5/T)
and not the spin determinant (that is C4/hG). It is the **scalar** (O) analogue of C4. In the
genus law it is the c_Δ term of J = 4[log det Δ_S + ½c_Δ − log‖θ‖²] (`thm311` feeds
`limit_of_analytic`). Deligne's constant enters only through C1 (hD), not here.

## 3. Status of the reduction: C2 is exactly the scalar matched gate (proved, this branch)

The committed gluing infrastructure already contains the scalar Polyakov gate
`Gluing.theorem311Compact_of_flatMatchedCapDoubleDifference`, built from:
- `flatFibre_sub_plumbing_scalar` and `matchedCappedBase_sub_base_scalar`;
- the locality lemmas `fibreLocal_eq_of_matched_scalar` and `baseLocalMatched_eq_of_matched`.

It was never wired into M0. New files:

* `RequestProject/Jorgenson/JoLu/ScalarGate.lean`
  - `scalarDD p Lcap n = [c(flatFibre₁) − c(flatFibre₀)] − [c(mcap₁) − c(mcap₀)]`.
  - **`scalarDD_eq`**: `scalarDD p Lcap n = fibreDiff p n − baseDiff p` holds *exactly* for every
    `n` and every cap length. Pair Polyakov plus matching makes the conformal anomalies cancel.
  - **`c3_iff_scalarDD`**: `p.C3 ↔ scalarDD p Lcap → 0`, for any `Lcap`.
  - `GluingGateScalarMatched S`, `citedJoLuOnPairs_of_scalarGate`,
    `scalarGate_of_citedJoLuOnPairs`, **`citedJoLuOnPairs_iff_scalarGate`**.
  - **`jorgenson_theorem_3_13_M0v6_scalarGate hL hD Gs T hG`**.
* `RequestProject/Jorgenson/JoLu/ScalarSplit.lean`
  - The split `scalarDD = scalarLogDetDD − scalarLogVolDD` (`scalarDD_eq_sub`).
  - The volume residuals `FibreVolSplit p` and `CapVolSplit p Lcap`: each area equals the base
    area plus a common `D n` (resp. `E n`) with `D, E → +∞`.
  - `tendsto_log_add_sub_log_add`, `scalarLogVolDD_tendsto`, `c3_of_logDetDD_volSplit`.
  - `ScalarGateResiduals S` with `toGate` and `citedJoLuOnPairs_of_residuals`.

Axioms: `[propext, Classical.choice, Quot.sound]` only (audit file `AxJoLu.lean`).

**Relation to hG.** hG (`GluingGateMatched`) is the *spin* double difference (log det Δ_S, NS
modes, h⁰ = 0). C2 does **not** follow from hG, because the operator is different. C2 is hG's scalar
twin: the same four surfaces (flat-neck fibres and matched capped bases), the same Polyakov gate
pattern and the same Krein skeleton. The two share the following infrastructure:
- the abstract Krein form (`KreinForm`), nuclear operators and the trace identity;
- `NeckCircle` with twist 0 (`plumbingScalarNeckCircle` and `plumbingScalarNeckClosedForm` already
  exist);
- `KreinAtlasCircle` (modes νₙ = n + twist);
- the X° isometry `flatFibreMetric_eq_matchedCappedBaseMetric_on_exterior`, which is metric-level;
- `ExteriorTransfer*`;
- the Laplace chain (`ConvergenceLaplace`, `DoubleDifferenceZeta`, including the general-zero-mode
  `doubleDifference_twoTermZetaDerivativeValue_positive`);
- one zero mode per connected scalar surface (`scalar_zeroModes_card`).

## 4. Residuals for C2 (named, in dependency order)

| Id | Residual (Lean name / shape) | Content | New or reuse | Size |
|---|---|---|---|---|
| R0 | gate ⇔ C2 | **done** (`citedJoLuOnPairs_iff_scalarGate`) | — | 0 |
| R1 | `CapVolSplit p Lcap` | area(mcapᵢ) = area(Xᵢ,Aᵢ) + E(L). The weight is supported in the two marked charts, so the area difference is Σ_marked ∫(e^Φ − 1)A dz. This uses the partition sum `complexFibrePartitionHeatAreaIntegral_re_eq` and the localized partition of `PairPolyakov`. Matched disks make E common. E(L) → ∞ because the cap contains a flat cylinder of length ≍ L, so take `Lcap n → ∞` | reuse + same-surface chart integrals | 0.6–1k lines |
| R2 | `FibreVolSplit p` | area(flatFibreᵢ) = area(Xᵢ,Aᵢ) + D(τ) with D common; D → ∞ because the flat neck {4\|τ\| ≤ \|z\| ≤ ¼} has area 2π log(1/(16\|τ\|)). This needs cross-surface transfer of area integrals between `Fiber B τ` and X (the area analogue of `ExteriorTransfer`). Alternatively prove "area(flatᵢ) − area(mcapᵢ) is common" via the X° isometry and combine it with R1 | transfer of integrals is new | 0.8–1.5k |
| R3 | `scalarLogDetDD p Lcap → 0` (or directly `scalarDD → 0`) | Scalar Krein chain; see §5 | mostly reuse; zero-mode block new | 4–7k |
| R3a | scalar Krein forms on the four surfaces | `fibreForm`/`cappedForm` with twist 0 (`plumbingScalarNeckClosedForm` exists for the fibre; capped scalar form new) | reuse | 0.3–0.6k |
| R3b | `KreinSpectralInputs` for the scalar forms | Analogue of `nsFibre_kreinSpectralInputs_uncond` / `matchedCapped_kreinSpectralInputs_uncond`: HS Poisson operator, nuclearity of R′. The ν = 0 mode is harmless at λ > 0 | adapt | 1–2k |
| R3c | scalar Dirichlet cancellation hδ | Analogue of T5: Dirichlet spectra on X°, neck and cap cancel in Σ±. Metric-level isometry already proved | adapt | 0.5–1k |
| R3d | Laplace identity with zero modes | Σ± log det* = −½∫Φ, using `positiveTrace`. Each surface has exactly one zero mode (`scalar_zeroModes_card`), so the 1/λ poles of Tr(G − G_D) cancel in Σ± | adapt; small | 0.3–0.6k |
| **R3e** | **zero-mode block of the DtN comparison** | **Genuinely new.** `PairComparison` needs ‖R(λ)⁻¹‖ ≤ K uniformly. For the scalar operator this fails as λ → 0: R(λ) has an eigenvalue ≈ λ·vol/ℓ² in the constant direction, and the ν = 0 neck block is (1/L)[[1,−1],[−1,1]] + O(λL). Plan: split B = C ⊕ C⊥, where C = constants on each cut circle (dimension 2), and take the Schur complement. On C⊥ the comparison is uniform in λ ≥ 0 (\|ν\| ≥ 1 gap; the spin estimates go through with integer modes, and the scalar cap at λ = 0 is exactly N_hc). On C the 2×2 Schur complement s_{f/c,i}(λ) is explicit, and ∫₀^∞ ∂_λ Σ± log det s = −Σ± log det s(0⁺) is computed by hand. It yields Σ± log vol + Σ± log((c_{X°,i} + 2/L)/c_{X°,i}) + o(1). So dominated convergence is used only on C⊥ | new math + Lean | 2–3.5k |
| R4 | assembly `ScalarGateResiduals (towerSupply3 hL)` | Choose `Lcap n m` ≍ neck length; R1–R3 per pair | new, small | 0.2k |

**Total C2:** about 6–10k lines, or about 2–3 person-months *after* hG's stack lands. This matches
the spike's B-C3 "+3–5k" for R3, plus the volume bookkeeping that the spike did not count.

**Recommendation on the residual shape.** The zero-mode Schur block (R3e) naturally produces
Σ± log vol together with the DtN part. So it may be cleaner to prove `scalarDD → 0` directly from
the Krein chain with an explicit vol term than to prove R3 and R1/R2 separately. Both are wired:
- `GluingGateScalarMatched` takes `scalarDD` directly;
- `ScalarGateResiduals` takes the split form.

If the split form is used, R1/R2 are independent of the Krein work and can run in parallel.

## 5. Why the statement is true (proof sketch fixing R3e)

The BFK constant for a closed surface M cut along Σ is

  det*Δ_M = (vol M / ℓ(Σ)) · det Δ_D · det* R(0).

So c(M) = log det Δ_D + log det* R(0) − log ℓ(Σ) + const.

- In Σ± the Dirichlet factors (X°ᵢ, neck, caps) and ℓ(Σ) cancel exactly.
- What remains is Σᵢ ±[log det* R_{f,i}(0) − log det* R_{c,i}(0)].
- R_{f,i} − R_{c,i} = N_ann − N_cap does not depend on i. Its parts:
  - ν ≠ 0: O(\|ν\| e^{−\|ν\|L}), summable;
  - ν = 0: the rank-one block (2/L)·P_{(1,−1)} (for the scalar case, N_cap = N_hc exactly at λ = 0 by conformal invariance).
- Hence each bracket is O(1/L) = O(1/log(1/\|τ\|)), and Σ± c → 0.

The λ-route above is the branch's way of obtaining this without Dirichlet or DtN ζ-determinants.
R3e is exactly the place where the λ = 0 rank-one block must be handled by hand.

## 6. What is not needed

- No cusp theory: no Eisenstein series, no continuous spectrum, no sev continuity. Those are needed
  only for the printed JoLu statement.
- No `ScalarZetaZeroShift`: it is already proved (`Surface/ZetaZeroGenusScalarShift.scalarZetaZeroShift`).
- No h⁰ hypothesis, since the scalar zero modes are the constants.

## 7. Blockers / risks

- **R3e** is the only genuinely new analysis. Small-λ behaviour of the exterior DtN N_out,i(λ) on
  constants (≈ λ·vol(X°ᵢ)/ℓ² + O(λ²)) needs a first-order perturbation lemma for the Poisson
  operator at λ → 0. `ClosedForm.hasDerivAt_dtn` gives R′ = P*P for λ > 0; one-sided continuity at
  0 on C is new.
- **R2** needs integral transfer between `Fiber B τ` and X (engineering risk R2 of the spike).
- C2 depends on the hG stack (R3a–d reuse it). Schedule C2 after hG's `matchedPair_hdd_*` inputs
  (uniform gap, PairComparison) are discharged, then port them with twist 0.
