# Scalar gate (C2 / `Gs`) inventory (2026-11-13)

Target: `JoLu.GluingGateScalarMatched towerSupply7`, the `Gs` input of
`jorgenson_theorem_3_13_M0v8`. Since `JoLu/VolSplit*` landed, this is equivalent to the `hdet`
field `∀ n, scalarLogDetDD (S.geom n).pair (Lcap n) → 0` with `Lcap n → ∞`
(`VolSplit.citedJoLuOnPairs_of_logDet`).

## 1. Spin-chain infrastructure, classified by twist dependence

### 1a. Generic: valid for any line atlas or twist, instantiated at twist 0 for free

| Item | Lean | Used in |
|---|---|---|
| Krein form, nuclear operators, trace identity | `Krein.ClosedForm`, `ClosedForm.trace_resolvent_sub_eq_trace_dtnInv_deriv_of_hs`, `ClosedForm.abs_trace_dtnInv_deriv_sub_le` | R3a/R3b |
| Neck circle with twist field `τ` | `NeckTrace.NeckCircle` (`τ`, `0 ≤ τ ≤ 1`), `neckClosedForm`, `traceGraph`, surjectivity (`NeckTraceSurj`, `NeckTraceMap`) | R3a |
| Two-circle cut / form | `CollarDtN.TwoCircleCut`, `twoCircleClosedForm`, `twoTrace_surjective` | `ScalarForms.scalarFibreForm` |
| Two-chart cut / form | `CappedHS.TwoChartCut`, `twoChartClosedForm`, `tcTrace_surjective`, `tcTrace_iStable` | `ScalarForms.scalarCappedForm` |
| Spectral inputs from HS Poisson | `SpectralInputs.twoCircle_kreinSpectralInputs`, `twoChart_kreinSpectralInputs`, `atlas_exists_kreinSpectralInputs`, `atlas_infinite_index` | R3b → spectral inputs |
| Dirichlet density | `twoCircle_dirichletDense`, `SpectralInputs.twoChart_dirichletDense` | R3c |
| Abstract Dirichlet cancellation | `KerForm.hδ_of_kerSplittings`, `KerIso`, `KerClosedSplitting`, `DirichletCancel*` | `ScalarDirichlet` |
| Annulus model with twist parameter | `CollarDtN.annulusKerClosedForm τ hL` (`Va τ L`), `annulusDtNOp τ μ L`, `annulusOpEntry τ μ L`, `spinAnnulusBlock (n+τ)` (`CollarDtNOperator`, `CollarDtNModeSpace`, `CollarDtNFourier*`, `CollarDtNAnnulus*`) | R3c (`scalarAnn`), R3e |
| Mode/cylinder algebra | `KreinAtlasCircle` (`modeDbarEnergy ν`, `traceWeight ν`, `cylinderTrace τ`), `NSCylinderDtN.annulusDtN κ L`, `CollarDtNMode.collarKappa ν μ` | R3e |
| Laplace / dominated convergence | `Convergence.integrableOn_laplace_of_div`, `tendsto_setIntegral_Ioi_of_dominated`, `tendsto_of_eq_neg_half_integral`, `kreinTrace` | R3d |
| Zeta double difference with zero modes | `doubleDifference_twoTermZetaDerivativeValue_positive`, `integral_div_eq_integral_laplace` | R3d |
| Four-surface Laplace inputs + T7 | `FourSurfaceLaplaceInputs`, `laplace_heatDoubleDifference`, `hlead_hconst_of_laplaceInputs` (no `IsEmpty ZeroIndex`) | R3d |
| One zero mode per connected scalar surface | `ZetaZeroGenus.scalar_zeroModes_card` | R3d |
| Scalar Polyakov / locality | `flatFibre_sub_plumbing_scalar`, `matchedCappedBase_sub_base_scalar`, `fibreLocal_eq_of_matched_scalar`, `baseLocalMatched_eq_of_matched` | `ScalarGate` |
| Metric-level `X°` isometry, densities | `DirichletCancelMetric`, `flatNeckDensity_eq_matchedCappedDensity`, `flatFibreMetric_eq_matchedCappedBaseMetric_on_exterior` | R3c `X°` isos |

### 1b. Twist-½-specific: must be ported to twist 0

These are hard-coded on `plumbingSpinLineAtlas` / `spinLineAtlas`, on the spin metric `|z|`
(`FlatCollar.metric`), or on modes `n + 1/2` (`traceWeight (n + 1/2)` sums):

* HS of the Poisson operator (R3b): `OutsideHS*` (`nsOutside_diag_sum_ne_top`, 63× `+1/2` in
  `OutsideHSUpper`), `HilbertSchmidtNS`, `CappedHS*` (`FlatCollar`, `FlatTwoChartCut.diag_entry_le`,
  `tsum_annulus_bound_ne_top` with `ν = n + ½`), `FibreMatchedHS`, `UniformGapHS`.
  For the **scalar** case the `ν = 0` term `traceWeight 0 = 1` is fine for `λ > 0`; the summability
  `Σ 1/traceWeight(n)²` holds for integer modes. The port is mechanical but large (≈ 2–3k lines).
* Restriction / splitting maps (R3c): `CollarDtNRestrictionMap/Energy/Split/Outside`
  (`annRestr`, `nsKerSplitting`, `nsOutside`), `CappedSplit*`, `DirichletConcreteNS`.
* DtN comparison (R3e on `C⊥`): `CapDtN*`, `CapMode*`, `CapRobinDeriv*`, `CappedInputs*`,
  `ConvergenceDeriv*`, `ConvergenceBounds*` (`uniformK`, `uniformM`, `capPairA`, `derivDecay`),
  `UniformGap*`, `ExteriorCoerciveMode`. They use the `|ν| ≥ ½` gap. On `C⊥` (`|ν| ≥ 1`) the same
  estimates hold with better constants, but the statements are typed at `n + ½`.
* Gate wiring: `ConvergenceGate.matchedPair_hdd_of_comparison`, `ConvergenceBoundsGate`,
  `GluingAssembly*`, `FibreMatched*`, `CapCutResidual*` (spin forms, `FibreSpinNoHarmonic`,
  `IsEmpty ZeroIndex`).
* `ExteriorTransfer*` (74× `spin` in `ExteriorTransferDensity`): the `X°` transfer is stated for
  the spin line. The metric part is generic, the line part must be re-typed for the trivial line.

### 1c. Not available for the scalar case (new mathematics)

* `PairComparison` with uniform `‖R(λ)⁻¹‖ ≤ K` **fails** on `C` as `λ → 0`. This is R3e.

## 2. What is now proved (new files, all `sorry`-free, axioms `[propext, Classical.choice, Quot.sound]`)

| File | Content |
|---|---|
| `JoLu/ScalarLaplace.lean` | **R3d**: `atlas_logDet_doubleDifference_eq_integral_kreinTrace_zeroModes`, `…_zeroModes_of_bound` (Σ± log det* = −½∫Σ± kreinTrace when the zero-mode counts cancel), `ZeroModeCancel`, `zeroModeCancel_of_one`, `tendsto_of_eq_neg_half_integral_split` |
| `JoLu/ScalarForms.lean` | **R3a**: `plumbingScalarTwoCircleCut`, `scalarFibreForm`, `matchedScalarCut`, `scalarCappedForm` (twist 0, exactly the data of `flatFibreStructureConst` / `matchedCappedBaseStructureConst`); `PoissonHS` (the R3b residual); spectral inputs, nuclearity of `R′`, one zero mode per surface |
| `JoLu/ScalarDirichlet.lean` | **R3c (reduced)**: `hδ_twoCircle_twoChart` (generic), `scalar_hδ`, `scalarAnn` (twist-0 annulus model; the annulus iso is `KerIso.refl`) |
| `JoLu/ScalarSchur.lean` | **R3e (hand computation)**: `annulusDtN_det` (det = κ²), `annulusDtN_diag_tendsto` / `_off_tendsto` (→ L⁻¹[[1,−1],[−1,1]]), `det_smul_zeroBlock_add`, `tendsto_altLog_of_div` (log λ poles cancel), `integral_Ioi_zero_of_hasDerivAt_of_tendsto`, `neg_half_integral_altLogDet` |
| `JoLu/ScalarAssembly.lean` | **R4**: `ScalarCutData`, `ScalarKreinCore` (+`laplaceInputs`, `logDet_eq`), `ScalarPairResiduals` (+`hdd`, `c3`), `ScalarKreinResiduals`, `gluingGateScalarMatched_of_residuals`, `jorgenson_theorem_3_13_M0v8_scalarKrein` |
| `JoLu/ScalarSchurGate.lean` | `SchurBlockData`, `SchurBlockData.hzero`, `ScalarPairResiduals.ofSchur` |
| `JoLu/ScalarDetGate.lean` | `ScalarPairDetResiduals` (core + `Lcap → ∞` + `−½∫χ → 0`), `hdet`, `gluingGateScalarMatched_of_detResiduals`, `citedJoLuOnPairs_of_detResiduals`, `jorgenson_theorem_3_13_M0v8_scalarDet` (uses `VolSplit`) |

## 3. Remaining residuals (fields of `ScalarKreinCore` / `ScalarPairDetResiduals`)

1. `hHSf₁ hHSf₀ hHSc₁ hHSc₀` (**R3b**): `PoissonHS` of the four twist-0 forms. Port of
   `OutsideHS*` / `CappedHS*` with integer modes.
2. `hδ` (**R3c**): via `ScalarDirichlet.scalar_hδ`, from the twist-0 splittings (port of
   `CollarDtNRestriction*`, `CappedSplit*`), a cap-pair isometry and the `X°` isometries
   (`ExteriorTransfer*` re-typed for the trivial line).
3. `Ψ, χ, hsplit, hΨi, hχi` (**R3e split**): the Schur decomposition `B = C ⊕ C⊥` of
   `Tr(R⁻¹R′)`. The infinite-dimensional block identity
   `Tr(R⁻¹R′) = Tr(R_⊥⁻¹R_⊥′) + ∂_λ log det s` is not yet in Lean.
4. `g, hbound, hlim` (**R3e on `C⊥`**): dominated convergence on `C⊥`. This is the port of
   `PairComparison`, `ConvergenceBounds*`, `CapDtN*` to integer modes `|ν| ≥ 1`.
5. `hzeroDet` (or `hzero` / `SchurBlockData`): small-`λ` asymptotics `det sᵢ(λ)/λ → cᵢ` (first-order
   perturbation of the exterior DtN on constants, `N_out ≈ λ vol(X°)/ℓ²`), the large-`λ` limit,
   and `Σ± log cᵢ − ℓ_∞ → 0`.
