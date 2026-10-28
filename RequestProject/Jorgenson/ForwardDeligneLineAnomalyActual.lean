module

public import RequestProject.Jorgenson.ForwardDeligneLineAnomalyFamily
public import RequestProject.Archimedean.ComplexFibreIntegratedDeterminantSpectralNorm

/-!
# The torsion anomaly for `H_u = e^{uf} H` on the actual fibre `X_σ`

Assembly of the line-metric anomaly for the **actual** zeta determinants
`complexFibreIntegratedZetaDeterminant C σ hSmooth L P A H_u` and the actual L² determinant
norm `complexFibreIntegratedCohomologyDeterminantNorm`, through the branch's spectral (Quillen)
norm `complexFibreIntegratedCohomologySpectralNorm = ‖·‖_{L²} · det'^{-1/2}`.

## Proved here
* `logDet_lineMetric`: for any Duhamel potential `V` of the line family
  (`θ₁ − θ₀ = t V'` for the zero-mode-removed actual heat traces, `V − w/t → v₀`, `V → V_∞`):
  `log det'(H₁) − log det'(H₀) = v₀ − V_∞`, and the constant heat coefficients of `H₀`, `H₁`
  agree. Zero modes are handled by `zeroModeCount_lineMetric` (`dim ker = dim H⁰`).
* `tendsto_integral_of_uniform_twoTerm`: `u`-uniform two-term expansions integrate over
  `u ∈ [0,1]` (dominated convergence for the Duhamel potential `V = ∫₀¹ F_u du`).
* `logDet_lineMetric_seeley`: **integrated form of `d/du log det'_u`**:
  `log det'(H₁) − log det'(H₀) = ∫₀¹ ((κ¹(u) − Z¹(u)) − (κ⁰(u) − Z⁰(u))) du
     = ½∫f c₁(ω) − ½∫f (c₁(L,H₀)+c₁(L,H₁)) + ∫₀¹ (Z⁰ − Z¹)`,
  with `κ⁰` the proved scalar Seeley constant (`seeley_lineMetric`) and `κ¹` the degree-one
  constant.
* `spectralNorm_lineMetric_anomaly`: **the torsion anomaly**
  `2 Δ log ‖t‖_{spectral} = Δ(log‖t‖²_{L²} − log det') = ½∫f(c₁(L,H₀)+c₁(L,H₁)) − ½∫f c₁(ω)`.
* `spectralNorm_lineMetric_bgsTwelve`: the instance of `bgsTwelve`:
  `12 · (2 Δlog‖t‖_{spectral}) = T.bgsTwelve (c₁(ω), 0) (c₁(L,H), f)` in any curve-forms
  calculus `T` computing `∫f c₁(L,H)`, `∫ f ddc f`, `∫ f c₁(ω)` as the chart integrals of
  `ForwardDeligneLineAnomalyFamily`.

## Hypotheses kept (genuinely missing inputs), all stated explicitly
* `hT0` — **u-uniform scalar Seeley** for the line family: the remainder of the (proved,
  `seeley_lineMetric`) weighted expansion of `T⁰_u` is `O(√t)` uniformly in `u ∈ [0,1]`
  (the analogue of `UniformSeeley`).
* `hT1` — **weighted Seeley for the degree-one side** `∂̄∂̄*` (nonzero spectrum, the trace
  `T¹_u = F1 u`), uniformly in `u`, with constant `κ¹(u) − Z¹(u)`,
  `κ¹(u) = ∫ f (⅓ c₁(ω) − ½ c₁(L,H_u))` (scalar Seeley of the Serre dual `ω ⊗ L⁻¹`).
* `hduh` — the **line Duhamel identity** `θ₁(t) − θ₀(t) = t V'(t)`, `V = ∫₀¹ (T¹_u − T⁰_u + Z⁰)`
  (`ForwardDeligneLineAnomalyCore`, from `λ' = ⟨f∂̄e,∂̄e⟩ − λ⟨fe,e⟩`), and `V → 0` at `∞`.
* `hL2` — the integrated L² variation `Δ log‖t‖²_{L²} = ∫₀¹ (Z⁰ − Z¹)` (Jacobi's formula,
  `ForwardDeligneLineAnomalyGram`, applied to the H⁰/H¹ Gram matrices).
-/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped InnerProductSpace Topology

namespace ArithCoh.Archimedean

set_option synthInstance.maxHeartbeats 400000

open ArithCoh.Jorgenson.ZetaContinuity ArithCoh.Jorgenson.PolyakovSurface
  ArithCoh.Jorgenson.DeligneLineAnomaly

/-! ### Dominated convergence for `u`-uniform two-term expansions -/

theorem tendsto_integral_of_uniform_twoTerm {F : ℝ → ℝ → ℝ} {a c : ℝ → ℝ} {τ B : ℝ}
    (hτ : 0 < τ) (hF : ∀ t, 0 < t → IntervalIntegrable (fun u => F u t) volume 0 1)
    (ha : IntervalIntegrable a volume 0 1) (hc : IntervalIntegrable c volume 0 1)
    (hR : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, 0 < t → t ≤ τ → |F u t - a u / t - c u| ≤ B * Real.sqrt t) :
    Tendsto (fun t => (∫ u in (0 : ℝ)..1, F u t) - (∫ u in (0 : ℝ)..1, a u) / t) (𝓝[>] 0)
      (𝓝 (∫ u in (0 : ℝ)..1, c u)) := by
  have hs : Tendsto (fun t : ℝ => B * Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuous_sqrt.tendsto 0).const_mul B).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hs
  filter_upwards [Ioc_mem_nhdsGT hτ] with t ht
  have ht0 : 0 < t := ht.1
  have hat : IntervalIntegrable (fun u => a u / t) volume 0 1 := ha.div_const t
  have heq : (∫ u in (0 : ℝ)..1, F u t) - (∫ u in (0 : ℝ)..1, a u) / t -
      ∫ u in (0 : ℝ)..1, c u = ∫ u in (0 : ℝ)..1, (F u t - a u / t - c u) := by
    rw [intervalIntegral.integral_sub ((hF t ht0).sub hat) hc,
      intervalIntegral.integral_sub (hF t ht0) hat, intervalIntegral.integral_div]
  rw [heq]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := B * Real.sqrt t) (f := fun u => F u t - a u / t - c u) (fun u hu => by
      rw [Real.norm_eq_abs]
      rw [uIoc_of_le zero_le_one] at hu
      exact hR u ⟨hu.1.le, hu.2⟩ t ht0 ht.2)
  simpa using h

variable {K : Type} [Field K] [NumberField K]
  {C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (genericFibreMap C)}
  {L : C.X.Modules}

local instance lineAnomalyActualPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-- The zero-mode-removed heat trace of the actual Laplacian of `(A, H_u)`. -/
def ComplexFibreSmoothWeight.linePositiveTrace (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u t : ℝ) : ℝ :=
  positiveTrace (complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A
    (W.lineMetric H u)) t

local notation "TT" => complexFibreIntegratedHeatTwoTermExpansion C σ hSmooth L P A

/-! ### The Mellin step on `X_σ` -/

/-- **Variation of the actual log-determinant along `H_u = e^{uf}H`**, given a Duhamel potential.
Also: the leading coefficients satisfy `b₁ − b₀ = −w` and the constant heat coefficients agree. -/
theorem ComplexFibreSmoothWeight.logDet_lineMetric (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (V V' : ℝ → ℝ) {w v₀ Vinf : ℝ}
    (duhamel : ∀ t, 0 < t →
      W.linePositiveTrace P A H 1 t - W.linePositiveTrace P A H 0 t = t * V' t)
    (hderiv : ∀ t, 0 < t → HasDerivAt V (V' t) t)
    (hzero : Tendsto (fun t => V t - w / t) (𝓝[>] 0) (𝓝 v₀))
    (hinf : Tendsto V atTop (𝓝 Vinf)) :
    Real.log (complexFibreIntegratedZetaDeterminant C σ hSmooth L P A (W.lineMetric H 1)) -
        Real.log (complexFibreIntegratedZetaDeterminant C σ hSmooth L P A H) = v₀ - Vinf ∧
      (TT (W.lineMetric H 1)).leading - (TT H).leading = -w ∧
      (TT (W.lineMetric H 1)).constantTerm = (TT H).constantTerm := by
  set H₁ := W.lineMetric H 1
  set H₀ := W.lineMetric H 0
  have h0 : H₀ = H := W.lineMetric_zero H
  obtain ⟨i₁, e₁⟩ := complexFibreIntegratedZetaDeterminant_log_eq_derivValue P H₁ A
  obtain ⟨i₀, e₀⟩ := complexFibreIntegratedZetaDeterminant_log_eq_derivValue P H₀ A
  have hN : complexFibreZeroModeCount P H₁ A = complexFibreZeroModeCount P H₀ A := by
    unfold complexFibreZeroModeCount
    rw [W.zeroModeCount_lineMetric P A H 1, W.zeroModeCount_lineMetric P A H 0]
  set E₁ := TT H₁
  set E₀ := TT H₀
  have hτ : 0 < min E₁.time E₀.time := lt_min E₁.time_pos E₀.time_pos
  have hexp : ∀ t, 0 < t → t ≤ min E₁.time E₀.time →
      |(W.linePositiveTrace P A H 1 t - W.linePositiveTrace P A H 0 t) -
        (E₁.leading - E₀.leading) / t -
        ((E₁.constantTerm - complexFibreZeroModeCount P H₁ A) -
          (E₀.constantTerm - complexFibreZeroModeCount P H₀ A))| ≤
        (E₁.errorConstant + E₀.errorConstant) * t ^ (1 / (2 : ℝ)) := by
    intro t ht htτ
    have r₁ := E₁.remainder t ht (htτ.trans (min_le_left _ _))
    have r₀ := E₀.remainder t ht (htτ.trans (min_le_right _ _))
    simp only [E₁, E₀, complexFibreIntegratedHeatTwoTermExpansion_exponent] at r₁ r₀
    have heq : (W.linePositiveTrace P A H 1 t - W.linePositiveTrace P A H 0 t) -
        (E₁.leading - E₀.leading) / t -
        ((E₁.constantTerm - complexFibreZeroModeCount P H₁ A) -
          (E₀.constantTerm - complexFibreZeroModeCount P H₀ A)) =
        (HeatZetaBridge.spectralTrace (complexFibreIntegratedResolventBasisLaplacianEigenvalue
            C σ hSmooth L P A H₁) t - E₁.leading / t - E₁.constantTerm) -
        (HeatZetaBridge.spectralTrace (complexFibreIntegratedResolventBasisLaplacianEigenvalue
            C σ hSmooth L P A H₀) t - E₀.leading / t - E₀.constantTerm) := by
      simp only [ComplexFibreSmoothWeight.linePositiveTrace, positiveTrace]
      unfold complexFibreZeroModeCount
      ring
    rw [heq]
    refine (abs_sub _ _).trans ?_
    rw [add_mul]
    exact add_le_add r₁ r₀
  obtain ⟨hb, hc, hlog⟩ := logDet_line_variation i₁ i₀ hτ (by norm_num : (0 : ℝ) < 1 / 2) hexp
    (by simpa [ComplexFibreSmoothWeight.linePositiveTrace] using duhamel) hderiv hzero hinf
  rw [← h0]
  refine ⟨?_, ?_, ?_⟩
  · rw [e₁, e₀]
    simpa [ComplexFibreSmoothWeight.linePositiveTrace] using hlog
  · exact hb
  · rw [hN] at hc; linarith

/-! ### The integrated anomaly of `log det'` from the heat coefficients -/

/-- **Integrated form of `d/du log det'_u`.** Let `F1 u t` be the degree-one weighted trace
`T¹_u(t) = ∑_{λ>0} e^{-tλ}⟨f ∂̄e, ∂̄e⟩_u/λ` and `Z⁰`, `Z¹` the zero-mode traces. Under the
`u`-uniform Seeley expansions of `T⁰_u` (proved for each fixed `u`: `seeley_lineMetric`) and of
`T¹_u`, and the line Duhamel identity for `V = ∫₀¹ (T¹_u − (T⁰_u − Z⁰))`,
`log det'(H₁) − log det'(H) = ∫₀¹ ((κ¹ − Z¹) − (κ⁰ − Z⁰))`. -/
theorem ComplexFibreSmoothWeight.logDet_lineMetric_seeley
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (F1 : ℝ → ℝ → ℝ) (Z0 Z1 : ℝ → ℝ) (a1 : ℝ)
    (V' : ℝ → ℝ)
    (hZ0 : IntervalIntegrable Z0 volume 0 1) (hZ1 : IntervalIntegrable Z1 volume 0 1)
    (hF1i : ∀ t, 0 < t → IntervalIntegrable (fun u => F1 u t) volume 0 1)
    (hT0i : ∀ t, 0 < t → IntervalIntegrable (fun u => W.lineWeightedHeat P A H t u) volume 0 1)
    (hT0 : ∃ τ > 0, ∃ B, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, 0 < t → t ≤ τ →
      |W.lineWeightedHeat P A H t u -
        (complexFibreWeightedHeatAreaIntegral C σ hSmooth L P A (W.charts P)).re / Real.pi / t -
        kappa0 (W.pfL P H) (W.pfd P) (W.pfω P A) u| ≤ B * Real.sqrt t)
    (hT1 : ∃ τ > 0, ∃ B, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, 0 < t → t ≤ τ →
      |F1 u t - a1 / t - (kappa1 (W.pfL P H) (W.pfd P) (W.pfω P A) u - Z1 u)| ≤ B * Real.sqrt t)
    (hduh : ∀ t, 0 < t →
      W.linePositiveTrace P A H 1 t - W.linePositiveTrace P A H 0 t = t * V' t)
    (hderiv : ∀ t, 0 < t → HasDerivAt
      (fun s => ∫ u in (0 : ℝ)..1, (F1 u s - (W.lineWeightedHeat P A H s u - Z0 u))) (V' t) t)
    (hinf : Tendsto (fun s => ∫ u in (0 : ℝ)..1, (F1 u s - (W.lineWeightedHeat P A H s u - Z0 u)))
      atTop (𝓝 0)) :
    Real.log (complexFibreIntegratedZetaDeterminant C σ hSmooth L P A (W.lineMetric H 1)) -
        Real.log (complexFibreIntegratedZetaDeterminant C σ hSmooth L P A H) =
      ∫ u in (0 : ℝ)..1, ((kappa1 (W.pfL P H) (W.pfd P) (W.pfω P A) u - Z1 u) -
        (kappa0 (W.pfL P H) (W.pfd P) (W.pfω P A) u - Z0 u)) := by
  set a0 := (complexFibreWeightedHeatAreaIntegral C σ hSmooth L P A (W.charts P)).re / Real.pi
  set k0 := kappa0 (W.pfL P H) (W.pfd P) (W.pfω P A)
  set k1 := kappa1 (W.pfL P H) (W.pfd P) (W.pfω P A)
  obtain ⟨τ0, hτ0, B0, hB0⟩ := hT0
  obtain ⟨τ1, hτ1, B1, hB1⟩ := hT1
  have hk0 : Continuous k0 := by
    simp only [k0]; unfold kappa0; fun_prop
  have hk1 : Continuous k1 := by
    simp only [k1]; unfold kappa1; fun_prop
  -- the integrand `F u t = T¹ − (T⁰ − Z⁰)` has a uniform two-term expansion
  have hR : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, 0 < t → t ≤ min τ0 τ1 →
      |(F1 u t - (W.lineWeightedHeat P A H t u - Z0 u)) - (fun _ => a1 - a0) u / t -
        ((k1 u - Z1 u) - (k0 u - Z0 u))| ≤ (B1 + B0) * Real.sqrt t := by
    intro u hu t ht htτ
    have r1 := hB1 u hu t ht (htτ.trans (min_le_right _ _))
    have r0 := hB0 u hu t ht (htτ.trans (min_le_left _ _))
    have heq : (F1 u t - (W.lineWeightedHeat P A H t u - Z0 u)) - (a1 - a0) / t -
        ((k1 u - Z1 u) - (k0 u - Z0 u)) =
        (F1 u t - a1 / t - (k1 u - Z1 u)) - (W.lineWeightedHeat P A H t u - a0 / t - k0 u) := by
      ring
    simp only
    rw [heq, add_mul]
    exact (abs_sub _ _).trans (add_le_add r1 r0)
  have hFi : ∀ t, 0 < t → IntervalIntegrable
      (fun u => F1 u t - (W.lineWeightedHeat P A H t u - Z0 u)) volume 0 1 :=
    fun t ht => (hF1i t ht).sub ((hT0i t ht).sub hZ0)
  have hlim := tendsto_integral_of_uniform_twoTerm (lt_min hτ0 hτ1) hFi
    (intervalIntegrable_const (c := a1 - a0))
    (((hk1.intervalIntegrable 0 1).sub hZ1).sub ((hk0.intervalIntegrable 0 1).sub hZ0)) hR
  have h := W.logDet_lineMetric P A H _ V' hduh hderiv hlim hinf
  rw [h.1, sub_zero]

/-! ### The torsion anomaly of the spectral (Quillen) norm -/

local notation "DetH" => ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A H

/-- `2 log ‖t‖_{spectral} = log ‖t‖²_{L²} − log det'`. -/
theorem two_log_spectralNorm {H' : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L}
    {t : ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A H'} (ht : t ≠ 0) :
    2 * Real.log (complexFibreIntegratedCohomologySpectralNorm C σ hSmooth L P A H' t) =
      Real.log (complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A H' t ^ 2) -
        Real.log (complexFibreIntegratedZetaDeterminant C σ hSmooth L P A H') := by
  have hl : 0 < complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A H' t :=
    lt_of_le_of_ne (complexFibreIntegratedCohomologyDeterminantNorm_nonneg C σ hSmooth L P A H' t)
      (fun h => ht ((complexFibreIntegratedCohomologyDeterminantNorm_eq_zero
        C σ hSmooth L P A H' t).mp h.symm))
  unfold complexFibreIntegratedCohomologySpectralNorm complexFibreIntegratedCohomologySpectralLogScale
  rw [Real.log_mul hl.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow,
    complexFibreIntegratedFullOneZetaDeterminant_eq_degreeZero]
  push_cast
  ring

/-- **The torsion (Quillen) anomaly on `X_σ` for `H ↦ e^f H`.** With the hypotheses of
`logDet_lineMetric_seeley` and the L² variation `Δ log‖t‖²_{L²} = ∫₀¹ (Z⁰ − Z¹)`:
`2 (log‖t‖_{spectral,H₁} − log‖t‖_{spectral,H}) = ½∫f (c₁(L,H) + c₁(L,H₁)) − ½∫ f c₁(ω)`
(`= ½(pfL + (pfL + pfd)) − ½ pfω`). The zero-mode traces cancel. -/
theorem ComplexFibreSmoothWeight.spectralNorm_lineMetric_anomaly
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (F1 : ℝ → ℝ → ℝ) (Z0 Z1 : ℝ → ℝ) (a1 : ℝ)
    (V' : ℝ → ℝ)
    (hZ0 : IntervalIntegrable Z0 volume 0 1) (hZ1 : IntervalIntegrable Z1 volume 0 1)
    (hF1i : ∀ t, 0 < t → IntervalIntegrable (fun u => F1 u t) volume 0 1)
    (hT0i : ∀ t, 0 < t → IntervalIntegrable (fun u => W.lineWeightedHeat P A H t u) volume 0 1)
    (hT0 : ∃ τ > 0, ∃ B, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, 0 < t → t ≤ τ →
      |W.lineWeightedHeat P A H t u -
        (complexFibreWeightedHeatAreaIntegral C σ hSmooth L P A (W.charts P)).re / Real.pi / t -
        kappa0 (W.pfL P H) (W.pfd P) (W.pfω P A) u| ≤ B * Real.sqrt t)
    (hT1 : ∃ τ > 0, ∃ B, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, 0 < t → t ≤ τ →
      |F1 u t - a1 / t - (kappa1 (W.pfL P H) (W.pfd P) (W.pfω P A) u - Z1 u)| ≤ B * Real.sqrt t)
    (hduh : ∀ t, 0 < t →
      W.linePositiveTrace P A H 1 t - W.linePositiveTrace P A H 0 t = t * V' t)
    (hderiv : ∀ t, 0 < t → HasDerivAt
      (fun s => ∫ u in (0 : ℝ)..1, (F1 u s - (W.lineWeightedHeat P A H s u - Z0 u))) (V' t) t)
    (hinf : Tendsto (fun s => ∫ u in (0 : ℝ)..1, (F1 u s - (W.lineWeightedHeat P A H s u - Z0 u)))
      atTop (𝓝 0))
    {t : DetH} (ht : t ≠ 0)
    {t₁ : ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A (W.lineMetric H 1)}
    (ht₁ : t₁ ≠ 0)
    (hL2 : Real.log (complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A
          (W.lineMetric H 1) t₁ ^ 2) -
        Real.log (complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A H t ^ 2) =
      ∫ u in (0 : ℝ)..1, (Z0 u - Z1 u)) :
    2 * (Real.log (complexFibreIntegratedCohomologySpectralNorm C σ hSmooth L P A
          (W.lineMetric H 1) t₁) -
        Real.log (complexFibreIntegratedCohomologySpectralNorm C σ hSmooth L P A H t)) =
      (W.pfL P H + (W.pfL P H + W.pfd P)) / 2 - W.pfω P A / 2 := by
  have hdet := W.logDet_lineMetric_seeley P A H F1 Z0 Z1 a1 V' hZ0 hZ1 hF1i hT0i hT0 hT1 hduh
    hderiv hinf
  have hQ := quillen_anomaly hZ0 hZ1 hdet hL2
  rw [mul_sub, two_log_spectralNorm P A ht₁, two_log_spectralNorm P A ht, ← hQ]
  ring

open ArithCoh.Jorgenson.DeligneAnomaly in
/-- **The instance of `bgsTwelve` now proved (modulo the stated analytic inputs).** In any
curve-forms calculus `T` on `X_σ` in which `∫ f c₁(L,H)`, `∫ f ddc f` and `∫ f c₁(ω)` are the
chart integrals `pfL`, `pfd`, `pfω`, the spectral (Quillen) torsion norm satisfies the BGS
balance input of `ForwardDeligneAnomalyBalance`:
`12 · (2 Δ log ‖t‖_{spectral}) = T.bgsTwelve (c₁(ω), 0) (c₁(L,H), f)`
(`ω` fixed, `‖·‖_L ↦ ‖·‖_L e^{f/2}`, i.e. log squared lengths move by `f`). -/
theorem ComplexFibreSmoothWeight.spectralNorm_lineMetric_bgsTwelve
    (W : ComplexFibreSmoothWeight C σ hSmooth L) {Fun Ω : Type*} [AddCommGroup Fun]
    [AddCommGroup Ω] (T : CurveForms ℝ Fun Ω) (cω cL : Ω) (fT : Fun)
    (hpL : T.pair fT cL = W.pfL P H) (hpd : T.pair fT (T.ddc fT) = W.pfd P)
    (hpω : T.pair fT cω = W.pfω P A)
    (F1 : ℝ → ℝ → ℝ) (Z0 Z1 : ℝ → ℝ) (a1 : ℝ) (V' : ℝ → ℝ)
    (hZ0 : IntervalIntegrable Z0 volume 0 1) (hZ1 : IntervalIntegrable Z1 volume 0 1)
    (hF1i : ∀ t, 0 < t → IntervalIntegrable (fun u => F1 u t) volume 0 1)
    (hT0i : ∀ t, 0 < t → IntervalIntegrable (fun u => W.lineWeightedHeat P A H t u) volume 0 1)
    (hT0 : ∃ τ > 0, ∃ B, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, 0 < t → t ≤ τ →
      |W.lineWeightedHeat P A H t u -
        (complexFibreWeightedHeatAreaIntegral C σ hSmooth L P A (W.charts P)).re / Real.pi / t -
        kappa0 (W.pfL P H) (W.pfd P) (W.pfω P A) u| ≤ B * Real.sqrt t)
    (hT1 : ∃ τ > 0, ∃ B, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, 0 < t → t ≤ τ →
      |F1 u t - a1 / t - (kappa1 (W.pfL P H) (W.pfd P) (W.pfω P A) u - Z1 u)| ≤ B * Real.sqrt t)
    (hduh : ∀ t, 0 < t →
      W.linePositiveTrace P A H 1 t - W.linePositiveTrace P A H 0 t = t * V' t)
    (hderiv : ∀ t, 0 < t → HasDerivAt
      (fun s => ∫ u in (0 : ℝ)..1, (F1 u s - (W.lineWeightedHeat P A H s u - Z0 u))) (V' t) t)
    (hinf : Tendsto (fun s => ∫ u in (0 : ℝ)..1, (F1 u s - (W.lineWeightedHeat P A H s u - Z0 u)))
      atTop (𝓝 0))
    {t : DetH} (ht : t ≠ 0)
    {t₁ : ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A (W.lineMetric H 1)}
    (ht₁ : t₁ ≠ 0)
    (hL2 : Real.log (complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A
          (W.lineMetric H 1) t₁ ^ 2) -
        Real.log (complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A H t ^ 2) =
      ∫ u in (0 : ℝ)..1, (Z0 u - Z1 u)) :
    12 * (2 * (Real.log (complexFibreIntegratedCohomologySpectralNorm C σ hSmooth L P A
          (W.lineMetric H 1) t₁) -
        Real.log (complexFibreIntegratedCohomologySpectralNorm C σ hSmooth L P A H t))) =
      T.bgsTwelve (cω, 0) (cL, fT) := by
  refine quillen_anomaly_bgsTwelve T cω cL fT ?_
  rw [W.spectralNorm_lineMetric_anomaly P A H F1 Z0 Z1 a1 V' hZ0 hZ1 hF1i hT0i hT0 hT1 hduh
    hderiv hinf ht ht₁ hL2, hpL, hpd, hpω]

end ArithCoh.Archimedean
