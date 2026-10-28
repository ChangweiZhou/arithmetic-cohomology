module

public import RequestProject.Jorgenson.ForwardDeligneLineAnomalySerre
public import RequestProject.Jorgenson.ForwardDeligneLineAnomalyZeroModes

/-!
# The BGS torsion anomaly for `H ↦ e^f H` on `X_σ`: final assembly

* `log_l2Norm_sq_lineMetric_sub`: **variation of the actual L² determinant metric**
  `Δ log‖t‖²_{L²} = ∫₀¹ Z_L − (log det G¹_{H₁}(γ) − log det G¹_H(γ))`: the `H⁰` half is the
  Polyakov zero-mode term (`integral_zeroModeTrace_eq_h0Gram`), the `H¹` half is the variation
  of the Gram determinant of a fixed basis `γ` of `H¹` (harmonic representatives).
* `spectralNorm_lineMetric_final`, `spectralNorm_lineMetric_final_bgsTwelve`: the BGS anomaly
  of the spectral (Quillen) norm and its `bgsTwelve` instance, from
  - `UniformSeeley` for the conformal families of `L` and of its Serre dual `L'`;
  - the Serre-dual realization `LineSerreDual` (determinant and chart-curvature identities);
  - the Serre isometry `H¹(L) ≅ H⁰(L')^*` on Gram determinants (`hH1`):
    `log det G¹_{H₁}(γ) − log det G¹_H(γ) = log det G⁰_{L',1}(β') − log det G⁰_{L',0}(β')`.
-/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped InnerProductSpace Topology

namespace ArithCoh.Archimedean

set_option synthInstance.maxHeartbeats 400000

open ArithCoh.Jorgenson.DeligneLineAnomaly

variable {K : Type} [Field K] [NumberField K]
  {C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (genericFibreMap C)}
  {L : C.X.Modules}

local instance lineAnomalyFinalPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "IH0" => ComplexFibreIntegratedH0 C σ hSmooth L P A H
local notation "IH1" => ComplexFibreIntegratedH1 C σ hSmooth L P A H

theorem aux_final (n1 n0 d1 d0 ZL ZL' g a b c : ℝ)
    (hdet : d1 - d0 = ZL - ZL' + (c / 2 - (a + (a + b)) / 2)) (hL2 : n1 - n0 = ZL - g)
    (hg : g = ZL') : (n1 - d1) - (n0 - d0) = (a + (a + b)) / 2 - c / 2 := by
  subst hg; linarith

theorem aux_sub_sub (c a b x y : ℝ) : (c + a - x) - (c + b - y) = (a - b) - (x - y) := by ring

/-- The L² norm in fixed bases at an arbitrary metric `H'`:
`‖t‖² = |coord t|² · det G⁰(β) / det G¹(γ)`. -/
theorem l2Norm_sq_gram (H' : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (β : Module.Basis (Fin (Module.finrank ℂ (ComplexFibreIntegratedH0 C σ hSmooth L P A H'))) ℂ
      (ComplexFibreIntegratedH0 C σ hSmooth L P A H'))
    (γ : Module.Basis (Fin (Module.finrank ℂ (ComplexFibreIntegratedH1 C σ hSmooth L P A H'))) ℂ
      (ComplexFibreIntegratedH1 C σ hSmooth L P A H'))
    (t : ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A H') :
    complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A H' t ^ 2 =
      ‖ArithCoh.FiniteHermitian.detLineCoordinate β γ t‖ ^ 2 *
        ((gram (V := ComplexFibreIntegratedH0 C σ hSmooth L P A H') β).det.re /
          (gram (V := ComplexFibreIntegratedH1 C σ hSmooth L P A H') γ).det.re) := by
  unfold complexFibreIntegratedCohomologyDeterminantNorm
  conv_lhs => rw [← ArithCoh.FiniteHermitian.detLineVector_reconstruct β γ t]
  rw [ArithCoh.FiniteHermitian.detLineNorm_smul, mul_pow, detLineNorm_detLineVector_sq]

theorem log_l2Norm_sq_gram (H' : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (β : Module.Basis (Fin (Module.finrank ℂ (ComplexFibreIntegratedH0 C σ hSmooth L P A H'))) ℂ
      (ComplexFibreIntegratedH0 C σ hSmooth L P A H'))
    (γ : Module.Basis (Fin (Module.finrank ℂ (ComplexFibreIntegratedH1 C σ hSmooth L P A H'))) ℂ
      (ComplexFibreIntegratedH1 C σ hSmooth L P A H'))
    {t : ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A H'} (ht : t ≠ 0) :
    Real.log (complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A H' t ^ 2) =
      Real.log (‖ArithCoh.FiniteHermitian.detLineCoordinate β γ t‖ ^ 2) +
        Real.log (gram (V := ComplexFibreIntegratedH0 C σ hSmooth L P A H') β).det.re -
        Real.log (gram (V := ComplexFibreIntegratedH1 C σ hSmooth L P A H') γ).det.re := by
  have hc : ArithCoh.FiniteHermitian.detLineCoordinate β γ t ≠ 0 := by
    intro h
    apply ht
    rw [← ArithCoh.FiniteHermitian.detLineVector_reconstruct β γ t, h, zero_smul]
  have h0 := det_gram_basis_pos
    (complexFibreIntegratedH0OrthonormalBasis C σ hSmooth L P A H') β
  have h1 := det_gram_basis_pos
    (complexFibreIntegratedH1OrthonormalBasis C σ hSmooth L P A H') γ
  have hc2 : 0 < ‖ArithCoh.FiniteHermitian.detLineCoordinate β γ t‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr hc) 2
  rw [l2Norm_sq_gram, Real.log_mul hc2.ne' (div_pos h0 h1).ne', Real.log_div h0.ne' h1.ne']
  ring

/-- `0 < ‖t‖_{L², H_u}` for `t ≠ 0` (the determinant line does not depend on the metric). -/
theorem ComplexFibreSmoothWeight.l2Norm_lineMetric_pos (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) (β : Module.Basis (Fin (Module.finrank ℂ IH0)) ℂ IH0)
    (γ : Module.Basis (Fin (Module.finrank ℂ IH1)) ℂ IH1)
    {t : ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A H} (ht : t ≠ 0) :
    0 < complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A (W.lineMetric H u) t := by
  have h := W.log_l2Norm_sq_lineMetric P A H u β γ ht
  have hnn := complexFibreIntegratedCohomologyDeterminantNorm_nonneg C σ hSmooth L P A
    (W.lineMetric H u) t
  rcases hnn.lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have hc : ArithCoh.FiniteHermitian.detLineCoordinate β γ t ≠ 0 := by
      intro h'
      apply ht
      rw [← ArithCoh.FiniteHermitian.detLineVector_reconstruct β γ t, h', zero_smul]
    have h0 : 0 < (W.h0Gram P A H β u).det.re := by
      rw [← W.gram_h0_lineMetric P A H β u]
      exact det_gram_basis_pos
        (complexFibreIntegratedH0OrthonormalBasis C σ hSmooth L P A (W.lineMetric H u)) β
    have h1 := det_gram_basis_pos
      (complexFibreIntegratedH1OrthonormalBasis C σ hSmooth L P A (W.lineMetric H u)) γ
    have hsq : complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A
        (W.lineMetric H u) t ^ 2 = 0 := by rw [← heq]; ring
    have hc2 : 0 < ‖ArithCoh.FiniteHermitian.detLineCoordinate β γ t‖ ^ 2 :=
      pow_pos (norm_pos_iff.mpr hc) 2
    rw [hsq, Real.log_zero] at h
    -- the right side is the log of a positive number whose square-norm product is the norm
    have hnorm : complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A
        (W.lineMetric H u) t ^ 2 = ‖ArithCoh.FiniteHermitian.detLineCoordinate β γ t‖ ^ 2 *
          ((W.h0Gram P A H β u).det.re /
            (gram (V := ComplexFibreIntegratedH1 C σ hSmooth L P A (W.lineMetric H u)) γ).det.re) := by
      unfold complexFibreIntegratedCohomologyDeterminantNorm
      conv_lhs => rw [← ArithCoh.FiniteHermitian.detLineVector_reconstruct β γ t]
      rw [ArithCoh.FiniteHermitian.detLineNorm_smul, mul_pow, detLineNorm_detLineVector_sq
        (complexFibreIntegratedH0OrthonormalBasis C σ hSmooth L P A (W.lineMetric H u))
        (complexFibreIntegratedH1OrthonormalBasis C σ hSmooth L P A (W.lineMetric H u)) β γ]
      rfl
    rw [hsq] at hnorm
    have := mul_pos hc2 (div_pos h0 h1)
    exact (ne_of_lt this) hnorm

/-- `2 log ‖t‖_{spectral} = log ‖t‖²_{L²} − log det'` (positivity form). -/
theorem two_log_spectralNorm_of_pos {H' : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L}
    {t : ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A H'}
    (hl : 0 < complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A H' t) :
    2 * Real.log (complexFibreIntegratedCohomologySpectralNorm C σ hSmooth L P A H' t) =
      Real.log (complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A H' t ^ 2) -
        Real.log (complexFibreIntegratedZetaDeterminant C σ hSmooth L P A H') := by
  unfold complexFibreIntegratedCohomologySpectralNorm complexFibreIntegratedCohomologySpectralLogScale
  rw [Real.log_mul hl.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow,
    complexFibreIntegratedFullOneZetaDeterminant_eq_degreeZero]
  push_cast
  ring

/-- **Variation of the actual L² determinant metric along `H_u = e^{uf}H`**
(`β`, `γ` fixed bases of `H⁰`, `H¹`): `Δ log‖t‖²_{L²} = ∫₀¹ Z_L − Δ log det G¹(γ)`. -/
theorem ComplexFibreSmoothWeight.log_l2Norm_sq_lineMetric_sub
    (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (β : Module.Basis (Fin (Module.finrank ℂ IH0)) ℂ IH0)
    (γ : Module.Basis (Fin (Module.finrank ℂ IH1)) ℂ IH1)
    {t : ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A H} (ht : t ≠ 0) :
    Real.log (complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A
          (W.lineMetric H 1) t ^ 2) -
        Real.log (complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A H t ^ 2) =
      (∫ u in (0 : ℝ)..1, W.zeroModeTrace P A H u) -
        (Real.log (gram (V := ComplexFibreIntegratedH1 C σ hSmooth L P A (W.lineMetric H 1))
            γ).det.re -
          Real.log (gram (V := IH1) γ).det.re) := by
  have h0 : W.h0Gram P A H β 0 = gram (V := IH0) β := by
    ext i j
    simp only [ComplexFibreSmoothWeight.h0Gram, W.lineMetric_zero, Matrix.of_apply]
    rfl
  rw [W.log_l2Norm_sq_lineMetric P A H 1 β γ ht, log_l2Norm_sq_gram P A H β γ ht,
    W.integral_zeroModeTrace_eq_h0Gram P A H β, h0]
  exact aux_sub_sub _ _ _ _ _

/-- **The torsion anomaly for `H ↦ e^f H` (final form).** -/
theorem ComplexFibreSmoothWeight.spectralNorm_lineMetric_final
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (S : LineSerreDual P A H W)
    (hU : W.UniformSeeley P A H) (hU' : S.W'.UniformSeeley S.P' S.A' S.H')
    (β : Module.Basis (Fin (Module.finrank ℂ IH0)) ℂ IH0)
    (γ : Module.Basis (Fin (Module.finrank ℂ IH1)) ℂ IH1)
    (β' : Module.Basis (Fin (Module.finrank ℂ (ComplexFibreIntegratedH0 C σ hSmooth S.L' S.P' S.A'
      S.H'))) ℂ (ComplexFibreIntegratedH0 C σ hSmooth S.L' S.P' S.A' S.H'))
    (hH1 : Real.log (gram (V := ComplexFibreIntegratedH1 C σ hSmooth L P A (W.lineMetric H 1))
            γ).det.re - Real.log (gram (V := IH1) γ).det.re =
        Real.log (S.W'.h0Gram S.P' S.A' S.H' β' 1).det.re -
          Real.log (S.W'.h0Gram S.P' S.A' S.H' β' 0).det.re)
    {t : ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A H} (ht : t ≠ 0)
    (u : ℝ) (hu : u = 1) :
    2 * (Real.log (complexFibreIntegratedCohomologySpectralNorm C σ hSmooth L P A
          (W.lineMetric H u) t) -
        Real.log (complexFibreIntegratedCohomologySpectralNorm C σ hSmooth L P A H t)) =
      (W.pfL P H + (W.pfL P H + W.pfd P)) / 2 - W.pfω P A / 2 := by
  have hl1 := W.l2Norm_lineMetric_pos P A H u β γ ht
  have hl0 : 0 < complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A H t :=
    lt_of_le_of_ne (complexFibreIntegratedCohomologyDeterminantNorm_nonneg C σ hSmooth L P A H t)
      (fun h => ht ((complexFibreIntegratedCohomologyDeterminantNorm_eq_zero
        C σ hSmooth L P A H t).mp h.symm))
  have hdet := W.logDet_lineMetric_serre P A H S hU hU'
  rw [integral_kappa1_sub_kappa0] at hdet
  have e1 := two_log_spectralNorm_of_pos P A hl1
  have e0 := two_log_spectralNorm_of_pos P A hl0
  have hU1 := W.log_l2Norm_sq_lineMetric P A H u β γ ht
  subst hu
  have hL2 := W.log_l2Norm_sq_lineMetric_sub P A H β γ ht
  have hZ := S.W'.integral_zeroModeTrace_eq_h0Gram S.P' S.A' S.H' β'
  have h0n := log_l2Norm_sq_gram P A H β γ ht
  clear hU1 h0n
  rw [mul_sub, e1, e0]
  exact aux_final _ _ _ _ _ _ _ _ _ _ hdet hL2 (hH1.trans hZ.symm)

open ArithCoh.Jorgenson.DeligneAnomaly in
/-- **The proved instance of `bgsTwelve`** (inputs: `UniformSeeley` for `L` and its Serre dual,
the Serre-dual realization, the Serre isometry on `H¹`): for `‖·‖_L ↦ ‖·‖_L e^{f/2}` (log
squared lengths move by `f`), `ω` fixed,
`12 · (2 Δ log ‖t‖_{spectral}) = T.bgsTwelve (c₁(ω), 0) (c₁(L,H), f)`. -/
theorem ComplexFibreSmoothWeight.spectralNorm_lineMetric_final_bgsTwelve
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (S : LineSerreDual P A H W)
    (hU : W.UniformSeeley P A H) (hU' : S.W'.UniformSeeley S.P' S.A' S.H')
    {Fun Ω : Type*} [AddCommGroup Fun] [AddCommGroup Ω] (T : CurveForms ℝ Fun Ω) (cω cL : Ω)
    (fT : Fun) (hpL : T.pair fT cL = W.pfL P H) (hpd : T.pair fT (T.ddc fT) = W.pfd P)
    (hpω : T.pair fT cω = W.pfω P A)
    (β : Module.Basis (Fin (Module.finrank ℂ IH0)) ℂ IH0)
    (γ : Module.Basis (Fin (Module.finrank ℂ IH1)) ℂ IH1)
    (β' : Module.Basis (Fin (Module.finrank ℂ (ComplexFibreIntegratedH0 C σ hSmooth S.L' S.P' S.A'
      S.H'))) ℂ (ComplexFibreIntegratedH0 C σ hSmooth S.L' S.P' S.A' S.H'))
    (hH1 : Real.log (gram (V := ComplexFibreIntegratedH1 C σ hSmooth L P A (W.lineMetric H 1))
            γ).det.re -
          Real.log (gram (V := IH1) γ).det.re =
        Real.log (S.W'.h0Gram S.P' S.A' S.H' β' 1).det.re -
          Real.log (S.W'.h0Gram S.P' S.A' S.H' β' 0).det.re)
    {t : ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A H} (ht : t ≠ 0)
    (u : ℝ) (hu : u = 1) :
    12 * (2 * (Real.log (complexFibreIntegratedCohomologySpectralNorm C σ hSmooth L P A
          (W.lineMetric H u) t) -
        Real.log (complexFibreIntegratedCohomologySpectralNorm C σ hSmooth L P A H t))) =
      T.bgsTwelve (cω, 0) (cL, fT) := by
  refine quillen_anomaly_bgsTwelve T cω cL fT ?_
  rw [W.spectralNorm_lineMetric_final P A H S hU hU' β γ β' hH1 ht u hu, hpL, hpd, hpω]

/-! ### The derivative formula `d/du log det'_u` -/

/-- From an integrated formula `F u − F 0 = ∫₀^u c` with continuous `c`, `F' = c`. -/
theorem hasDerivAt_of_integral_formula {F c : ℝ → ℝ} (hF : ∀ u, F u - F 0 = ∫ s in (0 : ℝ)..u, c s)
    (hc : Continuous c) (u₀ : ℝ) : HasDerivAt F (c u₀) u₀ := by
  have hF' : F = fun u => F 0 + ∫ s in (0 : ℝ)..u, c s := by
    funext u; rw [← hF u]; ring
  rw [hF']
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add _

/-- **The derivative formula.** If along `H_u` the log-determinant satisfies the integrated
anomaly with integrand `(κ¹ − Z¹) − (κ⁰ − Z⁰)` (as proved on `[0,1]` by
`logDet_lineMetric_seeley` / `logDet_lineMetric_serre`, applied to the weights `u f`), then
`d/du log det'_u = ½∫f c₁(ω) − ∫ f c₁(L, H_u) + Z⁰(u) − Z¹(u)`
(`∫ f c₁(L,H_u) = pfL + u·pfd`). -/
theorem hasDerivAt_logDet_line {F Z0 Z1 : ℝ → ℝ} {pfL pfd pfω : ℝ} (hZ0 : Continuous Z0)
    (hZ1 : Continuous Z1)
    (hF : ∀ u, F u - F 0 = ∫ s in (0 : ℝ)..u,
      ((kappa1 pfL pfd pfω s - Z1 s) - (kappa0 pfL pfd pfω s - Z0 s))) (u₀ : ℝ) :
    HasDerivAt F (pfω / 2 - (pfL + u₀ * pfd) + Z0 u₀ - Z1 u₀) u₀ := by
  have hc : Continuous fun s => (kappa1 pfL pfd pfω s - Z1 s) - (kappa0 pfL pfd pfω s - Z0 s) := by
    unfold kappa0 kappa1; fun_prop
  have h := hasDerivAt_of_integral_formula hF hc u₀
  convert h using 1
  unfold kappa0 kappa1; ring

end ArithCoh.Archimedean
