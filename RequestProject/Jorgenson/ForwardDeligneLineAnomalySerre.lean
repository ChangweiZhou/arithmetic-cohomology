module

public import RequestProject.Jorgenson.ForwardDeligneLineAnomalyActual

/-!
# The line-metric anomaly from Polyakov twice and Serre duality

A change of the line metric `H ↦ e^f H` (area density `A` fixed) factors as
* the **conformal** change `(A, H) ↦ (e^f A, H)` of `L` (Polyakov on `L`), followed by
* the **energy-only** change `(e^f A, H) ↦ (A, e^f H)` (the mass density `A·H·e^f` is fixed,
  only the `∂̄`-energy is reweighted).

Under Serre duality (`∂̄∂̄*` on `L`-valued `(0,1)`-forms is, through the conjugate-linear Hodge
star, the scalar Laplacian of `L' = ω ⊗ L⁻¹` with the dual metric `(A H)⁻¹`, and
`∂̄*∂̄`, `∂̄∂̄*` have the same nonzero spectrum, `ForwardDeligneQuillenSpectralCore`), the
energy-only change of `L` is the **conformal** change `(A', H') ↦ (e^f A', H')` of `L'` run
backwards, `H' = (e^f A H)⁻¹` (the dual metric of both `(e^f A, H)` and `(A, e^f H)`).
Hence the actual `log det'` moves by **Polyakov for `L` minus Polyakov for `L'`**, both proved on
the branch (`polyakov_surface_V_curvature`, modulo `UniformSeeley`). The local terms combine to

  `log det'(A, e^f H) − log det'(A, H) = ∫₀¹ Z_L − ∫₀¹ Z_{L'} + ∫₀¹ (κ¹ − κ⁰)
                                       = ∫₀¹ Z_L − ∫₀¹ Z_{L'} + ½∫f c₁(ω) − ½∫ f(c₁(L,H)+c₁(L,H₁))`

(`logDet_lineMetric_serre`), which is exactly the heat-coefficient prediction of
`ForwardDeligneLineAnomalyCore` (the degree-one Seeley constant `κ¹` is the scalar constant of
`L'`). With the L² variation `Δ log‖t‖²_{L²} = ∫ Z_L − ∫ Z_{L'}` (Jacobi on `H⁰(L)`, and Serre
`H¹(L) ≅ H⁰(L')^*` isometrically), the zero-mode terms cancel and the **BGS anomaly** holds
(`spectralNorm_lineMetric_serre`, `spectralNorm_lineMetric_serre_bgsTwelve`).

## The Serre-dual realization (`LineSerreDual`) — the input kept as hypothesis
An actual line `L'` with partition `P'`, area density `A'`, metric `H'` and weight `W'` (same
function as `W`) such that
* `det_conformal`, `det_line`: the zeta determinants of `L` at `(e^f A, H)` and `(A, e^f H)` equal
  those of `L'` at `(e^f A', H')` and `(A', H')` (Serre/Hodge-star identification + spectral core);
* `curv`, `lap`: the chart integrals `∫ f K dµ` and `∑∫ fρΔ_eucl f` agree (partition independence);
* `lineLog`: `W_{log H'}(f) = 2∫fK dµ − W_{log H}(f) − ∑∫fρΔ_eucl f`, i.e.
  `c₁(L', H') = c₁(ω, A) − c₁(L, e^f H)` paired with `f` (`W_{log A} = −2∫fK dµ`).
This is what the Serre-dual line construction (`ForwardDeligneDualLine*`, in progress) supplies.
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

local instance lineAnomalySerrePointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-- **Serre-dual realization** of the line-metric change `H ↦ e^f H` (see the module doc):
the dual line `L' = ω ⊗ L⁻¹` with `A' ≙ A`, `H' = (e^f A H)⁻¹`, the weight `W' ≙ f`, the
determinant identities and the chart-curvature identities. -/
structure LineSerreDual (W : ComplexFibreSmoothWeight C σ hSmooth L) where
  L' : C.X.Modules
  P' : ComplexFibreFiniteFramePartition C σ hSmooth L'
  A' : ComplexFibreSmoothAreaDensity C σ hSmooth L'
  H' : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L'
  W' : ComplexFibreSmoothWeight C σ hSmooth L'
  fn_eq : W'.fn = W.fn
  /-- `det'Δ_L(e^f A, H) = det'Δ_{L'}(e^f A', H')`. -/
  det_conformal : complexFibreIntegratedZetaDeterminant C σ hSmooth L P (W.conformalArea A 1) H =
    complexFibreIntegratedZetaDeterminant C σ hSmooth L' P' (W'.conformalArea A' 1) H'
  /-- `det'Δ_L(A, e^f H) = det'Δ_{L'}(A', H')`. -/
  det_line : complexFibreIntegratedZetaDeterminant C σ hSmooth L P A (W.lineMetric H 1) =
    complexFibreIntegratedZetaDeterminant C σ hSmooth L' P' A' H'
  curv : (complexFibreWeightedCurvatureIntegral C σ hSmooth L' P' A' (W'.charts P')).re =
    (complexFibreWeightedCurvatureIntegral C σ hSmooth L P A (W.charts P)).re
  lap : (W'.weightedLaplacianIntegral P' (W'.charts P')).re =
    (W.weightedLaplacianIntegral P (W.charts P)).re
  /-- `c₁(L', H') = c₁(ω, A) − c₁(L, e^f H)`, paired with `f`. -/
  lineLog : (complexFibreWeightedHeatLineLogIntegral C σ hSmooth L' P' H' (W'.charts P')).re =
    2 * (complexFibreWeightedCurvatureIntegral C σ hSmooth L P A (W.charts P)).re -
      (complexFibreWeightedHeatLineLogIntegral C σ hSmooth L P H (W.charts P)).re -
      (W.weightedLaplacianIntegral P (W.charts P)).re

/-- The local part of the anomaly in chart integrals equals `∫₀¹ (κ¹ − κ⁰)`. -/
theorem ComplexFibreSmoothWeight.serre_local_eq_kappa (W : ComplexFibreSmoothWeight C σ hSmooth L) :
    (2 * (complexFibreWeightedHeatLineLogIntegral C σ hSmooth L P H (W.charts P)).re -
        2 * (complexFibreWeightedCurvatureIntegral C σ hSmooth L P A (W.charts P)).re +
        (W.weightedLaplacianIntegral P (W.charts P)).re) / (8 * Real.pi) =
      ∫ u in (0 : ℝ)..1, (kappa1 (W.pfL P H) (W.pfd P) (W.pfω P A) u -
        kappa0 (W.pfL P H) (W.pfd P) (W.pfω P A) u) := by
  rw [integral_kappa1_sub_kappa0]
  unfold ComplexFibreSmoothWeight.pfL ComplexFibreSmoothWeight.pfd ComplexFibreSmoothWeight.pfω
  rw [lineCurvaturePairing_eq, W.ddcPairing_eq, omegaCurvaturePairing_eq, neg_div, neg_div,
    neg_div, Complex.neg_re, Complex.neg_re, Complex.neg_re, re_div_four_pi, re_div_four_pi,
    re_div_two_pi]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- **The line-metric anomaly of `log det'` from Polyakov on `L` and on its Serre dual `L'`.**
`log det'Δ(A, e^f H) − log det'Δ(A, H) = ∫₀¹ Z_L − ∫₀¹ Z_{L'} + ∫₀¹ (κ¹ − κ⁰)`, where `Z_L`,
`Z_{L'}` are the zero-mode traces of `M_f` along the conformal families `e^{uf}A` of `L` and
`e^{uf}A'` of `L'`, and `∫₀¹(κ¹ − κ⁰) = ½∫f c₁(ω) − ½∫f(c₁(L,H) + c₁(L,e^fH))`. -/
theorem ComplexFibreSmoothWeight.logDet_lineMetric_serre
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (S : LineSerreDual P A H W)
    (hU : W.UniformSeeley P A H) (hU' : S.W'.UniformSeeley S.P' S.A' S.H') :
    Real.log (complexFibreIntegratedZetaDeterminant C σ hSmooth L P A (W.lineMetric H 1)) -
        Real.log (complexFibreIntegratedZetaDeterminant C σ hSmooth L P A H) =
      (∫ u in (0 : ℝ)..1, W.zeroModeTrace P A H u) -
        (∫ u in (0 : ℝ)..1, S.W'.zeroModeTrace S.P' S.A' S.H' u) +
        ∫ u in (0 : ℝ)..1, (kappa1 (W.pfL P H) (W.pfd P) (W.pfω P A) u -
          kappa0 (W.pfL P H) (W.pfd P) (W.pfω P A) u) := by
  have hL := W.polyakov_surface_V_curvature P A H hU
  have hL' := S.W'.polyakov_surface_V_curvature S.P' S.A' S.H' hU'
  rw [← W.serre_local_eq_kappa P A H, S.det_line]
  rw [← S.det_conformal, S.curv, S.lap, S.lineLog] at hL'
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have key : Real.log (complexFibreIntegratedZetaDeterminant C σ hSmooth _ S.P' S.A' S.H') =
      Real.log (complexFibreIntegratedZetaDeterminant C σ hSmooth L P (W.conformalArea A 1) H) -
        ((∫ u in (0 : ℝ)..1, S.W'.zeroModeTrace S.P' S.A' S.H' u) -
          (1 / (12 * Real.pi)) *
            ((complexFibreWeightedCurvatureIntegral C σ hSmooth L P A (W.charts P)).re -
              (W.weightedLaplacianIntegral P (W.charts P)).re / 4) +
          (2 * (complexFibreWeightedCurvatureIntegral C σ hSmooth L P A (W.charts P)).re -
            (complexFibreWeightedHeatLineLogIntegral C σ hSmooth L P H (W.charts P)).re -
            (W.weightedLaplacianIntegral P (W.charts P)).re) / (8 * Real.pi)) := by
    linarith
  rw [key]
  linear_combination hL

/-- **The torsion (Quillen) anomaly from Polyakov and Serre duality.** With the L² variation
`Δ log‖t‖²_{L²} = ∫₀¹ Z_L − ∫₀¹ Z_{L'}` (Jacobi on `H⁰(L)`; Serre `H¹(L) ≅ H⁰(L')^*`):
`2 (log‖t₁‖_{spectral,e^fH} − log‖t‖_{spectral,H}) = ½∫f(c₁(L,H) + c₁(L,e^fH)) − ½∫f c₁(ω)`. -/
theorem ComplexFibreSmoothWeight.spectralNorm_lineMetric_serre
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (S : LineSerreDual P A H W)
    (hU : W.UniformSeeley P A H) (hU' : S.W'.UniformSeeley S.P' S.A' S.H')
    {t : ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A H} (ht : t ≠ 0)
    {t₁ : ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A (W.lineMetric H 1)}
    (ht₁ : t₁ ≠ 0)
    (hL2 : Real.log (complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A
          (W.lineMetric H 1) t₁ ^ 2) -
        Real.log (complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A H t ^ 2) =
      (∫ u in (0 : ℝ)..1, W.zeroModeTrace P A H u) -
        ∫ u in (0 : ℝ)..1, S.W'.zeroModeTrace S.P' S.A' S.H' u) :
    2 * (Real.log (complexFibreIntegratedCohomologySpectralNorm C σ hSmooth L P A
          (W.lineMetric H 1) t₁) -
        Real.log (complexFibreIntegratedCohomologySpectralNorm C σ hSmooth L P A H t)) =
      (W.pfL P H + (W.pfL P H + W.pfd P)) / 2 - W.pfω P A / 2 := by
  have hdet := W.logDet_lineMetric_serre P A H S hU hU'
  rw [integral_kappa1_sub_kappa0] at hdet
  rw [mul_sub, two_log_spectralNorm P A ht₁, two_log_spectralNorm P A ht]
  linarith

open ArithCoh.Jorgenson.DeligneAnomaly in
/-- **The instance of `bgsTwelve` proved from Polyakov (on `L` and on `ω ⊗ L⁻¹`) and Serre
duality.** In any curve-forms calculus `T` computing `∫f c₁(L,H)`, `∫ f ddc f`, `∫ f c₁(ω)` as
the chart integrals `pfL`, `pfd`, `pfω`:
`12 · (2 Δ log ‖t‖_{spectral}) = T.bgsTwelve (c₁(ω), 0) (c₁(L,H), f)`. -/
theorem ComplexFibreSmoothWeight.spectralNorm_lineMetric_serre_bgsTwelve
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (S : LineSerreDual P A H W)
    (hU : W.UniformSeeley P A H) (hU' : S.W'.UniformSeeley S.P' S.A' S.H')
    {Fun Ω : Type*} [AddCommGroup Fun] [AddCommGroup Ω] (T : CurveForms ℝ Fun Ω) (cω cL : Ω)
    (fT : Fun) (hpL : T.pair fT cL = W.pfL P H) (hpd : T.pair fT (T.ddc fT) = W.pfd P)
    (hpω : T.pair fT cω = W.pfω P A)
    {t : ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A H} (ht : t ≠ 0)
    {t₁ : ComplexFibreIntegratedCohomologyDeterminantLine C σ hSmooth L P A (W.lineMetric H 1)}
    (ht₁ : t₁ ≠ 0)
    (hL2 : Real.log (complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A
          (W.lineMetric H 1) t₁ ^ 2) -
        Real.log (complexFibreIntegratedCohomologyDeterminantNorm C σ hSmooth L P A H t ^ 2) =
      (∫ u in (0 : ℝ)..1, W.zeroModeTrace P A H u) -
        ∫ u in (0 : ℝ)..1, S.W'.zeroModeTrace S.P' S.A' S.H' u) :
    12 * (2 * (Real.log (complexFibreIntegratedCohomologySpectralNorm C σ hSmooth L P A
          (W.lineMetric H 1) t₁) -
        Real.log (complexFibreIntegratedCohomologySpectralNorm C σ hSmooth L P A H t))) =
      T.bgsTwelve (cω, 0) (cL, fT) := by
  refine quillen_anomaly_bgsTwelve T cω cL fT ?_
  rw [W.spectralNorm_lineMetric_serre P A H S hU hU' ht ht₁ hL2, hpL, hpd, hpω]

end ArithCoh.Archimedean
