module

public import RequestProject.Jorgenson.ForwardDeligneLineAnomalyFinal
public import RequestProject.Jorgenson.UniformHeat.Polyakov

/-!
# The BGS torsion anomaly for `H ↦ e^f H` without `UniformSeeley`

`UniformSeeley` is proved for every smooth weight (`ComplexFibreSmoothWeight.uniformSeeley`), so
the two `UniformSeeley` inputs of `spectralNorm_lineMetric_final_bgsTwelve` (for `L` and for its
Serre dual `L'`) are discharged. The remaining inputs are the Serre-dual realization
`LineSerreDual` and the Serre isometry on `H¹` Gram determinants.

The anomaly is local for the spectral norm `‖·‖_{L²} · det'^{-1/2}` on
`det H⁰ ⊗ (det H¹)⁻¹`; this is the Quillen metric of Deligne's Theorem 11.4.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean

open ArithCoh.Jorgenson.DeligneLineAnomaly

variable {K : Type} [Field K] [NumberField K]
  {C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (genericFibreMap C)}
  {L : C.X.Modules}

local instance lineAnomalyUncondPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "IH0" => ComplexFibreIntegratedH0 C σ hSmooth L P A H
local notation "IH1" => ComplexFibreIntegratedH1 C σ hSmooth L P A H

/-- **The torsion anomaly for `H ↦ e^f H`**, with `UniformSeeley` discharged. -/
theorem ComplexFibreSmoothWeight.spectralNorm_lineMetric_unconditional
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (S : LineSerreDual P A H W)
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
      (W.pfL P H + (W.pfL P H + W.pfd P)) / 2 - W.pfω P A / 2 :=
  W.spectralNorm_lineMetric_final P A H S (W.uniformSeeley P A H)
    (S.W'.uniformSeeley S.P' S.A' S.H') β γ β' hH1 ht u hu

open ArithCoh.Jorgenson.DeligneAnomaly in
/-- **The proved instance of `bgsTwelve`**, with `UniformSeeley` discharged. -/
theorem ComplexFibreSmoothWeight.spectralNorm_lineMetric_bgsTwelve_unconditional
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (S : LineSerreDual P A H W)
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
      T.bgsTwelve (cω, 0) (cL, fT) :=
  W.spectralNorm_lineMetric_final_bgsTwelve P A H S (W.uniformSeeley P A H)
    (S.W'.uniformSeeley S.P' S.A' S.H') T cω cL fT hpL hpd hpω β γ β' hH1 ht u hu

end ArithCoh.Archimedean
