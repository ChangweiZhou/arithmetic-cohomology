import RequestProject.Jorgenson.OmegaAdjKaehler.DerivativeAtlas
import RequestProject.Jorgenson.ForwardDeligneDualLineSections
import RequestProject.Jorgenson.ForwardDeligneSerreDualAnomaly

/-!
# Deligne's Lemma 1.3 and analytic Serre duality on X_σ, with the actual frame atlas

The Lemma 1.3 files (`ForwardDeligneDualLine{Derivative,Sections}`) and the Serre-duality files
(`ForwardDeligneSerreDual*`) take as hypothesis a derivative frame atlas
`Dat : DerivativeFrameAtlas C.toProjectiveFlatRelativeCurve σ hSmooth (omegaAdj C)` of the
adjunction line. The OmegaAdjKaehler packet constructs that atlas unconditionally, from the
original LCI curve and smoothness alone: `OmegaAdjKaehler.omegaAdjDerivativeFrameAtlas C σ hSmooth`
(`OmegaAdjKaehler/DerivativeAtlas.lean`).

This file substitutes it for `Dat`. The types match exactly; the declarations below are the
originals with `Dat := omegaAdjDerivativeFrameAtlas C σ hSmooth`, so `Dat` is no longer a
hypothesis:

- `complexFibreLineFrameCoefficient_actualSerreIndex`: Lemma 1.3 (2) for `L' = ω ⊗ L⁻¹`, the
  coefficient law (from `complexFibreLineFrameCoefficient_derivSerreIndex`);
- `actualComplementaryEquivSerreTargetHolomorphic` and
  `actualComplementaryEquivSerreTargetIntegratedH0`: Lemma 1.3 (3), complementary sections of
  `L` ≃ `H⁰(X_σ, L')`;
- `actualSerreDualMap`, `actualSerreDualMap_inner`, `actualSerreDualMap_norm`: analytic Serre
  duality `H¹(X_σ, L) ≅ conj H⁰(X_σ, L')`, a conjugate-linear isometry;
- `hH1_serre_actual`: the `hH1` input of the BGS line anomaly;
- `spectralNorm_lineMetric_serreData_actual` and
  `spectralNorm_lineMetric_bgsTwelve_serreData_actual`: the line anomaly. Its only remaining
  input is `SerreDualRemaining` for the actual dual data, i.e. the determinant and
  chart-integral identities.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Curves ArithCoh.Geom
open ArithCoh.Archimedean ArithCoh.Jorgenson.DeligneDualLine ArithCoh.Jorgenson.DeligneSerreDual
open ArithCoh.Jorgenson.DeligneLineAnomaly ArithCoh.Jorgenson.OmegaAdjKaehler
open scoped Topology ContDiff InnerProductSpace

namespace ArithCoh.Jorgenson.DeligneDualLineActual

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (L : C.X.Modules) (hL : LocallyRankOne L)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))

local notation "C₀" => C.toProjectiveFlatRelativeCurve

local instance actualDualLinePointTopology :
    TopologicalSpace (ComplexRationalPoint C₀ σ) := complexRationalPointTopology C₀ σ

/-! ### Lemma 1.3 (2) and (3) -/

/-- **Lemma 1.3 (2) for `L'`, coefficient form, unconditional.** With the actual derivative
frame atlas of `omegaAdj`, the frame coefficient of `L' = arithmeticSerreTarget C L hL` at the
gauge-fixed indices is the inverse `L` coefficient times the derivative of the chart
transition. -/
theorem complexFibreLineFrameCoefficient_actualSerreIndex (c c' : ComplexRationalPoint C₀ σ)
    {O O' : C.X.Opens} (Ω : ModuleTrivialOn (omegaAdj C) O)
    (Ω' : ModuleTrivialOn (omegaAdj C) O') (x y : C.X)
    (hO : O ≤ lineInverseCover L hL x) (hO' : O' ≤ lineInverseCover L hL y)
    (hc : c.val default ∈ complexFibreι C₀ σ ⁻¹ᵁ O)
    (hc' : c'.val default ∈ complexFibreι C₀ σ ⁻¹ᵁ O') (z : ℂ) :
    complexFibreLineFrameCoefficient C₀ σ hSmooth _
        (derivSerreIndex C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth)
          c Ω x hO hc)
        (derivSerreIndex C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth)
          c' Ω' y hO' hc') z =
      (complexFibreLineFrameCoefficient C₀ σ hSmooth _
          (derivBaseIndex C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth)
            c x hO hc)
          (derivBaseIndex C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth)
            c' y hO' hc') z)⁻¹ *
        deriv ((complexFibreLineFrameChart C₀ σ hSmooth _
            (derivSerreIndex C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth)
              c Ω x hO hc)).symm.trans
          (complexFibreLineFrameChart C₀ σ hSmooth _
            (derivSerreIndex C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth)
              c' Ω' y hO' hc'))) z :=
  complexFibreLineFrameCoefficient_derivSerreIndex C σ L hL hSmooth
    (omegaAdjDerivativeFrameAtlas C σ hSmooth) c c' Ω Ω' x y hO hO' hc hc' z

/-- **Lemma 1.3 (3), chart level, unconditional.** The complementary holomorphic sections of
`L` are complex-linearly the holomorphic sections of `L' = ω ⊗ L⁻¹`. -/
abbrev actualComplementaryEquivSerreTargetHolomorphic :
    ComplexFibreComplementaryHolomorphicSections C.toProjectiveFlatRelativeCurve σ hSmooth L ≃ₗ[ℂ]
      complexFibreHolomorphicLineZeroSubmodule C.toProjectiveFlatRelativeCurve σ hSmooth
        (arithmeticSerreTarget C L hL) :=
  complementaryEquivSerreTargetHolomorphic C σ L hL hSmooth
    (omegaAdjDerivativeFrameAtlas C σ hSmooth)

/-- **Lemma 1.3 (3), unconditional.** The complementary holomorphic sections of `L` are
complex-linearly the integrated `H⁰(X_σ, L')`, for any metric data on `L'`. -/
abbrev actualComplementaryEquivSerreTargetIntegratedH0
    (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth
      (arithmeticSerreTarget C L hL))
    (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth
      (arithmeticSerreTarget C L hL))
    (H : ComplexFibreSmoothLineCoefficientMetric C.toProjectiveFlatRelativeCurve σ hSmooth
      (arithmeticSerreTarget C L hL)) :
    ComplexFibreComplementaryHolomorphicSections C.toProjectiveFlatRelativeCurve σ hSmooth L ≃ₗ[ℂ]
      ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth
        (arithmeticSerreTarget C L hL) P A H :=
  complementaryEquivSerreTargetIntegratedH0 C σ L hL hSmooth
    (omegaAdjDerivativeFrameAtlas C σ hSmooth) P A H

/-! ### Analytic Serre duality -/

variable (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C.toProjectiveFlatRelativeCurve σ hSmooth L)

/-- **Analytic Serre duality on X_σ, unconditional.** `H¹(X_σ, L) ≅ conj H⁰(X_σ, L')`, with
the dual data `(P', A, (A H)⁻¹)` on `L' = ω ⊗ L⁻¹` built from the actual atlas. -/
abbrev actualSerreDualMap :
    ComplexFibreIntegratedH1 C.toProjectiveFlatRelativeCurve σ hSmooth L P A H ≃ₗ⋆[ℂ]
      ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth
        (arithmeticSerreTarget C L hL)
        (serrePartition C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth))
        (serreArea C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth) A)
        (serreMetric C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth) A H) :=
  serreDualMap C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth) P A H

/-- The actual Serre identification is conjugate-linear and isometric:
`⟪Φ u, Φ v⟫ = ⟪v, u⟫`. -/
theorem actualSerreDualMap_inner
    (u v : ComplexFibreIntegratedH1 C.toProjectiveFlatRelativeCurve σ hSmooth L P A H) :
    ⟪actualSerreDualMap C σ L hL hSmooth P A H u,
        actualSerreDualMap C σ L hL hSmooth P A H v⟫_ℂ = ⟪v, u⟫_ℂ :=
  serreDualMap_inner C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth) P A H u v

/-- **`serreDualMap_norm`, unconditional.** -/
theorem actualSerreDualMap_norm
    (u : ComplexFibreIntegratedH1 C.toProjectiveFlatRelativeCurve σ hSmooth L P A H) :
    ‖actualSerreDualMap C σ L hL hSmooth P A H u‖ = ‖u‖ :=
  serreDualMap_norm C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth) P A H u

/-! ### The `hH1` input and the BGS line anomaly -/

variable (W : ComplexFibreSmoothWeight C.toProjectiveFlatRelativeCurve σ hSmooth L)

/-- **`hH1_serre`, unconditional:** the `hH1` hypothesis of `spectralNorm_lineMetric_final` /
`spectralNorm_lineMetric_unconditional` for the actual Serre-dual data. -/
theorem hH1_serre_actual
    (γ : Module.Basis
      (Fin (Module.finrank ℂ
        (ComplexFibreIntegratedH1 C.toProjectiveFlatRelativeCurve σ hSmooth L P A H))) ℂ
      (ComplexFibreIntegratedH1 C.toProjectiveFlatRelativeCurve σ hSmooth L P A H))
    (β' : Module.Basis
      (Fin (Module.finrank ℂ
        (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth
          (arithmeticSerreTarget C L hL)
          (serrePartition C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth))
          (serreArea C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth) A)
          (serreMetric C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth) A
            (W.lineMetric H 1))))) ℂ
      (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth
        (arithmeticSerreTarget C L hL)
        (serrePartition C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth))
        (serreArea C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth) A)
        (serreMetric C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth) A
          (W.lineMetric H 1)))) :
    Real.log (gram (V := ComplexFibreIntegratedH1 C₀ σ hSmooth L P A (W.lineMetric H 1))
          γ).det.re -
        Real.log (gram (V := ComplexFibreIntegratedH1 C₀ σ hSmooth L P A H) γ).det.re =
      Real.log ((serreWeight C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth) W).h0Gram
          (serrePartition C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth))
          (serreArea C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth) A)
          (serreMetric C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth) A
            (W.lineMetric H 1)) β' 1).det.re -
        Real.log ((serreWeight C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth) W).h0Gram
          (serrePartition C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth))
          (serreArea C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth) A)
          (serreMetric C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth) A
            (W.lineMetric H 1)) β' 0).det.re :=
  hH1_serre C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth) P A H W γ β'

/-- **The torsion anomaly for `H ↦ e^f H` on X_σ, with the atlas discharged.** The only
remaining inputs are the determinant and chart-integral identities `R` of the actual Serre-dual
data. -/
theorem spectralNorm_lineMetric_serreData_actual
    (R : SerreDualRemaining C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth) P A H W)
    (β : Module.Basis
      (Fin (Module.finrank ℂ
        (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth L P A H))) ℂ
      (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth L P A H))
    (γ : Module.Basis
      (Fin (Module.finrank ℂ
        (ComplexFibreIntegratedH1 C.toProjectiveFlatRelativeCurve σ hSmooth L P A H))) ℂ
      (ComplexFibreIntegratedH1 C.toProjectiveFlatRelativeCurve σ hSmooth L P A H))
    (β' : Module.Basis
      (Fin (Module.finrank ℂ
        (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth
          (arithmeticSerreTarget C L hL)
          (serrePartition C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth))
          (serreArea C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth) A)
          (serreMetric C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth) A
            (W.lineMetric H 1))))) ℂ
      (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth
        (arithmeticSerreTarget C L hL)
        (serrePartition C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth))
        (serreArea C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth) A)
        (serreMetric C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth) A
          (W.lineMetric H 1))))
    {t : ComplexFibreIntegratedCohomologyDeterminantLine C₀ σ hSmooth L P A H} (ht : t ≠ 0)
    (u : ℝ) (hu : u = 1) :
    2 * (Real.log (complexFibreIntegratedCohomologySpectralNorm C₀ σ hSmooth L P A
          (W.lineMetric H u) t) -
        Real.log (complexFibreIntegratedCohomologySpectralNorm C₀ σ hSmooth L P A H t)) =
      (W.pfL P H + (W.pfL P H + W.pfd P)) / 2 - W.pfω P A / 2 :=
  spectralNorm_lineMetric_serreData C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth)
    P A H W R β γ β' ht u hu

open ArithCoh.Jorgenson.DeligneAnomaly in
/-- **The proved instance of `bgsTwelve`, with the atlas discharged.** -/
theorem spectralNorm_lineMetric_bgsTwelve_serreData_actual
    (R : SerreDualRemaining C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth) P A H W)
    {Fun Ω : Type*} [AddCommGroup Fun] [AddCommGroup Ω] (T : CurveForms ℝ Fun Ω) (cω cL : Ω)
    (fT : Fun) (hpL : T.pair fT cL = W.pfL P H) (hpd : T.pair fT (T.ddc fT) = W.pfd P)
    (hpω : T.pair fT cω = W.pfω P A)
    (β : Module.Basis
      (Fin (Module.finrank ℂ
        (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth L P A H))) ℂ
      (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth L P A H))
    (γ : Module.Basis
      (Fin (Module.finrank ℂ
        (ComplexFibreIntegratedH1 C.toProjectiveFlatRelativeCurve σ hSmooth L P A H))) ℂ
      (ComplexFibreIntegratedH1 C.toProjectiveFlatRelativeCurve σ hSmooth L P A H))
    (β' : Module.Basis
      (Fin (Module.finrank ℂ
        (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth
          (arithmeticSerreTarget C L hL)
          (serrePartition C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth))
          (serreArea C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth) A)
          (serreMetric C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth) A
            (W.lineMetric H 1))))) ℂ
      (ComplexFibreIntegratedH0 C.toProjectiveFlatRelativeCurve σ hSmooth
        (arithmeticSerreTarget C L hL)
        (serrePartition C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth))
        (serreArea C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth) A)
        (serreMetric C σ L hL hSmooth (omegaAdjDerivativeFrameAtlas C σ hSmooth) A
          (W.lineMetric H 1))))
    {t : ComplexFibreIntegratedCohomologyDeterminantLine C₀ σ hSmooth L P A H} (ht : t ≠ 0)
    (u : ℝ) (hu : u = 1) :
    12 * (2 * (Real.log (complexFibreIntegratedCohomologySpectralNorm C₀ σ hSmooth L P A
          (W.lineMetric H u) t) -
        Real.log (complexFibreIntegratedCohomologySpectralNorm C₀ σ hSmooth L P A H t))) =
      T.bgsTwelve (cω, 0) (cL, fT) :=
  spectralNorm_lineMetric_bgsTwelve_serreData C σ L hL hSmooth
    (omegaAdjDerivativeFrameAtlas C σ hSmooth) P A H W R T cω cL fT hpL hpd hpω β γ β' ht u hu

end ArithCoh.Jorgenson.DeligneDualLineActual
