import FaltingsArakelovAdmissibleOmegaFinal2
import FaltingsArakelovGagaConnecting
import RequestProject.Deligne.ChartKaehlerTrace

/-! # M4 (G05): algebraic Serre duality on `X_σ` from a ring chart (A06), and GAGA endpoints

* `arakelovAlgebraicSerreDualityRank_of_chart`: our `ArakelovAlgebraicSerreDualityRank C σ` from
  any `SchemeP1Chart` `Ch` of `X_σ` with finite torsion-free chart rings over `ℂ[x]`, `ℂ[y]`
  (A06's `ArithCoh.Deligne.A06.arakelovAlgebraicSerreDualityRank_of_chart`, applied to our global
  `omegaAdjKaehlerIso C σ hSmooth`).
* Given such a chart, GAGA in degree one (`ArakelovGagaH1UnitFinrank`), algebraicity of
  holomorphic one-forms (`ArakelovOmegaH0AlgebraicRank`) and GAGA in map form
  (`ArakelovGagaH1Unit`) are all equivalent to the surjectivity
  `ArakelovGagaH1UnitSurjective` of the actual comparison map `H¹_alg(O) → H¹_an(O)`;
  the connecting-map criterion of `FaltingsArakelovGagaConnecting` gives it from connecting data.
* Endpoints: the residue metric on `ω` is admissible for `μ_Ar` given geometric irreducibility,
  `g ≥ 1`, a chart `Ch`, and `ArakelovGagaH1UnitSurjective` (resp. `ArakelovOmegaH0AlgebraicRank`,
  resp. connecting data with an `H¹`-acyclic analytic middle term and onto degree-zero comparison).
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Polynomial
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))

local instance arakelovGagaChartPointTopology :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
local instance arakelovGagaChartPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  borel (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)

section Chart
variable (Ch : ArithCoh.Deligne.A06.SchemeP1Chart
    (baseHom (complexFibreMap C.toProjectiveFlatRelativeCurve σ)))
  [Module.Finite ℂ[X] Ch.A0] [Module.IsTorsionFree ℂ[X] Ch.A0]
  [Module.Finite ℂ[X] Ch.A1] [Module.IsTorsionFree ℂ[X] Ch.A1]
include Ch

include hSmooth in
/-- **Algebraic Serre duality on `X_σ`, rank form, from a ring chart** (A06). -/
theorem arakelovAlgebraicSerreDualityRank_of_chart : ArakelovAlgebraicSerreDualityRank C σ :=
  ArithCoh.Deligne.A06.arakelovAlgebraicSerreDualityRank_of_chart C σ hSmooth Ch
    (ArithCoh.Jorgenson.OmegaAdjKaehler.omegaAdjKaehlerIso C σ hSmooth)

/-- `ArakelovGagaH1UnitFinrank` from a chart and surjectivity of the `H¹` comparison. -/
theorem arakelovGagaH1UnitFinrank_of_chart_surjective
    (hG : ArakelovGagaH1UnitSurjective C σ hSmooth) : ArakelovGagaH1UnitFinrank C σ hSmooth :=
  arakelovGagaH1UnitFinrank_of_serre_surjective C σ hSmooth
    (arakelovAlgebraicSerreDualityRank_of_chart C σ hSmooth Ch) hG

/-- `ArakelovGagaH1UnitFinrank` from a chart and algebraicity of holomorphic one-forms. -/
theorem arakelovGagaH1UnitFinrank_of_chart_algebraic
    (hA : ArakelovOmegaH0AlgebraicRank C σ hSmooth) : ArakelovGagaH1UnitFinrank C σ hSmooth :=
  arakelovGagaH1UnitFinrank_of_serre_algebraic C σ hSmooth
    (arakelovAlgebraicSerreDualityRank_of_chart C σ hSmooth Ch) hA

/-- Algebraicity of holomorphic one-forms from a chart and surjectivity of the `H¹` comparison. -/
theorem arakelovOmegaH0AlgebraicRank_of_chart_surjective
    (hG : ArakelovGagaH1UnitSurjective C σ hSmooth) : ArakelovOmegaH0AlgebraicRank C σ hSmooth :=
  arakelovOmegaH0AlgebraicRank_of_serre_surjective C σ hSmooth
    (arakelovAlgebraicSerreDualityRank_of_chart C σ hSmooth Ch) hG

/-- `ArakelovGagaH1UnitFinrank` from a chart and connecting data for `O` with an `H¹`-acyclic
analytic middle term and onto degree-zero comparison on the quotients. -/
theorem arakelovGagaH1UnitFinrank_of_chart_connecting
    (D : ComplexFibreGagaConnectingData C.toProjectiveFlatRelativeCurve σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (hG₂ : Subsingleton (D.G₂.H' 1 ⊤)) (h₃ : Function.Surjective (D.map₃ 0)) :
    ArakelovGagaH1UnitFinrank C σ hSmooth :=
  arakelovGagaH1UnitFinrank_of_serre_connecting C σ hSmooth
    (arakelovAlgebraicSerreDualityRank_of_chart C σ hSmooth Ch) D hG₂ h₃

/-- **GAGA in degree one, map form**, from a chart and surjectivity of the `H¹` comparison: the
comparison map is then a surjection between spaces of equal finite dimension. -/
theorem arakelovGagaH1Unit_of_chart_surjective
    (hG : ArakelovGagaH1UnitSurjective C σ hSmooth) : ArakelovGagaH1Unit C σ hSmooth := by
  refine ⟨?_, hG⟩
  have hF := arakelovGagaH1UnitFinrank_of_chart_surjective C σ hSmooth Ch hG
  unfold ArakelovGagaH1UnitFinrank at hF
  rw [arakelovHR_finrank_eq] at hF
  have hF' := hF.trans (complexFibreLineDolbeaultH1LinearEquivSheafH1
    C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)
    (complexFibreUnitLine_locallyRankOne C.toProjectiveFlatRelativeCurve)).finrank_eq
  haveI := arakelovHR1Unit_finite C σ
  haveI : Module.Finite ℂ ((modAb (complexLine C.toProjectiveFlatRelativeCurve σ
      (SheafOfModules.unit C.X.ringCatSheaf))).H' 1 ⊤) :=
    Module.Finite.equiv (arakelovHRLinearEquiv C.toProjectiveFlatRelativeCurve σ
      (SheafOfModules.unit C.X.ringCatSheaf) 1)
  let f := complexFibreGlobalAlgebraicAnalyticCohomologyLinearMap C.toProjectiveFlatRelativeCurve σ
    (SheafOfModules.unit C.X.ringCatSheaf) hSmooth 1
  have hf : Function.Surjective f := hG
  haveI : Module.Finite ℂ ((complexFibreHolomorphicLineAdditiveSheaf C.toProjectiveFlatRelativeCurve
      σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)).H' 1 ⊤) :=
    Module.Finite.of_surjective f hf
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hF').mpr hf

end Chart

/-! ### Endpoints -/

section Endpoints
variable
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (hg : 0 < complexFibreAnalyticGenus C.toProjectiveFlatRelativeCurve σ hSmooth)
  (Ch : ArithCoh.Deligne.A06.SchemeP1Chart
    (baseHom (complexFibreMap C.toProjectiveFlatRelativeCurve σ)))
  [Module.Finite ℂ[X] Ch.A0] [Module.IsTorsionFree ℂ[X] Ch.A0]
  [Module.Finite ℂ[X] Ch.A1] [Module.IsTorsionFree ℂ[X] Ch.A1]
include Ch

/-- **M4 endpoint, chart form**: admissibility of the residue metric on `ω` for `μ_Ar` from a chart
of `X_σ` and surjectivity of the `H¹(O)` comparison. -/
theorem arakelovOmegaResidueMetric_omegaAdmissible_of_chart_surjective
    (hG : ArakelovGagaH1UnitSurjective C σ hSmooth) :
    (ArakelovOmegaMetric.residueMetric C σ hSmooth P (arakelovMuAr C σ hSmooth hGI hg)
      (complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve σ hSmooth hGI)).OmegaAdmissible :=
  arakelovOmegaResidueMetric_omegaAdmissible_of_gagaOnly C σ hSmooth P hGI hg
    (arakelovGagaH1UnitFinrank_of_chart_surjective C σ hSmooth Ch hG)

/-- **M4 endpoint, chart form**: from a chart and algebraicity of holomorphic one-forms. -/
theorem arakelovOmegaResidueMetric_omegaAdmissible_of_chart_algebraic
    (hA : ArakelovOmegaH0AlgebraicRank C σ hSmooth) :
    (ArakelovOmegaMetric.residueMetric C σ hSmooth P (arakelovMuAr C σ hSmooth hGI hg)
      (complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve σ hSmooth hGI)).OmegaAdmissible :=
  arakelovOmegaResidueMetric_omegaAdmissible_of_gagaOnly C σ hSmooth P hGI hg
    (arakelovGagaH1UnitFinrank_of_chart_algebraic C σ hSmooth Ch hA)

/-- **M4 endpoint, chart form**: from a chart and connecting data for `O`. -/
theorem arakelovOmegaResidueMetric_omegaAdmissible_of_chart_connecting
    (D : ComplexFibreGagaConnectingData C.toProjectiveFlatRelativeCurve σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (hG₂ : Subsingleton (D.G₂.H' 1 ⊤)) (h₃ : Function.Surjective (D.map₃ 0)) :
    (ArakelovOmegaMetric.residueMetric C σ hSmooth P (arakelovMuAr C σ hSmooth hGI hg)
      (complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve σ hSmooth hGI)).OmegaAdmissible :=
  arakelovOmegaResidueMetric_omegaAdmissible_of_gagaOnly C σ hSmooth P hGI hg
    (arakelovGagaH1UnitFinrank_of_chart_connecting C σ hSmooth Ch D hG₂ h₃)

end Endpoints

end ArithCoh.Faltings.RiemannRochConstruction
