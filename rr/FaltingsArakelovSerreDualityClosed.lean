import FaltingsArakelovAdmissibleOmegaFinal2
import FaltingsArakelovGagaConnecting
import RequestProject.Deligne.ChartXSigma

/-! # Algebraic Serre duality on `X_σ` (closed, A06 M13), and the chart-free GAGA endpoints

* `arakelovAlgebraicSerreDualityRank_holds`: our `ArakelovAlgebraicSerreDualityRank C σ`,
  unconditionally given `hSmooth` (A06's `arakelovAlgebraicSerreDualityRank_proof`, which builds
  the `ℙ¹`-chart of `X_σ` itself, applied to our global `omegaAdjKaehlerIso C σ hSmooth`).
* The statements of `FaltingsArakelovGagaChart` without the chart `Ch`: GAGA in degree one
  (`ArakelovGagaH1UnitFinrank`, `ArakelovGagaH1Unit`), algebraicity of holomorphic one-forms
  (`ArakelovOmegaH0AlgebraicRank`) and the `ω`-admissibility endpoints. The only remaining
  input is the GAGA surjectivity `ArakelovGagaH1UnitSurjective` (resp.
  `ArakelovOmegaH0AlgebraicRank`, resp. connecting data), kept as a named hypothesis.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))

local instance arakelovSerreClosedPointTopology :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
local instance arakelovSerreClosedPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  borel (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)

include hSmooth in
/-- **Algebraic Serre duality on `X_σ`, rank form** (closed; A06 M13):
`h¹_alg(X_σ, O) = h⁰_alg(X_σ, ω)`. -/
theorem arakelovAlgebraicSerreDualityRank_holds : ArakelovAlgebraicSerreDualityRank C σ :=
  ArithCoh.Deligne.A06.arakelovAlgebraicSerreDualityRank_proof C σ hSmooth
    (ArithCoh.Jorgenson.OmegaAdjKaehler.omegaAdjKaehlerIso C σ hSmooth)

/-- `ArakelovGagaH1UnitFinrank` from surjectivity of the `H¹(O)` comparison. -/
theorem arakelovGagaH1UnitFinrank_of_h1Surjective
    (hG : ArakelovGagaH1UnitSurjective C σ hSmooth) : ArakelovGagaH1UnitFinrank C σ hSmooth :=
  arakelovGagaH1UnitFinrank_of_serre_surjective C σ hSmooth
    (arakelovAlgebraicSerreDualityRank_holds C σ hSmooth) hG

/-- `ArakelovGagaH1UnitFinrank` from algebraicity of holomorphic one-forms. -/
theorem arakelovGagaH1UnitFinrank_of_omegaAlgebraic
    (hA : ArakelovOmegaH0AlgebraicRank C σ hSmooth) : ArakelovGagaH1UnitFinrank C σ hSmooth :=
  arakelovGagaH1UnitFinrank_of_serre_algebraic C σ hSmooth
    (arakelovAlgebraicSerreDualityRank_holds C σ hSmooth) hA

/-- Algebraicity of holomorphic one-forms from surjectivity of the `H¹(O)` comparison. -/
theorem arakelovOmegaH0AlgebraicRank_of_h1Surjective
    (hG : ArakelovGagaH1UnitSurjective C σ hSmooth) : ArakelovOmegaH0AlgebraicRank C σ hSmooth :=
  arakelovOmegaH0AlgebraicRank_of_serre_surjective C σ hSmooth
    (arakelovAlgebraicSerreDualityRank_holds C σ hSmooth) hG

/-- `ArakelovGagaH1UnitFinrank` from connecting data for `O` with an `H¹`-acyclic analytic middle
term and onto degree-zero comparison on the quotients. -/
theorem arakelovGagaH1UnitFinrank_of_connecting
    (D : ComplexFibreGagaConnectingData C.toProjectiveFlatRelativeCurve σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (hG₂ : Subsingleton (D.G₂.H' 1 ⊤)) (h₃ : Function.Surjective (D.map₃ 0)) :
    ArakelovGagaH1UnitFinrank C σ hSmooth :=
  arakelovGagaH1UnitFinrank_of_serre_connecting C σ hSmooth
    (arakelovAlgebraicSerreDualityRank_holds C σ hSmooth) D hG₂ h₃

/-- **GAGA in degree one, map form**, from surjectivity of the `H¹(O)` comparison: the comparison
map is then a surjection between spaces of equal finite dimension. -/
theorem arakelovGagaH1Unit_of_h1Surjective
    (hG : ArakelovGagaH1UnitSurjective C σ hSmooth) : ArakelovGagaH1Unit C σ hSmooth := by
  refine ⟨?_, hG⟩
  have hF := arakelovGagaH1UnitFinrank_of_h1Surjective C σ hSmooth hG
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

/-! ### Endpoints -/

section Endpoints
variable
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (hg : 0 < complexFibreAnalyticGenus C.toProjectiveFlatRelativeCurve σ hSmooth)

/-- **M4 endpoint, chart-free**: admissibility of the residue metric on `ω` for `μ_Ar` from
surjectivity of the `H¹(O)` comparison (GAGA, Mittag-Leffler half). -/
theorem arakelovOmegaResidueMetric_omegaAdmissible_of_h1Surjective
    (hG : ArakelovGagaH1UnitSurjective C σ hSmooth) :
    (ArakelovOmegaMetric.residueMetric C σ hSmooth P (arakelovMuAr C σ hSmooth hGI hg)
      (complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve σ hSmooth hGI)).OmegaAdmissible :=
  arakelovOmegaResidueMetric_omegaAdmissible_of_gagaOnly C σ hSmooth P hGI hg
    (arakelovGagaH1UnitFinrank_of_h1Surjective C σ hSmooth hG)

/-- **M4 endpoint, chart-free**: from algebraicity of holomorphic one-forms. -/
theorem arakelovOmegaResidueMetric_omegaAdmissible_of_omegaAlgebraic
    (hA : ArakelovOmegaH0AlgebraicRank C σ hSmooth) :
    (ArakelovOmegaMetric.residueMetric C σ hSmooth P (arakelovMuAr C σ hSmooth hGI hg)
      (complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve σ hSmooth hGI)).OmegaAdmissible :=
  arakelovOmegaResidueMetric_omegaAdmissible_of_gagaOnly C σ hSmooth P hGI hg
    (arakelovGagaH1UnitFinrank_of_omegaAlgebraic C σ hSmooth hA)

/-- **M4 endpoint, chart-free**: from connecting data for `O`. -/
theorem arakelovOmegaResidueMetric_omegaAdmissible_of_connecting
    (D : ComplexFibreGagaConnectingData C.toProjectiveFlatRelativeCurve σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (hG₂ : Subsingleton (D.G₂.H' 1 ⊤)) (h₃ : Function.Surjective (D.map₃ 0)) :
    (ArakelovOmegaMetric.residueMetric C σ hSmooth P (arakelovMuAr C σ hSmooth hGI hg)
      (complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve σ hSmooth hGI)).OmegaAdmissible :=
  arakelovOmegaResidueMetric_omegaAdmissible_of_gagaOnly C σ hSmooth P hGI hg
    (arakelovGagaH1UnitFinrank_of_connecting C σ hSmooth D hG₂ h₃)

end Endpoints

end ArithCoh.Faltings.RiemannRochConstruction

#print axioms ArithCoh.Faltings.RiemannRochConstruction.arakelovAlgebraicSerreDualityRank_holds
#print axioms ArithCoh.Faltings.RiemannRochConstruction.arakelovGagaH1Unit_of_h1Surjective
#print axioms ArithCoh.Faltings.RiemannRochConstruction.arakelovOmegaH0AlgebraicRank_of_h1Surjective
#print axioms ArithCoh.Faltings.RiemannRochConstruction.arakelovOmegaResidueMetric_omegaAdmissible_of_h1Surjective
#print axioms ArithCoh.Faltings.RiemannRochConstruction.arakelovOmegaResidueMetric_omegaAdmissible_of_omegaAlgebraic
#print axioms ArithCoh.Faltings.RiemannRochConstruction.arakelovOmegaResidueMetric_omegaAdmissible_of_connecting
