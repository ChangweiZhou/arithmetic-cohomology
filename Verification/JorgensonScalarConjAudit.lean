import RequestProject.Jorgenson.JoLu.ScalarConjForm
import RequestProject.Jorgenson.JoLu.ScalarCoercForms

open ArithCoh.Jorgenson.JoLu ArithCoh.Jorgenson.JoLu.ScalarConj

#print axioms ArithCoh.Jorgenson.JoLu.ScalarConj.scalarFibreFormConj
#print axioms ArithCoh.Jorgenson.JoLu.ScalarConj.scalarCappedFormConj
#print axioms ArithCoh.Jorgenson.JoLu.ScalarConj.dbarEnergy_conjSec
#print axioms ArithCoh.Jorgenson.JoLu.ScalarConj.integral_wedge_eq_zero
#print axioms ArithCoh.Jorgenson.JoLu.ScalarConj.atlasFormConj
#print axioms ArithCoh.Jorgenson.JoLu.ScalarConj.traceGraph_graphConj
#print axioms ArithCoh.Jorgenson.JoLu.ScalarConj.twoCircleFormConj
#print axioms ArithCoh.Jorgenson.JoLu.ScalarConj.twoChartFormConj

-- consumers typecheck with the constructed conjugations
section
open ArithCoh.Archimedean.AtlasPort ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Gluing
open ArithCoh.Jorgenson.Gluing.CapDtN ArithCoh.Jorgenson.JoLu.ScalarCoerc
open scoped Manifold ContDiff
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)
  (L : ℝ) {r₀ : ℝ} (hr₁ : Real.sqrt 2 * capRadius L < r₀) (hr₂ : r₀ < 1 / 4)

example (hℓ : 2 ≤ Real.log (ρ₂ / ρ₁)) := scalarFibre_hcf B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂
    (scalarFibreFormConj B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂) hℓ
example (hId : ScalarCapMode.ScalarCapPairDtNIdentity B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂)
    (hT : 1 ≤ capCutLength L r₀) := scalarCapped_hcc B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂ hId
    (scalarCappedFormConj B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂) hT
end
