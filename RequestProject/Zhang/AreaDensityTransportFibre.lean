import RequestProject.Zhang.AreaDensityTransport
import RequestProject.Zhang.Curvature
import RequestProject.Archimedean.XSigmaLineHolAtlas

/-!
# `A = c₁(h)/deg` on the frame atlas of `O_X`

`areaDensityOfCurvature` (Curvature.lean) builds the density `A = c₁(L, h)/d`
of a positively curved smooth metric `h` on `L`, as a
`ComplexFibreSmoothAreaDensity` on the **frame atlas of `L`**. Faltings's
pairing and Corollary (`faltingsModuliPairing`, `zhang_theorem_2_1_jensen`)
take densities on the **frame atlas of `O_X`**. Both atlases consist of
restrictions of the same global holomorphic charts
(`complexFibreGlobalChartAt`), so their mixed transitions are holomorphic in
both directions. The generic transport (AreaDensityTransport.lean) therefore
applies:

* **`areaDensityToUnit`**: any smooth area density on the frame atlas of `L`
  gives one on the frame atlas of `O_X`;
* **`areaDensityToUnit_weight`**: on an `L`-chart `j` and the unit chart at the
  same centre (`xSigmaUnitChartAt`), the two weights coincide, so the two
  densities define the same measure locally (and the branch's
  `xSigmaAreaToLine` transports it back unchanged);
* **`curvatureAreaDensity`**: `A = c₁(L, h)/d` on the atlas of `O_X`. This
  closes the atlas-transport item of the Theorem 2.1 route.
-/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Topology
open Filter Set

namespace ArithCoh.Zhang

open AlgebraicGeometry NumberField ArithCoh.Curves ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)} {L : C.X.Modules}

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

local instance transportFibreTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- Mixed transitions `O`-chart → `L`-chart are holomorphic. -/
theorem mixTransition_analytic (k : ComplexFibreLineFrameChartIndex C σ O)
    (j : ComplexFibreLineFrameChartIndex C σ L) :
    AnalyticOnNhd ℂ (mixT (complexFibreLineFrameChart C σ hSmooth O)
      (complexFibreLineFrameChart C σ hSmooth L) k j)
      (mixT (complexFibreLineFrameChart C σ hSmooth O)
        (complexFibreLineFrameChart C σ hSmooth L) k j).source := by
  intro z hz
  exact complexFibreGlobalChartAt_transition_analyticOnNhd C σ hSmooth k.center j.center z
    ⟨hz.1.1, hz.2.1⟩

/-- Their inverses are holomorphic. -/
theorem mixTransition_symm_analytic (k : ComplexFibreLineFrameChartIndex C σ O)
    (j : ComplexFibreLineFrameChartIndex C σ L) :
    AnalyticOnNhd ℂ (mixT (complexFibreLineFrameChart C σ hSmooth O)
      (complexFibreLineFrameChart C σ hSmooth L) k j).symm
      (mixT (complexFibreLineFrameChart C σ hSmooth O)
        (complexFibreLineFrameChart C σ hSmooth L) k j).target := by
  intro z hz
  exact complexFibreGlobalChartAt_transition_analyticOnNhd C σ hSmooth j.center k.center z
    ⟨hz.1.1, hz.2.1⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)

/-- **Transport of an area density from the frame atlas of `L` to that of `O_X`.** -/
def areaDensityToUnit : ComplexFibreSmoothAreaDensity C σ hSmooth O where
  weight := transportWeight (complexFibreLineFrameChart C σ hSmooth O)
    (complexFibreLineFrameChart C σ hSmooth L) A.weight
  smooth k := transportWeight_smooth A.weight
    (fun j j' => complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth L j j')
    mixTransition_analytic (fun j j' z hz => A.transition j j' z hz) A.smooth
    (fun x => (P.cover x).imp fun _ h => h.2) k
  positive k z hz := transportWeight_pos A.weight
    (fun j j' => complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth L j j')
    mixTransition_analytic (fun j j' z hz => A.transition j j' z hz) mixTransition_symm_analytic
    A.positive (fun x => (P.cover x).imp fun _ h => h.2) hz
  transition k k' z hz := transportWeight_transition A.weight
    (fun j j' => complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth L j j')
    mixTransition_analytic (fun j j' z hz => A.transition j j' z hz)
    (fun k k' => complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth O k k')
    (fun x => (P.cover x).imp fun _ h => h.2) k k' z hz

/-- **The transported density agrees with the original one** on an `L`-chart
and the unit chart at the same centre. -/
theorem areaDensityToUnit_weight (j : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L j).target) :
    (areaDensityToUnit P A).weight (xSigmaUnitChartAt C σ L j) z = A.weight j z := by
  set φ := complexFibreLineFrameChart C σ hSmooth O
  set ψ := complexFibreLineFrameChart C σ hSmooth L
  set k := xSigmaUnitChartAt C σ L j
  have hzk : z ∈ (φ k).target := xSigmaLineTarget_subset C σ hSmooth L j hz
  have hq : (φ k).symm z ∈ (ψ j).source := (ψ j).map_target hz
  change transportWeight φ ψ A.weight k z = _
  rw [transportWeight_eq A.weight
    (fun j j' => complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth L j j')
    mixTransition_analytic (fun j j' z hz => A.transition j j' z hz) hzk hq]
  unfold transportFormula
  -- the mixed transition is the identity near `z` (same global chart)
  have hs : z ∈ (mixT φ ψ k j).source := mixT_mem_source hzk hq
  have hid : (mixT φ ψ k j : ℂ → ℂ) =ᶠ[𝓝 z] id := by
    filter_upwards [(mixT φ ψ k j).open_source.mem_nhds hs] with y hy
    exact (complexFibreGlobalChartAt C σ hSmooth j.center).right_inv hy.1.1
  rw [hid.deriv_eq, deriv_id, hid.eq_of_nhds]
  simp

/-- **`A = c₁(L, h)/d` as an area density on the frame atlas of `O_X`**, for a
positively curved smooth metric `h` on `L` and `d > 0` (Zhang's
`A = c₁(h)/deg`). -/
def curvatureAreaDensity (h : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (d : ℝ) (hd : 0 < d)
    (hpos : ∀ i z, z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target →
      0 < curvatureDensity h i z) :
    ComplexFibreSmoothAreaDensity C σ hSmooth O :=
  areaDensityToUnit P (areaDensityOfCurvature h d hd hpos)

theorem curvatureAreaDensity_weight (h : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (d : ℝ) (hd : 0 < d)
    (hpos : ∀ i z, z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target →
      0 < curvatureDensity h i z) (j : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L j).target) :
    (curvatureAreaDensity P h d hd hpos).weight (xSigmaUnitChartAt C σ L j) z =
      curvatureDensity h j z / d :=
  areaDensityToUnit_weight P _ j z hz

end ArithCoh.Zhang
