module

public import RequestProject.Jorgenson.Gluing.CappedHSSection

/-!
# Two cut circles in two disjoint charts (B6 / T2)

The NS cut `TwoCircleCut` has both circles in the **same** chart (the neck). On a capped base the
two cut circles lie in the two marked disks, i.e. in two charts with **disjoint sources**. Here:

* `TwoChartCut 𝔛`: two `NeckCircle`s whose charts have disjoint sources;
* `traceGraph_chartGraphTest_eq_zero_of_disjoint`: a chart test of one chart has zero trace on a
  circle of the other chart (cross vanishing), hence `traceGraph_circleExt_eq_zero_of_disjoint`;
* `tcTrace`: `γ = (γ₁, γ₂)`, `tcTrace_surjective`;
* `twoChartClosedForm`: the AtlasPort Krein form of the cut (`atlasClosedForm`).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Topology Distributions
open Set Filter MeasureTheory
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.CollarDtN

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CappedHS

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}

/-- **Two cut circles in charts with disjoint sources.** -/
structure TwoChartCut (𝔛 : LineAtlas 𝔐) where
  c₁ : NeckCircle 𝔛
  c₂ : NeckCircle 𝔛
  disj : Disjoint (complexFibreLineFrameChart 𝔛 c₁.j).source
    (complexFibreLineFrameChart 𝔛 c₂.j).source

variable (P : ComplexFibreFiniteFramePartition 𝔛) (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

/-- The region pull-back of a set of chart `j` to a chart `i` with disjoint source is empty. -/
theorem not_mem_regionPull_of_disjoint {i j : 𝔛.ι}
    (hd : Disjoint (complexFibreLineFrameChart 𝔛 j).source
      (complexFibreLineFrameChart 𝔛 i).source) (R : Set ℂ) (z : ℂ) :
    z ∉ regionPull 𝔛 j R i := by
  rintro ⟨⟨hzt, hzs⟩, -⟩
  exact hd.ne_of_mem hzs ((complexFibreLineFrameChart 𝔛 i).map_target hzt) rfl

/-- **Cross vanishing.** A chart test of chart `j` has zero trace on a circle of a chart whose
source is disjoint from that of `j`. -/
theorem traceGraph_chartGraphTest_eq_zero_of_disjoint (c' : NeckCircle 𝔛) {j : 𝔛.ι}
    (hd : Disjoint (complexFibreLineFrameChart 𝔛 j).source
      (complexFibreLineFrameChart 𝔛 c'.j).source)
    (u : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℂ)) :
    traceGraph c' P A H (complexFibreGlobalChartGraphTest 𝔛 P A H j u) = 0 := by
  ext m
  change traceGraph c' P A H (complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H
    ((complexFibreLineEnergySectionEquiv 𝔛 P A H).symm
      (complexFibreGlobalChartTestSection 𝔛 j u))) m = _
  rw [traceGraph_ofSmooth, traceSmooth_apply]
  change (c'.factor m : ℂ) * circleCoeff c'.r₀ (complexFibreOriginalLineCoefficient 𝔛
    ((complexFibreLineEnergySectionEquiv 𝔛 P A H)
      ((complexFibreLineEnergySectionEquiv 𝔛 P A H).symm
        (complexFibreGlobalChartTestSection 𝔛 j u))) c'.j) m = _
  rw [LinearEquiv.apply_symm_apply]
  have h0 : (fun θ => complexFibreOriginalLineCoefficient 𝔛
      (complexFibreGlobalChartTestSection 𝔛 j u) c'.j (cyl (Real.log c'.r₀) θ)) =
      fun _ => 0 := by
    funext θ
    exact (globalChartTest_supp 𝔛 j u (subset_refl _) c'.j _
      (not_mem_regionPull_of_disjoint hd _ _)).1
  rw [circleCoeff, h0, fourierCoeffOn_zero_fun, mul_zero]
  rfl

theorem traceGraph_circleExt_eq_zero_of_disjoint (c c' : NeckCircle 𝔛)
    (hd : Disjoint (complexFibreLineFrameChart 𝔛 c.j).source
      (complexFibreLineFrameChart 𝔛 c'.j).source) (φ : lp (fun _ : ℤ => ℂ) 2) :
    traceGraph c' P A H (circleExt P A H c φ) = 0 := by
  have h1 := ((summable_extTerm c P A H φ).hasSum).mapL (traceGraph c' P A H)
  simp only [extTerm, traceGraph_chartGraphTest_eq_zero_of_disjoint P A H c' hd] at h1
  exact h1.unique hasSum_zero

variable (T : TwoChartCut 𝔛)

/-- **The two-chart trace** `γ = (γ₁, γ₂)`. -/
def tcTrace :
    Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H) →L[ℝ] TwoCircleTraceSpace :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ CircleTraceSpace CircleTraceSpace).symm :
      CircleTraceSpace × CircleTraceSpace →L[ℝ] TwoCircleTraceSpace).comp
    ((neckTraceReal T.c₁ P A H).prod (neckTraceReal T.c₂ P A H))

theorem tcTrace_fst (u : Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H)) :
    (tcTrace P A H T u).fst = neckTraceReal T.c₁ P A H u := rfl

theorem tcTrace_snd (u : Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H)) :
    (tcTrace P A H T u).snd = neckTraceReal T.c₂ P A H u := rfl

/-- **Surjectivity of the two-chart trace.** -/
theorem tcTrace_surjective : Function.Surjective (tcTrace P A H T) := by
  intro b
  set φ₁ := Realify.down b.fst
  set φ₂ := Realify.down b.snd
  refine ⟨Realify.up (circleExt P A H T.c₁ φ₁ + circleExt P A H T.c₂ φ₂), ?_⟩
  have hd : ∀ (c : NeckCircle 𝔛) v,
      neckTraceReal c P A H (Realify.up v) = Realify.up (traceGraph c P A H v) := fun c v => by
    rw [neckTraceReal, Realify.map_apply, Realify.down_up]
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change (tcTrace P A H T _).fst = b.fst
    rw [tcTrace_fst, hd, map_add, traceGraph_circleExt,
      traceGraph_circleExt_eq_zero_of_disjoint P A H T.c₂ T.c₁ T.disj.symm, add_zero]
    rfl
  · change (tcTrace P A H T _).snd = b.snd
    rw [tcTrace_snd, hd, map_add, traceGraph_circleExt,
      traceGraph_circleExt_eq_zero_of_disjoint P A H T.c₁ T.c₂ T.disj, zero_add]
    rfl

/-- **The AtlasPort Krein form of the two-chart cut.** -/
def twoChartClosedForm :
    Krein.ClosedForm (Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H)) TwoCircleTraceSpace
      (Realify (ComplexFibreLineL2 𝔛 P A H)) :=
  atlasClosedForm 𝔛 P A H (tcTrace P A H T) (tcTrace_surjective P A H T)

theorem twoChartClosedForm_γ : (twoChartClosedForm P A H T).γ = tcTrace P A H T := rfl

end ArithCoh.Jorgenson.Gluing.CappedHS
