module

public import RequestProject.Archimedean.ChartCutoffNegLogSmoothGerm
public import RequestProject.Archimedean.ComplexFibreGlobalCutoffNegLog
public import RequestProject.Archimedean.ComplexFibreCanonicalScalarChartTest

/-!
# Original smooth germs of the actual cutoff logarithm away from its pole

Inside the actual chart, a genuine compact test germ is extended using the
proved canonical scalar chart-test construction. Outside the chart, the
inverse image of the compact cutoff support is closed, so the literal
zero-extension vanishes nearby. No smooth-representation premise is supplied.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Set Filter TopologicalSpace
open ArithCoh.Curves
open scoped Topology ContDiff Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance globalCutoffNegLogSmoothGermPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance globalCutoffNegLogSmoothGermPointT2 :
    T2Space (ComplexRationalPoint C σ) := complexRationalPoint_t2Space C σ

variable (q : ComplexRationalPoint C σ)
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O
  (complexFibreCanonicalUnitFrameChart C σ q)
local notation "Ω" => complexFibreCutoffLogChartTarget C σ hSmooth q
local notation "a" => complexFibreCutoffLogChartPole C σ hSmooth q
local notation "ha" => complexFibreCutoffLogChartPole_mem C σ hSmooth q

/-- The actual physical compact support set controlling the singular cutoff extension. -/
def complexFibreCutoffNegLogCompact : Set (ComplexRationalPoint C σ) :=
  (φ).symm '' tsupport (chartLogCutoff Ω a ha)

theorem complexFibreCutoffNegLogCompact_isCompact :
    IsCompact (complexFibreCutoffNegLogCompact C σ hSmooth q) :=
  (chartLogCutoff Ω a ha).hasCompactSupport.image_of_continuousOn
    ((φ).continuousOn_symm.mono (chartLogCutoff Ω a ha).tsupport_subset)

theorem complexFibreCutoffNegLogCompact_subset_source :
    complexFibreCutoffNegLogCompact C σ hSmooth q ⊆ (φ).source := by
  rintro _ ⟨z, hz, rfl⟩
  exact (φ).map_target ((chartLogCutoff Ω a ha).tsupport_subset hz)

/-- Literal zero outside the actual compact image, not just an a.e. assertion. -/
theorem complexFibreGlobalCutoffNegLog_eq_zero_off_compact
    (p : ComplexRationalPoint C σ) (hp : p ∉ complexFibreCutoffNegLogCompact C σ hSmooth q) :
    complexFibreGlobalCutoffNegLog C σ hSmooth q p = 0 := by
  by_cases hs : p ∈ (φ).source
  · have hz : (φ) p ∉ tsupport (chartLogCutoff Ω a ha) :=
      fun h => hp ⟨(φ) p, h, (φ).left_inv hs⟩
    rw [complexFibreGlobalCutoffNegLog_apply C σ hSmooth q p hs]
    exact chartCutoffNegLogPotential_eq_zero_off_cutoff Ω a ha hz
  · exact complexFibreGlobalCutoffNegLog_eq_zero C σ hSmooth q p hs

/-- Compactness gives actual neighborhood locality, including every chart-boundary point. -/
theorem complexFibreGlobalCutoffNegLog_eventuallyEq_zero_off_compact
    (p : ComplexRationalPoint C σ) (hp : p ∉ complexFibreCutoffNegLogCompact C σ hSmooth q) :
    complexFibreGlobalCutoffNegLog C σ hSmooth q =ᶠ[𝓝 p] 0 := by
  filter_upwards [(complexFibreCutoffNegLogCompact_isCompact C σ hSmooth q).isClosed.isOpen_compl.mem_nhds hp]
    with x hx
  change complexFibreGlobalCutoffNegLog C σ hSmooth q x = 0
  exact complexFibreGlobalCutoffNegLog_eq_zero_off_compact C σ hSmooth q x hx

/-- Every non-pole original point has a genuine original globally smooth scalar with this germ. -/
theorem complexFibreGlobalCutoffNegLog_exists_smooth_germ
    (p : ComplexRationalPoint C σ) (hpq : p ≠ q) :
    ∃ s : complexFibreSmoothScalarSubmodule C σ hSmooth,
      complexFibreGlobalCutoffNegLog C σ hSmooth q =ᶠ[𝓝 p] s.val := by
  by_cases hp : p ∈ (φ).source
  · have hq : q ∈ (φ).source :=
      complexFibreLineFrameChart_mem_source C σ hSmooth O
        (complexFibreCanonicalUnitFrameChart C σ q)
    have hpa : (φ) p ≠ a := fun h => hpq ((φ).injOn hp hq h)
    obtain ⟨t, ht⟩ := exists_chartCutoffNegLogPotential_test_germ Ω a ha ((φ) p)
      ((φ).map_source hp) hpa
    let s := complexFibreCanonicalScalarChartTest C σ hSmooth q t
    refine ⟨s, ?_⟩
    filter_upwards [(φ).open_source.mem_nhds hp, ((φ).continuousAt hp).eventually ht]
      with x hx htx
    have hv : s.val x = t ((φ) x) := by
      have h := complexFibreCanonicalScalarChartTest_in_chart C σ hSmooth q t ((φ) x)
        ((φ).map_source hx)
      rw [(φ).left_inv hx] at h
      exact h
    rw [complexFibreGlobalCutoffNegLog_apply C σ hSmooth q x hx]
    exact htx.symm.trans hv.symm
  · refine ⟨0, ?_⟩
    change complexFibreGlobalCutoffNegLog C σ hSmooth q =ᶠ[𝓝 p] 0
    exact complexFibreGlobalCutoffNegLog_eventuallyEq_zero_off_compact C σ hSmooth q p
      (fun h => hp (complexFibreCutoffNegLogCompact_subset_source C σ hSmooth q h))

/-- Actual manifold smoothness of the unchanged singular potential at every non-pole point. -/
theorem complexFibreGlobalCutoffNegLog_contMDiffAt_of_ne
    (p : ComplexRationalPoint C σ) (hpq : p ≠ q) :
    letI := complexFibreChartedSpace C σ hSmooth
    ContMDiffAt (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) ∞
      (complexFibreGlobalCutoffNegLog C σ hSmooth q) p := by
  letI := complexFibreChartedSpace C σ hSmooth
  obtain ⟨s, hs⟩ := complexFibreGlobalCutoffNegLog_exists_smooth_germ C σ hSmooth q p hpq
  exact (s.property p).congr_of_eventuallyEq hs

end ArithCoh.Archimedean
