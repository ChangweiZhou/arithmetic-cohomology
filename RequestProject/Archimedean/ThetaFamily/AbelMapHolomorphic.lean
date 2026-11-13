module

public import RequestProject.Archimedean.ThetaFamily.AbelLocalNormedAnalytic
public import RequestProject.Archimedean.ThetaFamily.AbelPeriodComplexManifold
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! The actual path-integral Abel map is holomorphic for the original curve
atlas and the proved period-quotient atlas. A local anchored lift is shifted
by an actual period to land in an inverse quotient chart. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Metric
open ArithCoh.Curves
open scoped ContDiff Manifold Topology

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O
local notation "E" => AbelNormedPeriodSpace C σ hSmooth
local instance abelHolomorphicPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- Analytic regularity of the unchanged actual curve atlas. -/
theorem abelCurve_complexManifold :
    letI := complexFibreChartedSpace C σ hSmooth
    IsManifold (𝓘(ℂ, ℂ)) ω (ComplexRationalPoint C σ) := by
  letI := complexFibreChartedSpace C σ hSmooth
  apply isManifold_of_contDiffOn (𝓘(ℂ, ℂ)) ω (ComplexRationalPoint C σ)
  intro e e' he he'
  change e ∈ Set.range (complexFibreGlobalChartAt C σ hSmooth) at he
  change e' ∈ Set.range (complexFibreGlobalChartAt C σ hSmooth) at he'
  rcases he with ⟨p, rfl⟩
  rcases he' with ⟨q, rfl⟩
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.id_comp, Function.comp_id, Set.preimage_id, Set.range_id, Set.inter_univ]
    using (complexFibreGlobalChartAt_transition_analyticOnNhd C σ hSmooth p q).contDiffOn_of_completeSpace (n := ω)

variable [ConnectedSpace (ComplexRationalPoint C σ)]

/-- The original Abel map is holomorphic, with no supplied local lift or
regularity premise. -/
theorem abelPeriodMap_contMDiff (p : ComplexRationalPoint C σ) :
    letI := complexFibreChartedSpace C σ hSmooth
    ContMDiff (𝓘(ℂ, ℂ)) (𝓘(ℂ, E)) ω (abelPeriodMap C σ hSmooth p) := by
  letI := complexFibreChartedSpace C σ hSmooth
  letI := abelCurve_complexManifold C σ hSmooth
  intro q
  obtain ⟨D, hq⟩ := exists_abelChartDisk_at C σ hSmooth q
  let A := anchoredLocalAbelNormedLift C σ hSmooth p D
  let z := (φ D.chart) q
  let c := abelPeriodChart C σ hSmooth p (abelPeriodMap C σ hSmooth p q)
  let b := c (abelPeriodMap C σ hSmooth p q)
  let ell := b - A z
  have hpa : abelPeriodProjection C σ hSmooth p (A z) =
      abelPeriodMap C σ hSmooth p q := by
    rw [show A z = abelDualToNormedEquiv C σ hSmooth
      (anchoredLocalAbelLift C σ hSmooth p D ⟨q,hq⟩) from
        anchoredLocalAbelNormedLift_eq C σ hSmooth p D ⟨q,hq⟩]
    exact (abelPeriodMap_eq_anchoredLocalLift C σ hSmooth p D ⟨q,hq⟩).symm
  have hpb : abelPeriodProjection C σ hSmooth p b =
      abelPeriodMap C σ hSmooth p q :=
    abelPeriodProjection_chart C σ hSmooth p _ _
      (abelPeriodChart_mem_source C σ hSmooth p _)
  have hpe : abelPeriodProjection C σ hSmooth p ell = 0 := by
    change abelPeriodProjection C σ hSmooth p (b - A z) = 0
    rw [map_sub, hpb, hpa, sub_self]
  have hproj : ContMDiffAt (𝓘(ℂ, E)) (𝓘(ℂ, E)) ω
      (abelPeriodProjection C σ hSmooth p) b := by
    have H := contMDiffAt_symm_of_mem_maximalAtlas
      (I := 𝓘(ℂ, E)) (n := ω)
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ω)
        (abelPeriodMap C σ hSmooth p q))
      (c.map_source (abelPeriodChart_mem_source C σ hSmooth p _))
    change ContMDiffAt (𝓘(ℂ, E)) (𝓘(ℂ, E)) ω
      ((abelPeriodChart C σ hSmooth p (abelPeriodMap C σ hSmooth p q)).symm) b at H
    rw [abelPeriodChart_symm] at H
    exact H
  have hA : ContDiffAt ℂ ω A z :=
    (anchoredLocalAbelNormedLift_contDiffOn C σ hSmooth p D).contDiffAt
      (isOpen_ball.mem_nhds hq.2)
  have hg : ContMDiffAt (𝓘(ℂ, ℂ)) (𝓘(ℂ, E)) ω
      (fun w => abelPeriodProjection C σ hSmooth p (A w + ell)) z :=
    hproj.comp_of_eq (hA.add contDiffAt_const).contMDiffAt (add_sub_cancel _ _)
  have hchart : ContMDiffAt (𝓘(ℂ, ℂ)) (𝓘(ℂ, ℂ)) ω (φ D.chart) q := by
    have H := contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) (n := ω) D.chart.center)
      (show q ∈ (chartAt ℂ D.chart.center).source from hq.1.1)
    exact H
  apply (hg.comp q hchart).congr_of_eventuallyEq
  filter_upwards [(D.isOpen_domain C σ hSmooth).mem_nhds hq] with x hx
  change abelPeriodMap C σ hSmooth p x =
    abelPeriodProjection C σ hSmooth p (A ((φ D.chart) x) + ell)
  rw [map_add, hpe, add_zero,
    show A ((φ D.chart) x) = abelDualToNormedEquiv C σ hSmooth
      (anchoredLocalAbelLift C σ hSmooth p D ⟨x,hx⟩) from
        anchoredLocalAbelNormedLift_eq C σ hSmooth p D ⟨x,hx⟩]
  exact abelPeriodMap_eq_anchoredLocalLift C σ hSmooth p D ⟨x,hx⟩

end ArithCoh.Archimedean.ThetaFamily
