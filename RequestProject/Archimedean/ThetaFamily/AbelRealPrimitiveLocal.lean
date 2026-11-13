module

public import RequestProject.Archimedean.ThetaFamily.AbelRealPrimitive
public import Mathlib.Analysis.Convex.PathConnected

/-!
# The local chart formula for the actual real primitive

Every physical Abel disk is the inverse-chart image of a genuine complex
ball, hence path connected. Actual paths in that disk identify the global
real primitive with the real part of the checked holomorphic primitive plus
a constant. In particular the constructed global primitive is continuous.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Metric
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O

local instance abelRealPrimitiveLocalPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

theorem AbelChartDisk.image_ball_eq_domain (D : AbelChartDisk C σ hSmooth) :
    (φ D.chart).symm '' ball D.center D.radius = D.domain C σ hSmooth := by
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨(φ D.chart).map_target (D.subordinate hz), ?_⟩
    simpa only [mem_preimage, (φ D.chart).right_inv (D.subordinate hz)] using hz
  · rintro ⟨hq, hz⟩
    exact ⟨(φ D.chart) q, hz, (φ D.chart).left_inv hq⟩

theorem AbelChartDisk.isPathConnected_domain (D : AbelChartDisk C σ hSmooth) :
    IsPathConnected (D.domain C σ hSmooth) := by
  rw [← D.image_ball_eq_domain C σ hSmooth]
  exact ((convex_ball D.center D.radius).isPathConnected
    ⟨D.center, mem_ball_self D.positive⟩).image'
      ((φ D.chart).continuousOn_symm.mono D.subordinate)

variable [ConnectedSpace (ComplexRationalPoint C σ)]

/-- The global real primitive agrees with the actual local analytic primitive. -/
theorem abelRealPrimitive_local_formula (p : ComplexRationalPoint C σ)
    (ω : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth)
    (hperiod : ∀ γ : Path p p, (abelPathIntegral C σ hSmooth γ ω).re = 0)
    (D : AbelChartDisk C σ hSmooth) {q₀ q : ComplexRationalPoint C σ}
    (hq₀ : q₀ ∈ D.domain C σ hSmooth) (hq : q ∈ D.domain C σ hSmooth) :
    abelRealPrimitive C σ hSmooth p ω q = abelRealPrimitive C σ hSmooth p ω q₀ +
      (holomorphicFormLocalPrimitive C σ hSmooth ω D.chart D.center ((φ D.chart) q) -
       holomorphicFormLocalPrimitive C σ hSmooth ω D.chart D.center ((φ D.chart) q₀)).re := by
  let j := (D.isPathConnected_domain C σ hSmooth).joinedIn q₀ hq₀ q hq
  have hγ : range j.somePath ⊆ D.domain C σ hSmooth := by
    rintro _ ⟨t, rfl⟩
    exact j.somePath_mem t
  have h := abelRealPrimitive_add_increment C σ hSmooth p ω hperiod j.somePath
  rw [abelPathIntegral_eq_chartIncrement C σ hSmooth j.somePath D hγ] at h
  simpa only [localAbelChartIncrement, LinearMap.sub_apply, localAbelDualLift_apply] using h

/-- Continuity is derived from the constructed chart formula on the actual disk cover. -/
theorem abelRealPrimitive_continuous (p : ComplexRationalPoint C σ)
    (ω : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth)
    (hperiod : ∀ γ : Path p p, (abelPathIntegral C σ hSmooth γ ω).re = 0) :
    Continuous (abelRealPrimitive C σ hSmooth p ω) := by
  apply continuous_iff_continuousAt.mpr
  intro q₀
  obtain ⟨D, hq₀⟩ := exists_abelChartDisk_at C σ hSmooth q₀
  have hP := (holomorphicFormLocalPrimitive_analyticOnNhd C σ hSmooth ω D.chart
    D.subordinate).continuousOn
  have hc : ContinuousOn (fun q => abelRealPrimitive C σ hSmooth p ω q₀ +
      (holomorphicFormLocalPrimitive C σ hSmooth ω D.chart D.center ((φ D.chart) q) -
       holomorphicFormLocalPrimitive C σ hSmooth ω D.chart D.center ((φ D.chart) q₀)).re)
      (D.domain C σ hSmooth) :=
    continuousOn_const.add (Complex.continuous_re.comp_continuousOn
      ((hP.comp ((φ D.chart).continuousOn.mono inter_subset_left)
        (fun _ h => h.2)).sub continuousOn_const))
  have hu : ContinuousOn (abelRealPrimitive C σ hSmooth p ω) (D.domain C σ hSmooth) :=
    hc.congr (fun q hq => abelRealPrimitive_local_formula C σ hSmooth p ω hperiod D hq₀ hq)
  exact hu.continuousAt ((D.isOpen_domain C σ hSmooth).mem_nhds hq₀)

end ArithCoh.Archimedean.ThetaFamily
