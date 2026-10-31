module

public import RequestProject.Archimedean.ComplexFibreGlobalCutoffNegLogSmoothGerm
public import RequestProject.Archimedean.ComplexFibreMultiplicativeGreen
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Actual original fixed-pole regularity away from the pole

The actual singular cutoff has an original smooth scalar germ at every
non-pole point. Adding the constructed original smooth regular part proves
smoothness of the literal normalized potential there. The exact off-pole
exponential formula then proves smoothness of the actual multiplicative
function; its previously proved pole continuity gives global continuity for
this fixed pole. No two-point joint regularity or symmetry is asserted.
All four original publication holds remain in force.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Set Filter
open ArithCoh.Curves
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance greenOffPoleRegularityPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance greenOffPoleRegularityPointT2 :
    T2Space (ComplexRationalPoint C σ) := complexRationalPoint_t2Space C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
  (q : ComplexRationalPoint C σ)

/-- The literal normalized potential has an actual original smooth scalar germ off the pole. -/
theorem complexFibreNormalizedLogPotential_exists_smooth_germ
    (p : ComplexRationalPoint C σ) (hpq : p ≠ q) :
    ∃ s : complexFibreSmoothScalarSubmodule C σ hSmooth,
      complexFibreNormalizedLogPotential C σ hSmooth P A hConnected q =ᶠ[𝓝 p] s.val := by
  obtain ⟨s, hs⟩ := complexFibreGlobalCutoffNegLog_exists_smooth_germ C σ hSmooth q p hpq
  refine ⟨s + complexFibreLogRegularPart C σ hSmooth P A hConnected q, ?_⟩
  filter_upwards [hs] with x hx
  change complexFibreGlobalCutoffNegLog C σ hSmooth q x +
      (complexFibreLogRegularPart C σ hSmooth P A hConnected q).val x =
        s.val x + (complexFibreLogRegularPart C σ hSmooth P A hConnected q).val x
  rw [hx]

/-- Pointwise manifold smoothness of the actual original potential off its fixed pole. -/
theorem complexFibreNormalizedLogPotential_contMDiffAt_of_ne
    (p : ComplexRationalPoint C σ) (hpq : p ≠ q) :
    letI := complexFibreChartedSpace C σ hSmooth
    ContMDiffAt (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) ∞
      (complexFibreNormalizedLogPotential C σ hSmooth P A hConnected q) p := by
  letI := complexFibreChartedSpace C σ hSmooth
  obtain ⟨s, hs⟩ := complexFibreNormalizedLogPotential_exists_smooth_germ C σ hSmooth P A hConnected q p hpq
  exact (s.property p).congr_of_eventuallyEq hs

theorem complexFibreNormalizedLogPotential_contMDiffOn_compl_pole :
    letI := complexFibreChartedSpace C σ hSmooth
    ContMDiffOn (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) ∞
      (complexFibreNormalizedLogPotential C σ hSmooth P A hConnected q) ({q}ᶜ : Set (ComplexRationalPoint C σ)) := by
  letI := complexFibreChartedSpace C σ hSmooth
  intro p hp
  exact (complexFibreNormalizedLogPotential_contMDiffAt_of_ne C σ hSmooth P A hConnected q p hp).contMDiffWithinAt

/-- The actual exponential function is manifold-smooth at every original non-pole point. -/
theorem complexFibreMultiplicativeGreen_contMDiffAt_of_ne
    (p : ComplexRationalPoint C σ) (hpq : p ≠ q) :
    letI := complexFibreChartedSpace C σ hSmooth
    ContMDiffAt (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℝ) ∞
      (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected q) p := by
  letI := complexFibreChartedSpace C σ hSmooth
  have hU := complexFibreNormalizedLogPotential_contMDiffAt_of_ne C σ hSmooth P A hConnected q p hpq
  have hF : ContDiff ℝ ∞ (fun z : ℂ => Real.exp (-z.re)) :=
    Real.contDiff_exp.comp (Complex.reCLM.contDiff.neg)
  have he : complexFibreMultiplicativeGreen C σ hSmooth P A hConnected q =ᶠ[𝓝 p]
      fun x => Real.exp (-(complexFibreNormalizedLogPotential C σ hSmooth P A hConnected q x).re) := by
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hpq] with x hx
    exact complexFibreMultiplicativeGreen_apply_of_ne C σ hSmooth P A hConnected q x hx
  exact (hF.contDiffAt.contMDiffAt.comp p hU).congr_of_eventuallyEq he

theorem complexFibreMultiplicativeGreen_contMDiffOn_compl_pole :
    letI := complexFibreChartedSpace C σ hSmooth
    ContMDiffOn (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℝ) ∞
      (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected q) ({q}ᶜ : Set (ComplexRationalPoint C σ)) := by
  letI := complexFibreChartedSpace C σ hSmooth
  intro p hp
  exact (complexFibreMultiplicativeGreen_contMDiffAt_of_ne C σ hSmooth P A hConnected q p hp).contMDiffWithinAt

/-- For this fixed original pole, continuity holds everywhere on the original point carrier. -/
theorem complexFibreMultiplicativeGreen_continuous :
    Continuous (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected q) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p = q
  · subst p
    exact complexFibreMultiplicativeGreen_continuousAt_pole C σ hSmooth P A hConnected q
  · letI := complexFibreChartedSpace C σ hSmooth
    exact (complexFibreMultiplicativeGreen_contMDiffAt_of_ne C σ hSmooth P A hConnected q p hp).continuousAt

end ArithCoh.Archimedean
