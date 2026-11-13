module

public import RequestProject.Archimedean.ComplexFibreNormalizedLogPotential

/-!
# The constructed continuous regular part at the original logarithmic pole

The genuine cutoff is one near its actual chart coordinate. Thus adding the
literal logarithm to the corrected original potential equals the constructed
original smooth correction minus the actual mean, on an entire neighborhood.
Continuity and the regular-part limit are conclusions of this exact identity.
No global distributional identity is asserted. The four publication holds
in the actual inverse/regularity input closure remain unchanged.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Set Filter TopologicalSpace
open ArithCoh.Curves
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance logRegularPartPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
  (q : ComplexRationalPoint C σ)

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O
  (complexFibreCanonicalUnitFrameChart C σ q)
local notation "Ω" => complexFibreCutoffLogChartTarget C σ hSmooth q
local notation "a" => complexFibreCutoffLogChartPole C σ hSmooth q

/-- Near the actual pole the singular terms cancel literally, not only almost everywhere. -/
theorem complexFibreNormalizedLogPotential_add_log_eventuallyEq :
    (fun z : ℂ => complexFibreNormalizedLogPotential C σ hSmooth P A hConnected q ((φ).symm z) +
      chartLogNormAt a z) =ᶠ[𝓝 a]
        fun z => (complexFibreLogRegularPart C σ hSmooth P A hConnected q).val ((φ).symm z) := by
  have ha : a ∈ Ω := complexFibreCutoffLogChartPole_mem C σ hSmooth q
  have ht : ∀ᶠ z in 𝓝 a, z ∈ Ω := (Ω).isOpen.mem_nhds ha
  have hc := chartLogCutoff_eventuallyEq_one Ω a ha
  filter_upwards [ht, hc] with z hz hχ
  change chartLogCutoff Ω a ha z = 1 at hχ
  have hp := complexFibreGlobalCutoffNegLog_apply C σ hSmooth q ((φ).symm z)
    ((φ).map_target hz)
  rw [(φ).right_inv hz] at hp
  change complexFibreGlobalCutoffNegLog C σ hSmooth q ((φ).symm z) +
      (complexFibreLogRegularPart C σ hSmooth P A hConnected q).val ((φ).symm z) +
        chartLogNormAt a z = _
  rw [hp, chartCutoffNegLogPotential, hχ, one_mul]
  ring

/-- The regular part is the actual original smooth correction minus its computed mean. -/
theorem complexFibreNormalizedLogPotential_add_log_eq_correction_eventually :
    (fun z : ℂ => complexFibreNormalizedLogPotential C σ hSmooth P A hConnected q ((φ).symm z) +
      chartLogNormAt a z) =ᶠ[𝓝 a]
        fun z => (complexFibreChosenLogSmoothCorrection C σ hSmooth P A hConnected q).val ((φ).symm z) -
          complexFibreCutoffNegLogMean C σ hSmooth P A q := by
  simpa only [complexFibreLogRegularPart_apply] using
    complexFibreNormalizedLogPotential_add_log_eventuallyEq C σ hSmooth P A hConnected q

/-- Continuity of the regular part in the genuine original coordinate chart. -/
theorem complexFibreLogRegularPart_chart_continuousAt :
    ContinuousAt
      (fun z : ℂ => (complexFibreLogRegularPart C σ hSmooth P A hConnected q).val ((φ).symm z)) a :=
  (complexFibreLogRegularPart_continuous C σ hSmooth P A hConnected q).continuousAt.comp
    ((φ).continuousAt_symm (complexFibreCutoffLogChartPole_mem C σ hSmooth q))

/-- The corrected singular expression extends continuously across its pole. -/
theorem complexFibreNormalizedLogPotential_add_log_continuousAt :
    ContinuousAt
      (fun z : ℂ => complexFibreNormalizedLogPotential C σ hSmooth P A hConnected q ((φ).symm z) +
        chartLogNormAt a z) a :=
  (complexFibreLogRegularPart_chart_continuousAt C σ hSmooth P A hConnected q).congr_of_eventuallyEq
    (complexFibreNormalizedLogPotential_add_log_eventuallyEq C σ hSmooth P A hConnected q)

/-- The regular-part limit is derived and equals the constructed smooth value at the pole. -/
theorem complexFibreNormalizedLogPotential_regularPart_limit :
    Tendsto
      (fun z : ℂ => complexFibreNormalizedLogPotential C σ hSmooth P A hConnected q ((φ).symm z) +
        chartLogNormAt a z) (𝓝 a)
      (𝓝 ((complexFibreLogRegularPart C σ hSmooth P A hConnected q).val q)) := by
  have hi : (φ).symm a = q :=
    (φ).left_inv (complexFibreLineFrameChart_mem_source C σ hSmooth O
      (complexFibreCanonicalUnitFrameChart C σ q))
  have hr := complexFibreLogRegularPart_chart_continuousAt C σ hSmooth P A hConnected q
  change Tendsto
    (fun z : ℂ => (complexFibreLogRegularPart C σ hSmooth P A hConnected q).val ((φ).symm z))
    (𝓝 a) (𝓝 ((complexFibreLogRegularPart C σ hSmooth P A hConnected q).val ((φ).symm a))) at hr
  rw [hi] at hr
  exact Filter.Tendsto.congr'
    (complexFibreNormalizedLogPotential_add_log_eventuallyEq C σ hSmooth P A hConnected q).symm hr

/-- In particular the usual punctured logarithmic regular-part limit exists. -/
theorem complexFibreNormalizedLogPotential_punctured_regularPart_limit :
    Tendsto
      (fun z : ℂ => complexFibreNormalizedLogPotential C σ hSmooth P A hConnected q ((φ).symm z) +
        chartLogNormAt a z) (𝓝[≠] a)
      (𝓝 ((complexFibreLogRegularPart C σ hSmooth P A hConnected q).val q)) :=
  (complexFibreNormalizedLogPotential_regularPart_limit C σ hSmooth P A hConnected q).mono_left
    nhdsWithin_le_nhds

end ArithCoh.Archimedean
