import FaltingsRRActualGreenCutoffL2
import RequestProject.RelativeCanonical.LCIAtlasCore
import RequestProject.Archimedean.ComplexFibreNormalizedGreenPotential

/-! ACTUAL arithmetic-surface normalized Green is L2 for its SAME original
area. The cutoff,chart support,measure transport and smooth correction are
constructed data;no Green integrability/operator-compatibility premise.
Current-source-qualified original analytic inputs retain their exact
historical scoped provenance. No abstract spectral Green or intrinsic
metric identification is inferred from this L2 producer. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace MeasureTheory Set
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open scoped Topology Distributions
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- The ORIGINAL constructed chart cutoff supplies its own smooth/compact
certificate,so no cutoff or singularity regularity input is supplied. -/
theorem actualGreenConstructedCutoff_memLp_two (Ω : Opens ℂ) (a : ℂ) (ha : a ∈ Ω) :
    MemLp (chartCutoffNegLogPotential Ω a ha) 2 volume := by
  simpa only [chartCutoffNegLogPotential,chartLogNormAt] using
    (actualGreenLogNormAt_cutoff_memLp_two a (chartLogCutoff Ω a ha)
      (chartLogCutoff Ω a ha).contDiff.continuous
      (chartLogCutoff Ω a ha).hasCompactSupport).neg

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local instance : TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) := complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
local instance : MeasurableSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) := borel (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)
local instance : BorelSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) := ⟨rfl⟩
variable (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

include P A in
/-- Square integrability transported through the ACTUAL original Borel chart
extension and SAME original area density,including its singular pole. -/
theorem actualGreenGlobalCutoff_memLp_two (q : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :
    MemLp (complexFibreGlobalCutoffNegLog C.toProjectiveFlatRelativeCurve σ hSmooth q) 2 (complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) := by
  let Ω := complexFibreCutoffLogChartTarget C.toProjectiveFlatRelativeCurve σ hSmooth q
  let a := complexFibreCutoffLogChartPole C.toProjectiveFlatRelativeCurve σ hSmooth q
  let ha : a ∈ Ω := complexFibreCutoffLogChartPole_mem C.toProjectiveFlatRelativeCurve σ hSmooth q
  let j := complexFibreCanonicalUnitFrameChart C.toProjectiveFlatRelativeCurve σ q
  let g := chartCutoffNegLogPotential Ω a ha
  have hgm : Measurable g := chartCutoffNegLogPotential_measurable Ω a ha
  have hg : MemLp g 2 volume := actualGreenConstructedCutoff_memLp_two Ω a ha
  have hs : Integrable (fun z => ‖g z‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hgm.aestronglyMeasurable).mp hg
  have hi := complexFibreBorelChartExtension_integrable C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A j
    (fun z => ((‖g z‖ ^ 2 : ℝ) : ℂ))
    (Complex.measurable_ofReal.comp (hgm.norm.pow_const 2)) hs.ofReal
    (tsupport (chartLogCutoff Ω a ha)) (chartLogCutoff Ω a ha).hasCompactSupport
    (chartLogCutoff Ω a ha).tsupport_subset
    (by
      intro z hz
      have he : g z = 0 := chartCutoffNegLogPotential_eq_zero_off_cutoff Ω a ha hz
      simp [he])
  have heq (p : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :
      (complexFibreBorelChartExtension C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j (fun z => ((‖g z‖ ^ 2 : ℝ) : ℂ)) p).re =
      ‖complexFibreGlobalCutoffNegLog C.toProjectiveFlatRelativeCurve σ hSmooth q p‖ ^ 2 := by
    change (complexFibreBorelChartExtension C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j (fun z => ((‖g z‖ ^ 2 : ℝ) : ℂ)) p).re =
      ‖complexFibreBorelChartExtension C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j g p‖ ^ 2
    by_cases hp : p ∈ (complexFibreLineFrameChart C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).source
    · simp only [complexFibreBorelChartExtension,Set.indicator_of_mem hp,Complex.ofReal_re]
    · simp [complexFibreBorelChartExtension,hp]
  have hsGlobal : Integrable (fun p => ‖complexFibreGlobalCutoffNegLog C.toProjectiveFlatRelativeCurve σ hSmooth q p‖ ^ 2) (complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) :=
    hi.re.congr (Filter.Eventually.of_forall heq)
  exact (memLp_two_iff_integrable_sq_norm
    (complexFibreGlobalCutoffNegLog_measurable C.toProjectiveFlatRelativeCurve σ hSmooth q).aestronglyMeasurable).mpr hsGlobal

include P A in
/-- The SAME actual normalized original potential is L2;its logarithmic and
smooth terms are controlled separately by PROVED original constructions. -/
theorem actualGreenNormalizedPotential_memLp_two
    (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))
    (q : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :
    MemLp (complexFibreNormalizedLogPotential C.toProjectiveFlatRelativeCurve σ hSmooth P A hConnected q) 2 (complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) := by
  let v := complexFibreLogRegularPart C.toProjectiveFlatRelativeCurve σ hSmooth P A hConnected q
  have hv : Continuous v.val := complexFibreLogRegularPart_continuous C.toProjectiveFlatRelativeCurve σ hSmooth P A hConnected q
  have hs := complexFibreGlobalAreaMeasure_integrable C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A
    (fun p => ((‖v.val p‖ ^ 2 : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp (hv.norm.pow 2))
  have hs' : Integrable (fun p => ‖v.val p‖ ^ 2) (complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) := by
    simpa only [Complex.ofReal_re] using hs.re
  have hvLp : MemLp v.val 2 (complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) :=
    (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mpr hs'
  simpa only [complexFibreNormalizedLogPotential,Pi.add_apply] using
    (actualGreenGlobalCutoff_memLp_two C σ hSmooth P A q).add hvLp

end ArithCoh.Faltings.RiemannRochConstruction
