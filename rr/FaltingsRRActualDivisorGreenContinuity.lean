import FaltingsRRActualResiduePointGreenCore
import RequestProject.Archimedean.ComplexFibreHausdorff
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Opposite Filter Set
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor ArithCoh.Archimedean
open scoped Topology
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
local instance divisorGreenPointTopology : TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance divisorGreenPointT2 : T2Space (ComplexRationalPoint C σ) := complexRationalPoint_t2Space C σ
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

/-- Narrow continuity attachment for the OTHER-support factors in
`originalDivisorGreen_cartier_ratio_limit`. The accepted cutoff potential
and Green construction are reused literally;no inverse/PDE is rebuilt. -/
theorem originalCutoffNegLog_continuousAt_of_ne
    (p q : ComplexRationalPoint C σ) (hqp : q ≠ p) :
    ContinuousAt (complexFibreGlobalCutoffNegLog C σ hSmooth p) q := by
  let φ := complexFibreLineFrameChart C σ hSmooth O (complexFibreCanonicalUnitFrameChart C σ p)
  let Ω := complexFibreCutoffLogChartTarget C σ hSmooth p
  let a := complexFibreCutoffLogChartPole C σ hSmooth p
  let ha := complexFibreCutoffLogChartPole_mem C σ hSmooth p
  let F := chartCutoffNegLogPotential Ω a ha
  have hp : p ∈ φ.source := complexFibreLineFrameChart_mem_source C σ hSmooth O _
  by_cases hq : q ∈ φ.source
  · have hne : φ q ≠ a := by
      intro he;apply hqp;exact φ.injOn hq hp he
    have hlog : ContinuousAt (chartLogNormAt a) (φ q) := by
      unfold chartLogNormAt chartLogNorm
      have hn : ContinuousAt (fun z : ℂ => ‖z-a‖) (φ q) :=
        (continuousAt_id.sub continuousAt_const).norm
      exact Complex.continuous_ofReal.continuousAt.comp
        (hn.log (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))
    have hF : ContinuousAt F (φ q) :=
      (((chartLogCutoff Ω a ha).contDiff.continuous.continuousAt).mul hlog).neg
    have he : complexFibreGlobalCutoffNegLog C σ hSmooth p =ᶠ[𝓝 q] fun x => F (φ x) := by
      filter_upwards [φ.open_source.mem_nhds hq] with x hx
      exact complexFibreGlobalCutoffNegLog_apply C σ hSmooth p x hx
    exact (hF.comp (φ.continuousAt hq)).congr_of_eventuallyEq he
  · let S := tsupport (chartLogCutoff Ω a ha)
    have hS : IsCompact S := (chartLogCutoff Ω a ha).hasCompactSupport
    have hST : S ⊆ φ.target := (chartLogCutoff Ω a ha).tsupport_subset
    have hK : IsCompact (φ.symm '' S) := hS.image_of_continuousOn (φ.symm.continuousOn.mono hST)
    have hqK : q ∉ φ.symm '' S := by
      rintro ⟨z,hz,rfl⟩;exact hq (φ.map_target (hST hz))
    have he : complexFibreGlobalCutoffNegLog C σ hSmooth p =ᶠ[𝓝 q] fun _ => (0 : ℂ) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hqK] with x hx
      by_cases hxφ : x ∈ φ.source
      · rw [complexFibreGlobalCutoffNegLog_apply C σ hSmooth p x hxφ]
        apply chartCutoffNegLogPotential_eq_zero_off_cutoff
        intro hz
        apply hx
        exact ⟨φ x,hz,φ.left_inv hxφ⟩
      · exact complexFibreGlobalCutoffNegLog_eq_zero C σ hSmooth p x hxφ
    exact continuousAt_const.congr_of_eventuallyEq he

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
/-- Actual off-pole Green continuity,used only to attach the finite product
of OTHER support factors to the canonical Cartier norm ratio. -/
theorem originalMultiplicativeGreen_continuousAt_of_ne
    (p q : ComplexRationalPoint C σ) (hqp : q ≠ p) :
    ContinuousAt (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected p) q := by
  have hpot : ContinuousAt (complexFibreNormalizedLogPotential C σ hSmooth P A hConnected p) q :=
    (originalCutoffNegLog_continuousAt_of_ne C σ hSmooth p q hqp).add
      (complexFibreLogRegularPart_continuous C σ hSmooth P A hConnected p).continuousAt
  have he : complexFibreMultiplicativeGreen C σ hSmooth P A hConnected p =ᶠ[𝓝 q]
      fun x => Real.exp (-(complexFibreNormalizedLogPotential C σ hSmooth P A hConnected p x).re) := by
    filter_upwards [eventually_ne_nhds hqp] with x hx
    exact complexFibreMultiplicativeGreen_apply_of_ne C σ hSmooth P A hConnected p x hx
  exact (Real.continuous_exp.continuousAt.comp
    ((Complex.continuous_re.continuousAt.comp hpot).neg)).congr_of_eventuallyEq he
end ArithCoh.Faltings.RiemannRochConstruction
