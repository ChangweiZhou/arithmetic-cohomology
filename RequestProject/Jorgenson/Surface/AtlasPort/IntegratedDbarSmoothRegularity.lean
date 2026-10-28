module

public import RequestProject.Jorgenson.Surface.AtlasPort.OpenLineLocalDolbeault
public import RequestProject.Jorgenson.Surface.AtlasPort.DbarCutoffCancellation
public import RequestProject.Jorgenson.Surface.AtlasPort.AdjointMetricRecovery
public import RequestProject.Jorgenson.Surface.AtlasPort.LineL2SmoothReconstruction
public import RequestProject.Archimedean.ChartWeakDbarDivision
public import RequestProject.Archimedean.ChartSmoothRepresentativeGluing

/-! Weak primitives of actual smooth line-valued forms are original smooth
sections. The cutoff cancellation, scalar regularity, overlap compatibility
and reconstruction are all proved for the original completed carriers. -/
@[expose] public noncomputable section
open CategoryTheory TopologicalSpace Set MeasureTheory Metric

open scoped Topology Distributions ContDiff
namespace ArithCoh.Archimedean.AtlasPort
variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false
variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

theorem complexFibreOriginalFormCoefficient_contDiffOn
    (α : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤)
    (i : 𝔛.ι) :
    ContDiffOn ℝ ∞ (complexFibreOriginalFormCoefficient 𝔛 α i)
      (complexFibreLineFrameChart 𝔛 i).target := by
  classical
  obtain ⟨F, hF, heq⟩ := complexFibreOpenLine01_exists_smoothCoefficient 𝔛 ⊤ α i
  apply (hF.mono (fun _ hz => ⟨hz, mem_univ _⟩)).congr
  intro z hz
  rw [complexFibreOriginalFormCoefficient, dif_pos hz]
  exact (heq ⟨z, hz, mem_univ _⟩).symm

/-- The actual weighted coordinate of a weak primitive of a smooth form has
smooth local representatives wherever its partition weight is positive. -/
theorem complexFibreIntegratedGlobalGraph_smooth_coordinate_locally
    (g : complexFibreIntegratedGlobalGraph 𝔛 P A H)
    (α : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤)
    (hg : complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H g =
      complexFibreSmoothFormToL2 𝔛 P H α)
    (i : P.frames) {a : ℂ}
    (ha : a ∈ complexFibrePartitionPositiveTarget 𝔛 P i) :
    ∃ r > 0, ball a r ⊆ complexFibrePartitionPositiveTarget 𝔛 P i ∧
      ∃ f : ℂ → ℂ, ContDiff ℝ ∞ f ∧
        (∀ᵐ z ∂volume, z ∈ ball a r → f z =
          complexFibreLineL2FiniteCoordinates 𝔛 P A H
            (complexFibreIntegratedGlobalGraphInput 𝔛 P A H g) i z) := by
  let U := complexFibrePartitionPositiveTarget 𝔛 P i
  let c := complexFibrePartitionComplexWeightTest 𝔛 P i
  let u := complexFibreLineL2FiniteCoordinates 𝔛 P A H
    (complexFibreIntegratedGlobalGraphInput 𝔛 P A H g) i
  let e := complexFibreLineL2DbarError 𝔛 P A H i
    (complexFibreIntegratedGlobalGraphInput 𝔛 P A H g)
  let v := complexFibreFormL2FiniteCoordinates 𝔛 P H
    (complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H g) i + e
  let q := complexFibreOriginalFormCoefficient 𝔛 α i.val
  have hc (z : ℂ) (hz : z ∈ U) : c z ≠ 0 := by
    change (complexFibrePartitionChartWeight 𝔛 P i z : ℂ) ≠ 0
    rw [complexFibrePartitionChartWeight_apply 𝔛 P i hz.1]
    exact Complex.ofReal_ne_zero.mpr hz.2.ne'
  have hweak : ChartHasWeakDbar u v :=
    complexFibreIntegratedGlobalGraph_hasWeakDbar 𝔛 P A H i g
  have hrhs : ∀ᵐ z ∂volume, z ∈ U → v z = c z * q z + e z := by
    have hcoord := complexFibreFormL2CoordinateProjection_ofSmooth_ae 𝔛 P H i α
    have hadd := Lp.coeFn_add
      (complexFibreFormL2FiniteCoordinates 𝔛 P H
        (complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H g) i) e
    filter_upwards [hcoord, hadd] with z hcz haz
    intro _
    change _ = _ at haz
    rw [haz]
    rw [hg]
    change complexFibreFormL2CoordinateProjection 𝔛 P H i
      (complexFibreSmoothFormToL2 𝔛 P H α) z + e z = _
    rw [hcz]
    rfl
  have herr : ∀ᵐ z ∂volume, z ∈ U → c z * e z = localDbar c z * u z := by
    filter_upwards [complexFibreDbarCutoffCancellation_ae 𝔛 P A H i
      (complexFibreIntegratedGlobalGraphInput 𝔛 P A H g)] with z hz
    exact fun hzU => hz (hc z hzU)
  obtain ⟨r, hr, hrU, f, hf, hfe, _⟩ :=
    hweak.exists_smooth_quotient_of_cutoff_error U.isOpen c.contDiff.contDiffOn hc
      ((complexFibreOriginalFormCoefficient_contDiffOn 𝔛 α i.val).mono
        (fun _ hz => hz.1)) hrhs herr ha
  refine ⟨r, hr, hrU, fun z => c z * f z, c.contDiff.mul hf, ?_⟩
  filter_upwards [hfe] with z hz
  intro hzB
  rw [hz hzB]
  exact mul_div_cancel₀ _ (hc z (hrU hzB))

/-- A weak primitive whose derivative is a genuine smooth form is the
embedding of an original global smooth section. -/
theorem complexFibreIntegratedGlobalGraph_exists_smooth_input
    (g : complexFibreIntegratedGlobalGraph 𝔛 P A H)
    (α : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤)
    (hg : complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H g =
      complexFibreSmoothFormToL2 𝔛 P H α) :
    ∃ s : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤,
      complexFibreLineL2Embedding 𝔛 P A H
        ((complexFibreLineEnergySectionEquiv 𝔛 P A H).symm s) =
        complexFibreIntegratedGlobalGraphInput 𝔛 P A H g := by
  classical
  have hex (i : P.frames) : ∃ v : ℂ → ℂ,
      ContDiffOn ℝ ∞ v (complexFibrePartitionPositiveTarget 𝔛 P i) ∧
      v =ᵐ[volume.restrict (complexFibrePartitionPositiveTarget 𝔛 P i)]
        complexFibreLineL2FiniteCoordinates 𝔛 P A H
          (complexFibreIntegratedGlobalGraphInput 𝔛 P A H g) i := by
    apply exists_contDiffOn_ae_eq_of_local
      (complexFibrePartitionPositiveTarget 𝔛 P i).isOpen
    intro a ha
    obtain ⟨r, hr, hrU, f, hf, heq⟩ :=
      complexFibreIntegratedGlobalGraph_smooth_coordinate_locally 𝔛 P A H g α hg i ha
    exact ⟨ball a r, isOpen_ball, mem_ball_self hr, hrU, f, hf.contDiffOn,
      (ae_restrict_iff' isOpen_ball.measurableSet).mpr heq⟩
  choose v hv heq using hex
  exact complexFibreLineL2_exists_smooth_of_smooth_coordinates 𝔛 P A H _ v hv
    (fun i => (heq i).symm)

/-- Exactness in the completed graph implies literal smooth exactness. -/
theorem complexFibreIntegratedGlobalGraph_smooth_primitive
    (g : complexFibreIntegratedGlobalGraph 𝔛 P A H)
    (α : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤)
    (hg : complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H g =
      complexFibreSmoothFormToL2 𝔛 P H α) :
    ∃ s : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤,
      complexFibreOpenLineDbar 𝔛 ⊤ s = α := by
  obtain ⟨s, hs⟩ := complexFibreIntegratedGlobalGraph_exists_smooth_input 𝔛 P A H g α hg
  let gs := complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H
    ((complexFibreLineEnergySectionEquiv 𝔛 P A H).symm s)
  have hgs : gs = g := (complexFibreIntegratedGlobalGraphInput_injective 𝔛 P A H) hs
  apply Exists.intro s
  apply complexFibreSmoothFormToL2_injective 𝔛 P H
  have he := congrArg (complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H) hgs
  rw [hg] at he
  change complexFibreSmoothFormToL2 𝔛 P H
    (complexFibreOpenLineDbar 𝔛 ⊤
      (complexFibreLineEnergySectionEquiv 𝔛 P A H
        ((complexFibreLineEnergySectionEquiv 𝔛 P A H).symm s))) = _ at he
  simpa only [LinearEquiv.apply_symm_apply] using he

end ArithCoh.Archimedean.AtlasPort