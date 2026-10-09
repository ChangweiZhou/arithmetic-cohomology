module

public import RequestProject.Archimedean.ComplexFibreOpenLineLocalDolbeault
public import RequestProject.Archimedean.ComplexFibreDbarCutoffCancellation
public import RequestProject.Archimedean.ComplexFibreAdjointMetricRecovery
public import RequestProject.Archimedean.ComplexFibreLineL2SmoothReconstruction
public import RequestProject.Archimedean.ChartWeakDbarDivision
public import RequestProject.Archimedean.ChartSmoothRepresentativeGluing

/-! Weak primitives of actual smooth line-valued forms are original smooth
sections. The cutoff cancellation, scalar regularity, overlap compatibility
and reconstruction are all proved for the original completed carriers. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Metric
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology Distributions ContDiff
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)
local instance integratedSmoothRegularityPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

theorem complexFibreOriginalFormCoefficient_contDiffOn
    (α : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (i : ComplexFibreLineFrameChartIndex C σ L) :
    ContDiffOn ℝ ∞ (complexFibreOriginalFormCoefficient C σ hSmooth L α i)
      (complexFibreLineFrameChart C σ hSmooth L i).target := by
  classical
  obtain ⟨F, hF, heq⟩ := complexFibreOpenLine01_exists_smoothCoefficient C σ hSmooth L ⊤ α i
  apply (hF.mono (fun _ hz => ⟨hz, mem_univ _⟩)).congr
  intro z hz
  rw [complexFibreOriginalFormCoefficient, dif_pos hz]
  exact (heq ⟨z, hz, mem_univ _⟩).symm

/-- The actual weighted coordinate of a weak primitive of a smooth form has
smooth local representatives wherever its partition weight is positive. -/
theorem complexFibreIntegratedGlobalGraph_smooth_coordinate_locally
    (g : complexFibreIntegratedGlobalGraph C σ hSmooth L P A H)
    (α : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (hg : complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H g =
      complexFibreSmoothFormToL2 C σ hSmooth L P H α)
    (i : P.frames) {a : ℂ}
    (ha : a ∈ complexFibrePartitionPositiveTarget C σ hSmooth L P i) :
    ∃ r > 0, ball a r ⊆ complexFibrePartitionPositiveTarget C σ hSmooth L P i ∧
      ∃ f : ℂ → ℂ, ContDiff ℝ ∞ f ∧
        (∀ᵐ z ∂volume, z ∈ ball a r → f z =
          complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H
            (complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H g) i z) := by
  let U := complexFibrePartitionPositiveTarget C σ hSmooth L P i
  let c := complexFibrePartitionComplexWeightTest C σ hSmooth L P i
  let u := complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H
    (complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H g) i
  let e := complexFibreLineL2DbarError C σ hSmooth L P A H i
    (complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H g)
  let v := complexFibreFormL2FiniteCoordinates C σ hSmooth L P H
    (complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H g) i + e
  let q := complexFibreOriginalFormCoefficient C σ hSmooth L α i.val
  have hc (z : ℂ) (hz : z ∈ U) : c z ≠ 0 := by
    change (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) ≠ 0
    rw [complexFibrePartitionChartWeight_apply C σ hSmooth L P i hz.1]
    exact Complex.ofReal_ne_zero.mpr hz.2.ne'
  have hweak : ChartHasWeakDbar u v :=
    complexFibreIntegratedGlobalGraph_hasWeakDbar C σ hSmooth L P A H i g
  have hrhs : ∀ᵐ z ∂volume, z ∈ U → v z = c z * q z + e z := by
    have hcoord := complexFibreFormL2CoordinateProjection_ofSmooth_ae C σ hSmooth L P H i α
    have hadd := Lp.coeFn_add
      (complexFibreFormL2FiniteCoordinates C σ hSmooth L P H
        (complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H g) i) e
    filter_upwards [hcoord, hadd] with z hcz haz
    intro _
    change _ = _ at haz
    rw [haz]
    rw [hg]
    change complexFibreFormL2CoordinateProjection C σ hSmooth L P H i
      (complexFibreSmoothFormToL2 C σ hSmooth L P H α) z + e z = _
    rw [hcz]
    rfl
  have herr : ∀ᵐ z ∂volume, z ∈ U → c z * e z = localDbar c z * u z := by
    filter_upwards [complexFibreDbarCutoffCancellation_ae C σ hSmooth L P A H i
      (complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H g)] with z hz
    exact fun hzU => hz (hc z hzU)
  obtain ⟨r, hr, hrU, f, hf, hfe, _⟩ :=
    hweak.exists_smooth_quotient_of_cutoff_error U.isOpen c.contDiff.contDiffOn hc
      ((complexFibreOriginalFormCoefficient_contDiffOn C σ hSmooth L α i.val).mono
        (fun _ hz => hz.1)) hrhs herr ha
  refine ⟨r, hr, hrU, fun z => c z * f z, c.contDiff.mul hf, ?_⟩
  filter_upwards [hfe] with z hz
  intro hzB
  rw [hz hzB]
  exact mul_div_cancel₀ _ (hc z (hrU hzB))

/-- A weak primitive whose derivative is a genuine smooth form is the
embedding of an original global smooth section. -/
theorem complexFibreIntegratedGlobalGraph_exists_smooth_input
    (g : complexFibreIntegratedGlobalGraph C σ hSmooth L P A H)
    (α : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (hg : complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H g =
      complexFibreSmoothFormToL2 C σ hSmooth L P H α) :
    ∃ s : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤,
      complexFibreLineL2Embedding C σ hSmooth L P A H
        ((complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).symm s) =
        complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H g := by
  classical
  have hex (i : P.frames) : ∃ v : ℂ → ℂ,
      ContDiffOn ℝ ∞ v (complexFibrePartitionPositiveTarget C σ hSmooth L P i) ∧
      v =ᵐ[volume.restrict (complexFibrePartitionPositiveTarget C σ hSmooth L P i)]
        complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H
          (complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H g) i := by
    apply exists_contDiffOn_ae_eq_of_local
      (complexFibrePartitionPositiveTarget C σ hSmooth L P i).isOpen
    intro a ha
    obtain ⟨r, hr, hrU, f, hf, heq⟩ :=
      complexFibreIntegratedGlobalGraph_smooth_coordinate_locally C σ hSmooth L P A H g α hg i ha
    exact ⟨ball a r, isOpen_ball, mem_ball_self hr, hrU, f, hf.contDiffOn,
      (ae_restrict_iff' isOpen_ball.measurableSet).mpr heq⟩
  choose v hv heq using hex
  exact complexFibreLineL2_exists_smooth_of_smooth_coordinates C σ hSmooth L P A H _ v hv
    (fun i => (heq i).symm)

/-- Exactness in the completed graph implies literal smooth exactness. -/
theorem complexFibreIntegratedGlobalGraph_smooth_primitive
    (g : complexFibreIntegratedGlobalGraph C σ hSmooth L P A H)
    (α : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (hg : complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H g =
      complexFibreSmoothFormToL2 C σ hSmooth L P H α) :
    ∃ s : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤,
      complexFibreOpenLineDbar C σ hSmooth L ⊤ s = α := by
  obtain ⟨s, hs⟩ := complexFibreIntegratedGlobalGraph_exists_smooth_input C σ hSmooth L P A H g α hg
  let gs := complexFibreIntegratedGlobalGraphOfSmooth C σ hSmooth L P A H
    ((complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).symm s)
  have hgs : gs = g := (complexFibreIntegratedGlobalGraphInput_injective C σ hSmooth L P A H) hs
  apply Exists.intro s
  apply complexFibreSmoothFormToL2_injective C σ hSmooth L P H
  have he := congrArg (complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H) hgs
  rw [hg] at he
  change complexFibreSmoothFormToL2 C σ hSmooth L P H
    (complexFibreOpenLineDbar C σ hSmooth L ⊤
      (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H
        ((complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).symm s))) = _ at he
  simpa only [LinearEquiv.apply_symm_apply] using he

end ArithCoh.Archimedean
