module

public import RequestProject.Archimedean.ComplexFibreScalarDirichletRegularity
public import RequestProject.Archimedean.ComplexFibreScalarL2MultiplierCoordinates

/-! Smooth exterior cutoffs of the actual completed Dirichlet minimizer
are represented by genuine global smooth scalars, with exact scalar-area L2 equality. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open Metric Filter
open scoped ContDiff Topology InnerProductSpace
namespace ArithCoh.Archimedean

private theorem smooth_cutoff_zero_chart_ball {X : Type*} [TopologicalSpace X]
    (φ : OpenPartialHomeomorph X ℂ) (χ : X → ℂ)
    {W : Set ℂ} (hW : IsOpen W) (hWφ : W ⊆ φ.target)
    {z₀ : ℂ} (hz₀ : z₀ ∈ W) (hn : φ.symm z₀ ∉ tsupport χ) :
    ∃ r > 0, ball z₀ r ⊆ W ∧ ∀ z ∈ ball z₀ r, χ (φ.symm z) = 0 := by
  have hφ : ContinuousAt φ.symm z₀ :=
    (φ.continuousOn_symm z₀ (hWφ hz₀)).continuousAt (φ.open_target.mem_nhds (hWφ hz₀))
  have hevent : ∀ᶠ z in 𝓝 z₀, z ∈ W ∧ χ (φ.symm z) = 0 := by
    filter_upwards [hW.mem_nhds hz₀,
      hφ.preimage_mem_nhds ((isClosed_tsupport χ).isOpen_compl.mem_nhds hn)]
      with z hz hχz
    exact ⟨hz, image_eq_zero_of_notMem_tsupport hχz⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hevent
  exact ⟨r, hr, fun _ hz => (hball hz).1, fun _ hz => (hball hz).2⟩

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance dirichletSmoothCutoffPointTopology : TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance dirichletSmoothCutoffPointMeasurable : MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance dirichletSmoothCutoffPointBorel : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) (a : ℝ)
local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local instance dirichletSmoothCutoffGraphNormedSpace : NormedSpace ℂ G :=
  Submodule.normedSpace (complexFibreIntegratedGlobalGraph C σ hSmooth O P A H)
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H
local notation "J" => complexFibreIntegratedGlobalGraphInput C σ hSmooth O P A H
local notation "V" => complexFibreScalarDirichletVariations C σ hSmooth P A j a
local notation "Ω" => complexFibreScalarDirichletExteriorOpen C σ hSmooth j a

/-- Original scalar smoothness in each genuine frame chart. -/
theorem complexFibreSmoothScalar_contDiffOn_frame
    (χ : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (i : ComplexFibreLineFrameChartIndex C σ O) :
    ContDiffOn ℝ ∞ (fun z => χ.val ((complexFibreLineFrameChart C σ hSmooth O i).symm z))
      (complexFibreLineFrameChart C σ hSmooth O i).target := by
  intro z hz
  exact (complexFibreScalarInChart_contDiffAt C σ hSmooth χ.val i.center z
    χ.property hz.1).contDiffWithinAt

/-- Local smoothness of an exterior-supported multiplier at exterior points. -/
theorem complexFibreScalarDirichletEuler_cutoff_coordinate_locally
    (g : G) (hEuler : ∀ w : V, inner ℂ (D g) (D (w : G)) = 0)
    (χ : complexFibreSmoothScalarSubmodule C σ hSmooth) (i : P.frames) {z₀ : ℂ}
    (hz₀ : z₀ ∈ complexFibreScalarDirichletExteriorPositiveTarget C σ hSmooth P j a i) :
    ∃ W : Set ℂ, IsOpen W ∧ z₀ ∈ W ∧
      W ⊆ complexFibrePartitionPositiveTarget C σ hSmooth O P i ∧
      ∃ F : ℂ → ℂ, ContDiffOn ℝ ∞ F W ∧
        F =ᵐ[volume.restrict W]
          (complexFibreLineL2FiniteCoordinates C σ hSmooth O P A H
            (complexFibreUnitLineL2ScalarMultiplier C σ hSmooth P A χ (J g)) i : ℂ → ℂ) := by
  let φ := complexFibreLineFrameChart C σ hSmooth O i.val
  let U := complexFibreScalarDirichletExteriorPositiveTarget C σ hSmooth P j a i
  obtain ⟨r, hr, hrU, F, hF, hFeq⟩ :=
    complexFibreScalarDirichletEuler_input_coordinate_locally C σ hSmooth P A j a
      g hEuler i U.isOpen
      (complexFibreScalarDirichletExteriorPositiveTarget_subset C σ hSmooth P j a i)
      (complexFibreScalarDirichletExteriorPositiveTarget_avoids C σ hSmooth P j a i) hz₀
  have hrW : ball z₀ r ⊆ complexFibrePartitionPositiveTarget C σ hSmooth O P i := hrU.trans
    (complexFibreScalarDirichletExteriorPositiveTarget_subset C σ hSmooth P j a i)
  refine ⟨ball z₀ r, isOpen_ball, mem_ball_self hr, hrW,
    fun z => χ.val (φ.symm z) * F z, ?_, ?_⟩
  · exact ((complexFibreSmoothScalar_contDiffOn_frame C σ hSmooth χ i.val).mono
      (fun z hz => (hrW hz).1)).mul hF.contDiffOn
  · apply (ae_restrict_iff' isOpen_ball.measurableSet).mpr
    filter_upwards [complexFibreUnitLineL2ScalarMultiplier_coordinates_ae
      C σ hSmooth P A χ i (J g), hFeq] with z hm hf
    intro hz
    rw [hm (hrW hz), hf hz]

/-- Away from the actual multiplier support, the completed coordinate has
the literal zero function as smooth local representative. -/
theorem complexFibreScalarL2Multiplier_zero_coordinate_locally
    (u : ComplexFibreLineL2 C σ hSmooth O P A H)
    (χ : complexFibreSmoothScalarSubmodule C σ hSmooth) (i : P.frames) {z₀ : ℂ}
    (hz₀ : z₀ ∈ complexFibrePartitionPositiveTarget C σ hSmooth O P i)
    (hn : (complexFibreLineFrameChart C σ hSmooth O i.val).symm z₀ ∉ tsupport χ.val) :
    ∃ W : Set ℂ, IsOpen W ∧ z₀ ∈ W ∧
      W ⊆ complexFibrePartitionPositiveTarget C σ hSmooth O P i ∧
      ∃ F : ℂ → ℂ, ContDiffOn ℝ ∞ F W ∧
        F =ᵐ[volume.restrict W]
          (complexFibreLineL2FiniteCoordinates C σ hSmooth O P A H
            (complexFibreUnitLineL2ScalarMultiplier C σ hSmooth P A χ u) i : ℂ → ℂ) := by
  let φ := complexFibreLineFrameChart C σ hSmooth O i.val
  let W := complexFibrePartitionPositiveTarget C σ hSmooth O P i
  obtain ⟨r, hr, hrW, hzero⟩ := smooth_cutoff_zero_chart_ball φ χ.val W.isOpen
    (fun z hz => hz.1) hz₀ hn
  refine ⟨ball z₀ r, isOpen_ball, mem_ball_self hr, hrW,
    fun _ => 0, contDiffOn_const, ?_⟩
  apply (ae_restrict_iff' isOpen_ball.measurableSet).mpr
  filter_upwards [complexFibreUnitLineL2ScalarMultiplier_coordinates_ae
    C σ hSmooth P A χ i u] with z hm
  intro hz
  rw [hm (hrW hz), hzero z hz, zero_mul]

/-- Multiplication by an actual smooth exterior-supported scalar turns the
completed minimizer into an original global smooth line section. -/
theorem complexFibreScalarDirichletEuler_cutoff_smooth_line
    (g : G) (hEuler : ∀ w : V, inner ℂ (D g) (D (w : G)) = 0)
    (χ : complexFibreSmoothScalarSubmodule C σ hSmooth) (hχ : tsupport χ.val ⊆ Ω) :
    ∃ s : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth O ⊤,
      complexFibreLineL2Embedding C σ hSmooth O P A H
        ((complexFibreLineEnergySectionEquiv C σ hSmooth O P A H).symm s) =
      complexFibreUnitLineL2ScalarMultiplier C σ hSmooth P A χ (J g) := by
  apply complexFibreLineL2_exists_smooth_of_locally_smooth_coordinates
    C σ hSmooth O P A H
  intro i z₀ hz₀
  by_cases hp : (complexFibreLineFrameChart C σ hSmooth O i.val).symm z₀ ∈ Ω
  · exact complexFibreScalarDirichletEuler_cutoff_coordinate_locally
      C σ hSmooth P A j a g hEuler χ i ⟨hz₀.1, hp, hz₀.2⟩
  · exact complexFibreScalarL2Multiplier_zero_coordinate_locally
      C σ hSmooth P A (J g) χ i hz₀ (fun h => hp (hχ h))

/-- Exact realization in the actual scalar area L2 space, not merely a
coordinatewise representative assertion. -/
theorem complexFibreScalarDirichletEuler_cutoff_smooth_scalar
    (g : G) (hEuler : ∀ w : V, inner ℂ (D g) (D (w : G)) = 0)
    (χ : complexFibreSmoothScalarSubmodule C σ hSmooth) (hχ : tsupport χ.val ⊆ Ω) :
    ∃ F : complexFibreSmoothScalarSubmodule C σ hSmooth,
      complexFibreSmoothScalarToAreaL2 C σ hSmooth P A F =
        complexFibreScalarAreaL2Multiplier C σ hSmooth P A χ
          (complexFibreScalarEnergyInput C σ hSmooth P A g) := by
  obtain ⟨s, hs⟩ := complexFibreScalarDirichletEuler_cutoff_smooth_line
    C σ hSmooth P A j a g hEuler χ hχ
  let F := (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth).symm s
  have hcore : complexFibreScalarOpenUnitCoreEquiv C σ hSmooth F = s :=
    (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth).apply_symm_apply s
  refine ⟨F, ?_⟩
  calc
    complexFibreSmoothScalarToAreaL2 C σ hSmooth P A F =
        complexFibreUnitLineScalarAreaL2Equiv C σ hSmooth P A
          (complexFibreLineL2Embedding C σ hSmooth O P A H
            ((complexFibreLineEnergySectionEquiv C σ hSmooth O P A H).symm s)) := by
      rw [← hcore]
      exact (complexFibreUnitLineScalarAreaL2Equiv_scalar C σ hSmooth P A F).symm
    _ = complexFibreUnitLineScalarAreaL2Equiv C σ hSmooth P A
        (complexFibreUnitLineL2ScalarMultiplier C σ hSmooth P A χ (J g)) := congrArg _ hs
    _ = _ := complexFibreUnitLineL2ScalarMultiplier_area C σ hSmooth P A χ (J g)

end ArithCoh.Archimedean
end
