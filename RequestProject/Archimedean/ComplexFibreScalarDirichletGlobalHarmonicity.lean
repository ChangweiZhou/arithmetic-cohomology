module

public import RequestProject.Archimedean.ComplexFibreScalarDirichletSmoothHarmonicity
public import RequestProject.Archimedean.ComplexFibreSmoothExteriorCutoff

/-! Harmonicity of the actual global smooth cutoff realization where the
cutoff is identically one near a point of the genuine exterior. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open Metric Filter
open scoped ContDiff Topology InnerProductSpace
namespace ArithCoh.Archimedean

private theorem chart_ball_with_value_one {X : Type*} [TopologicalSpace X]
    (φ : OpenPartialHomeomorph X ℂ) (χ : X → ℂ)
    {W : Set ℂ} (hW : IsOpen W) (hWφ : W ⊆ φ.target)
    {z₀ : ℂ} (hz₀ : z₀ ∈ W)
    (hone : ∀ᶠ p in 𝓝 (φ.symm z₀), χ p = 1) :
    ∃ r > 0, ball z₀ r ⊆ W ∧ ∀ z ∈ ball z₀ r, χ (φ.symm z) = 1 := by
  have hφ : ContinuousAt φ.symm z₀ :=
    (φ.continuousOn_symm z₀ (hWφ hz₀)).continuousAt (φ.open_target.mem_nhds (hWφ hz₀))
  have hWn : ∀ᶠ z in 𝓝 z₀, z ∈ W := hW.mem_nhds hz₀
  have hevent : ∀ᶠ z in 𝓝 z₀, z ∈ W ∧ χ (φ.symm z) = 1 :=
    hWn.and (hφ.eventually hone)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hevent
  exact ⟨r, hr, fun _ hz => (hball hz).1, fun _ hz => (hball hz).2⟩

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance dirichletGlobalHarmonicityTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance dirichletGlobalHarmonicityMeasurable : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance dirichletGlobalHarmonicityBorel : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) (a : ℝ)
local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local instance dirichletGlobalHarmonicityGraphNormedSpace : NormedSpace ℂ G :=
  Submodule.normedSpace (complexFibreIntegratedGlobalGraph C σ hSmooth O P A H)
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H
local notation "J" => complexFibreIntegratedGlobalGraphInput C σ hSmooth O P A H
local notation "Co" => complexFibreLineL2FiniteCoordinates C σ hSmooth O P A H
local notation "V" => complexFibreScalarDirichletVariations C σ hSmooth P A j a
local notation "Ω" => complexFibreScalarDirichletExteriorOpen C σ hSmooth j a

/-- Exact scalar-area L2 realization is an equality in the original unit-line completion. -/
theorem complexFibreScalarDirichlet_smooth_realization_input
    (g : G) (χ F : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hF : complexFibreSmoothScalarToAreaL2 C σ hSmooth P A F =
      complexFibreScalarAreaL2Multiplier C σ hSmooth P A χ
        (complexFibreScalarEnergyInput C σ hSmooth P A g)) :
    J (complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A F) =
      complexFibreUnitLineL2ScalarMultiplier C σ hSmooth P A χ (J g) := by
  apply (complexFibreUnitLineScalarAreaL2Equiv C σ hSmooth P A).injective
  change complexFibreScalarEnergyInput C σ hSmooth P A
    (complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A F) = _
  rw [complexFibreScalarEnergyInput_ofSmooth, complexFibreUnitLineL2ScalarMultiplier_area]
  exact hF

/-- Actual completed finite coordinates are unchanged on every original
coordinate region where the genuine multiplier equals one. -/
theorem complexFibreUnitLineL2ScalarMultiplier_coordinates_eq_on_one
    (u v : ComplexFibreLineL2 C σ hSmooth O P A H)
    (χ : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hv : v = complexFibreUnitLineL2ScalarMultiplier C σ hSmooth P A χ u)
    (i : P.frames) {U : Set ℂ}
    (hU : U ⊆ complexFibrePartitionPositiveTarget C σ hSmooth O P i)
    (hχ : ∀ z ∈ U, χ.val ((complexFibreLineFrameChart C σ hSmooth O i.val).symm z) = 1) :
    ∀ᵐ z ∂volume, z ∈ U → Co u i z = Co v i z := by
  subst v
  filter_upwards [complexFibreUnitLineL2ScalarMultiplier_coordinates_ae C σ hSmooth P A χ i u]
    with z hz
  intro hzU
  have hm := hz (hU hzU)
  rw [hχ z hzU, one_mul] at hm
  exact hm.symm

/-- The actual global scalar Laplacian vanishes wherever the cutoff is one
near an exterior point. No scalar harmonicity of the realization is assumed. -/
theorem complexFibreScalarDirichletEuler_smooth_realization_laplacian_zero
    (g : G) (hEuler : ∀ w : V, inner ℂ (D g) (D (w : G)) = 0)
    (χ F : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hF : complexFibreSmoothScalarToAreaL2 C σ hSmooth P A F =
      complexFibreScalarAreaL2Multiplier C σ hSmooth P A χ
        (complexFibreScalarEnergyInput C σ hSmooth P A g))
    (p : ComplexRationalPoint C σ) (hp : p ∈ Ω)
    (hχ : ∀ᶠ q in 𝓝 p, χ.val q = 1) :
    (complexFibreSmoothScalarLaplacian C σ hSmooth A F).val p = 0 := by
  obtain ⟨i, hi⟩ := complexFibrePartition_exists_pos C σ hSmooth O P p
  let φ := complexFibreLineFrameChart C σ hSmooth O i.val
  have hpi : p ∈ φ.source := P.support i (subset_tsupport _ (Function.mem_support.mpr hi.ne'))
  let z₀ := φ p
  have hzt : z₀ ∈ φ.target := φ.map_source hpi
  have hzpos : z₀ ∈ complexFibrePartitionPositiveTarget C σ hSmooth O P i := by
    refine ⟨hzt, ?_⟩
    change 0 < P.weight i (φ.symm (φ p))
    rwa [φ.left_inv hpi]
  let W := complexFibreScalarDirichletExteriorPositiveTarget C σ hSmooth P j a i
  have hzw : z₀ ∈ W := by
    refine ⟨hzt, ?_, hzpos.2⟩
    change φ.symm (φ p) ∈ Ω
    rwa [φ.left_inv hpi]
  have hone : ∀ᶠ q in 𝓝 (φ.symm z₀), χ.val q = 1 := by
    simpa only [z₀, φ.left_inv hpi] using hχ
  obtain ⟨r, hr, hrW, hrχ⟩ := chart_ball_with_value_one φ χ.val W.isOpen
    (fun z hz => hz.1) hzw hone
  have hrpos : ball z₀ r ⊆ complexFibrePartitionPositiveTarget C σ hSmooth O P i :=
    hrW.trans (complexFibreScalarDirichletExteriorPositiveTarget_subset C σ hSmooth P j a i)
  have hLap := complexFibreScalarDirichletEuler_smooth_coordinate_laplacian_zero
    C σ hSmooth P A j a g hEuler F i isOpen_ball hrpos
    (fun z hz => complexFibreScalarDirichletExteriorPositiveTarget_avoids
      C σ hSmooth P j a i z (hrW hz))
    (complexFibreUnitLineL2ScalarMultiplier_coordinates_eq_on_one
      C σ hSmooth P A (J g)
        (J (complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A F)) χ
        (complexFibreScalarDirichlet_smooth_realization_input C σ hSmooth P A g χ F hF)
        i hrpos hrχ) (mem_ball_self hr)
  have hglobal := complexFibreSmoothScalarLaplacian_in_chart C σ hSmooth A F i.val z₀ hzt
  change (complexFibreSmoothScalarLaplacian C σ hSmooth A F).val (φ.symm z₀) = _ at hglobal
  change localEuclideanLaplacian (complexFibreScalarInChart C σ hSmooth F.val i.val.center) z₀ = 0 at hLap
  rw [hLap, mul_zero] at hglobal
  simpa only [z₀, φ.left_inv hpi] using hglobal

end ArithCoh.Archimedean
end
