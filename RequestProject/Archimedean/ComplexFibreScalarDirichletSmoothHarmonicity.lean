module

public import RequestProject.Archimedean.ComplexFibreScalarDirichletHarmonicGerm
public import RequestProject.Archimedean.ComplexFibreScalarDirichletSmoothCutoff
public import RequestProject.Archimedean.ComplexFibreSmoothScalarLaplacian

/-! Recovering the literal scalar Laplacian of a smooth realization from its
actual completed finite coordinates and the constructed exterior harmonic germs. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open Metric Filter
open scoped ContDiff Topology InnerProductSpace
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance dirichletSmoothHarmonicityTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance dirichletSmoothHarmonicityMeasurable : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance dirichletSmoothHarmonicityBorel : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) (a : ℝ)
local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local instance dirichletSmoothHarmonicityGraphNormedSpace : NormedSpace ℂ G :=
  Submodule.normedSpace (complexFibreIntegratedGlobalGraph C σ hSmooth O P A H)
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H
local notation "J" => complexFibreIntegratedGlobalGraphInput C σ hSmooth O P A H
local notation "Co" => complexFibreLineL2FiniteCoordinates C σ hSmooth O P A H
local notation "V" => complexFibreScalarDirichletVariations C σ hSmooth P A j a
local notation "B" => OpenPartialHomeomorph.symm (complexFibreLineFrameChart C σ hSmooth O j) ''
  Metric.ball (0 : ℂ) (Real.exp a)

/-- Literal finite-coordinate formula for an original smooth scalar on the
positive original frame target. -/
theorem complexFibreScalarEnergyGraphOfSmooth_coordinate_ae
    (F : complexFibreSmoothScalarSubmodule C σ hSmooth) (i : P.frames) :
    ∀ᵐ z ∂volume, z ∈ complexFibrePartitionPositiveTarget C σ hSmooth O P i →
      Co (J (complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A F)) i z =
        complexFibrePartitionComplexWeightTest C σ hSmooth O P i z *
          (complexFibreCanonicalUnitCoefficient C σ hSmooth i.val z *
            F.val ((complexFibreLineFrameChart C σ hSmooth O i.val).symm z)) := by
  unfold complexFibreScalarEnergyGraphOfSmooth
  rw [complexFibreIntegratedGlobalGraphOfSmooth_input,
    complexFibreLineL2FiniteCoordinates_coe, LinearEquiv.apply_symm_apply]
  change ∀ᵐ z ∂volume, z ∈ complexFibrePartitionPositiveTarget C σ hSmooth O P i →
    chartTestL2 (complexFibrePartitionCoefficientTest C σ hSmooth O P i
      (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth F)) z = _
  filter_upwards [coeFn_chartTestL2 (complexFibrePartitionCoefficientTest C σ hSmooth O P i
    (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth F))] with z hz
  intro hpos
  rw [hz, complexFibrePartitionCoefficientTest_apply C σ hSmooth O P i _ hpos.1]
  change (P.weight i ((complexFibreLineFrameChart C σ hSmooth O i.val).symm z) : ℂ) * _ =
    (complexFibrePartitionChartWeight C σ hSmooth O P i z : ℂ) * _
  rw [complexFibrePartitionChartWeight_apply C σ hSmooth O P i hpos.1]
  congr 1

/-- Equality of actual local finite coordinates identifies a genuine smooth
scalar with the constructed harmonic germ, hence its literal Laplacian vanishes. -/
theorem complexFibreScalarDirichletEuler_smooth_coordinate_laplacian_zero
    (g : G) (hEuler : ∀ w : V, inner ℂ (D g) (D (w : G)) = 0)
    (F : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (i : P.frames) {U : Set ℂ} (hU : IsOpen U)
    (hpos : U ⊆ complexFibrePartitionPositiveTarget C σ hSmooth O P i)
    (havoid : ∀ z ∈ U, (complexFibreLineFrameChart C σ hSmooth O i.val).symm z ∉ B)
    (hmatch : ∀ᵐ z ∂volume, z ∈ U → Co (J g) i z =
      Co (J (complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A F)) i z)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    localEuclideanLaplacian
      (fun z => F.val ((complexFibreLineFrameChart C σ hSmooth O i.val).symm z)) z₀ = 0 := by
  obtain ⟨r, hr, hrU, s, hs, hseq, hLap⟩ :=
    complexFibreScalarDirichletEuler_scalar_harmonic_locally
      C σ hSmooth P A j a g hEuler i hU hpos havoid hz₀
  let e := complexFibreCanonicalUnitCoefficient C σ hSmooth i.val
  let f : ℂ → ℂ := fun z => F.val ((complexFibreLineFrameChart C σ hSmooth O i.val).symm z)
  have hae : (fun z => e z * f z) =ᵐ[volume.restrict (ball z₀ r)] s := by
    apply (ae_restrict_iff' isOpen_ball.measurableSet).mpr
    filter_upwards [hseq, hmatch,
      complexFibreScalarEnergyGraphOfSmooth_coordinate_ae C σ hSmooth P A F i]
      with z hsz hm hf
    intro hz
    have hp := hpos (hrU hz)
    have hc : complexFibrePartitionComplexWeightTest C σ hSmooth O P i z ≠ 0 := by
      change (complexFibrePartitionChartWeight C σ hSmooth O P i z : ℂ) ≠ 0
      rw [complexFibrePartitionChartWeight_apply C σ hSmooth O P i hp.1]
      exact Complex.ofReal_ne_zero.mpr hp.2.ne'
    rw [hsz hz, hm (hrU hz), hf hp]
    exact (mul_div_cancel_left₀ _ hc).symm
  have hecont : ContinuousOn e (ball z₀ r) :=
    (complexFibreCanonicalUnitCoefficient_analyticOnNhd C σ hSmooth i.val).continuousOn.mono
      (fun z hz => (hpos (hrU hz)).1)
  have hfcont : ContinuousOn f (ball z₀ r) :=
    (complexFibreSmoothScalar_contDiffOn_frame C σ hSmooth F i.val).continuousOn.mono
      (fun z hz => (hpos (hrU hz)).1)
  have heq : EqOn (fun z => e z * f z) s (ball z₀ r) :=
    Measure.eqOn_open_of_ae_eq hae isOpen_ball (hecont.mul hfcont) hs.continuous.continuousOn
  have hfg : f =ᶠ[𝓝 z₀] (fun z => s z / e z) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with z hz
    have he0 := complexFibreCanonicalUnitCoefficient_ne_zero C σ hSmooth i.val z
      (hpos (hrU hz)).1
    apply (eq_div_iff he0).mpr
    simpa only [mul_comm] using heq hz
  change localEuclideanLaplacian f z₀ = 0
  unfold localEuclideanLaplacian
  rw [(hfg.fderiv (𝕜 := ℝ)).fderiv_eq]
  exact hLap (mem_ball_self hr)

end ArithCoh.Archimedean
end
