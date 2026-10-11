module

public import RequestProject.Archimedean.ComplexFibreScalarDirichletRegularity
public import RequestProject.Archimedean.ComplexFibreCanonicalUnitScalarHarmonicity

set_option autoImplicit false

/-! The actual constrained minimizer has literal local scalar-harmonic
representatives off its fixed disk. Both weak equations and the canonical
unit metric are used, preserving the original finite-coordinate identity. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open Metric
open scoped ContDiff Topology Distributions InnerProductSpace
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance dirichletHarmonicGermPointTopology : TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance dirichletHarmonicGermPointMeasurable : MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance dirichletHarmonicGermPointBorel : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) (a : ℝ)
local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local instance dirichletHarmonicGermGraphNormedSpace : NormedSpace ℂ G :=
  Submodule.normedSpace (complexFibreIntegratedGlobalGraph C σ hSmooth O P A H)
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H
local notation "V" => complexFibreScalarDirichletVariations C σ hSmooth P A j a
local notation "B" => OpenPartialHomeomorph.symm (complexFibreLineFrameChart C σ hSmooth O j) ''
  Metric.ball (0 : ℂ) (Real.exp a)

theorem complexFibreScalarDirichletEuler_analytic_coordinate_locally
    (g : G) (hEuler : ∀ w : V, inner ℂ (D g) (D (w : G)) = 0)
    (i : P.frames) {U : Set ℂ} (hU : IsOpen U)
    (hpos : U ⊆ complexFibrePartitionPositiveTarget C σ hSmooth O P i)
    (havoid : ∀ z ∈ U, (complexFibreLineFrameChart C σ hSmooth O i.val).symm z ∉ B)
    {z₀ : ℂ} (ha : z₀ ∈ U) :
    ∃ r > 0, ball z₀ r ⊆ U ∧ ∃ Q : ℂ → ℂ,
      ContDiff ℝ ∞ Q ∧ AnalyticOnNhd ℂ Q (ball z₀ r) ∧
      (∀ᵐ z ∂volume, z ∈ ball z₀ r →
        complexFibreFormL2FiniteCoordinates C σ hSmooth O P H (D g) i z =
          complexFibrePartitionComplexWeightTest C σ hSmooth O P i z * star (Q z) /
            ((H).weight i.val z : ℂ)) := by
  let η := D g
  let c := complexFibrePartitionComplexWeightTest C σ hSmooth O P i
  let u := complexFibreFormL2MetricCutoff C σ hSmooth O P H i η
  have hc (z : ℂ) (hz : z ∈ U) : c z ≠ 0 := by
    change (complexFibrePartitionChartWeight C σ hSmooth O P i z : ℂ) ≠ 0
    rw [complexFibrePartitionChartWeight_apply C σ hSmooth O P i (hpos hz).1]
    exact Complex.ofReal_ne_zero.mpr (hpos hz).2.ne'
  obtain ⟨r, hr, hrU, F, hF, hFan, hFeq⟩ :=
    complexFibreScalarDirichletEuler_derivative_analytic_locally
      C σ hSmooth P A j a g hEuler i hU hpos havoid ha
  let f : ℂ → ℂ := fun z => c z * star (F z) / ((H).weight i.val z : ℂ)
  have hH : ContDiffOn ℝ ∞ (fun z => ((H).weight i.val z : ℂ)) (ball z₀ r) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (((H).smooth i.val).mono (fun z hz => (hpos (hrU hz)).1))
  have hHne (z : ℂ) (hz : z ∈ ball z₀ r) : ((H).weight i.val z : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr ((H).positive i.val z (hpos (hrU hz)).1).ne'
  have hmetric : u =ᵐ[volume] fun z =>
      (complexFibrePartitionChartCompact C σ hSmooth O P i).indicator
        (fun z => ((H).weight i.val z : ℂ)) z *
      complexFibreFormL2CoordinateProjection C σ hSmooth O P H i η z := by
    change complexFibreFormL2MetricCutoff C σ hSmooth O P H i η =ᵐ[volume] _
    rw [complexFibreFormL2MetricCutoff_eq_multiplier]
    exact coeFn_chartL2CompactMultiplier _ _ _ _ _
  have hfeq : ∀ᵐ z ∂volume, z ∈ ball z₀ r → f z =
      complexFibreFormL2FiniteCoordinates C σ hSmooth O P H η i z := by
    filter_upwards [hFeq, coeFn_chartL2Conj u, hmetric] with z hz hconj hm
    intro hzB
    have hcz := hc z (hrU hzB)
    have hK : z ∈ complexFibrePartitionChartCompact C σ hSmooth O P i := by
      apply complexFibrePartitionChartWeight_tsupport C σ hSmooth O P i
      apply subset_tsupport
      intro hzero
      apply hcz
      change (complexFibrePartitionChartWeight C σ hSmooth O P i z : ℂ) = 0
      rw [hzero, Complex.ofReal_zero]
    have hcstar : star (c z) = c z := by
      change star ((complexFibrePartitionChartWeight C σ hSmooth O P i z : ℝ) : ℂ) = _
      simp only [Complex.star_def, Complex.conj_ofReal]
      rfl
    change c z * star (F z) / ((H).weight i.val z : ℂ) = _
    rw [hz hzB, hconj, star_div₀, star_star, hcstar, hm, indicator_of_mem hK]
    change c z * ((((H).weight i.val z : ℂ) *
      complexFibreFormL2CoordinateProjection C σ hSmooth O P H i η z) / c z) /
        ((H).weight i.val z : ℂ) =
      complexFibreFormL2CoordinateProjection C σ hSmooth O P H i η z
    field_simp [hcz, hHne z hzB]
  refine ⟨r, hr, hrU, F, hF, hFan, ?_⟩
  filter_upwards [hfeq] with z hz
  exact fun hzB => (hz hzB).symm

/-- Both original weak equations produce an actual smooth line primitive
whose weighted dbar equation has the analytic quotient as its right-hand side. -/
theorem complexFibreScalarDirichletEuler_harmonic_primitive_locally
    (g : G) (hEuler : ∀ w : V, inner ℂ (D g) (D (w : G)) = 0)
    (i : P.frames) {U : Set ℂ} (hU : IsOpen U)
    (hpos : U ⊆ complexFibrePartitionPositiveTarget C σ hSmooth O P i)
    (havoid : ∀ z ∈ U, (complexFibreLineFrameChart C σ hSmooth O i.val).symm z ∉ B)
    {z₀ : ℂ} (ha : z₀ ∈ U) :
    ∃ r > 0, ball z₀ r ⊆ U ∧ ∃ s Q : ℂ → ℂ,
      ContDiff ℝ ∞ s ∧ AnalyticOnNhd ℂ Q (ball z₀ r) ∧
      (∀ᵐ z ∂volume, z ∈ ball z₀ r → s z =
        complexFibreLineL2FiniteCoordinates C σ hSmooth O P A H
          (complexFibreIntegratedGlobalGraphInput C σ hSmooth O P A H g) i z /
            complexFibrePartitionComplexWeightTest C σ hSmooth O P i z) ∧
      EqOn (localDbar s) (fun z => star (Q z) / ((H).weight i.val z : ℂ))
        (ball z₀ r) := by
  obtain ⟨r₀, hr₀, hrU, Q, hQ, hQa, hQeq⟩ :=
    complexFibreScalarDirichletEuler_analytic_coordinate_locally
      C σ hSmooth P A j a g hEuler i hU hpos havoid ha
  let c := complexFibrePartitionComplexWeightTest C σ hSmooth O P i
  let F : ℂ → ℂ := fun z => c z * star (Q z) / ((H).weight i.val z : ℂ)
  have hH : ContDiffOn ℝ ∞ (fun z => ((H).weight i.val z : ℂ)) (ball z₀ r₀) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (((H).smooth i.val).mono (fun z hz => (hpos (hrU hz)).1))
  have hHne (z : ℂ) (hz : z ∈ ball z₀ r₀) : ((H).weight i.val z : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr ((H).positive i.val z (hpos (hrU hz)).1).ne'
  have hF : ContDiffOn ℝ ∞ F (ball z₀ r₀) := by
    simpa only [F, div_eq_mul_inv] using
      (c.contDiff.mul (Complex.conjCLE.toContinuousLinearMap.contDiff.comp hQ)).contDiffOn.mul
        (hH.inv hHne)
  have hFeq : ∀ᵐ z ∂volume, z ∈ ball z₀ r₀ → F z =
      complexFibreFormL2FiniteCoordinates C σ hSmooth O P H (D g) i z := by
    filter_upwards [hQeq] with z hz
    exact fun hzB => (hz hzB).symm
  obtain ⟨r, hr, hrR, s, hs, hseq, hds⟩ :=
    complexFibreScalarGraph_localPrimitive C σ hSmooth P A g i isOpen_ball
      (hrU.trans hpos) F hF hFeq (mem_ball_self hr₀)
  refine ⟨r, hr, hrR.trans hrU, s, Q, hs, hQa.mono hrR, hseq, ?_⟩
  intro z hz
  rw [hds hz]
  have hc : c z ≠ 0 := by
    change (complexFibrePartitionChartWeight C σ hSmooth O P i z : ℂ) ≠ 0
    rw [complexFibrePartitionChartWeight_apply C σ hSmooth O P i
      (hpos (hrU (hrR hz))).1]
    exact Complex.ofReal_ne_zero.mpr (hpos (hrU (hrR hz))).2.ne'
  change (c z * star (Q z) / ((H).weight i.val z : ℂ)) / c z = _
  field_simp [hc, hHne z (hrR hz)]

/-- Literal zero Euclidean Laplacian for the actual local scalar recovered
from the completed constrained input and the genuine canonical unit. -/
theorem complexFibreScalarDirichletEuler_scalar_harmonic_locally
    (g : G) (hEuler : ∀ w : V, inner ℂ (D g) (D (w : G)) = 0)
    (i : P.frames) {U : Set ℂ} (hU : IsOpen U)
    (hpos : U ⊆ complexFibrePartitionPositiveTarget C σ hSmooth O P i)
    (havoid : ∀ z ∈ U, (complexFibreLineFrameChart C σ hSmooth O i.val).symm z ∉ B)
    {z₀ : ℂ} (ha : z₀ ∈ U) :
    ∃ r > 0, ball z₀ r ⊆ U ∧ ∃ s : ℂ → ℂ, ContDiff ℝ ∞ s ∧
      (∀ᵐ z ∂volume, z ∈ ball z₀ r → s z =
        complexFibreLineL2FiniteCoordinates C σ hSmooth O P A H
          (complexFibreIntegratedGlobalGraphInput C σ hSmooth O P A H g) i z /
            complexFibrePartitionComplexWeightTest C σ hSmooth O P i z) ∧
      EqOn (localEuclideanLaplacian (fun z => s z /
        complexFibreCanonicalUnitCoefficient C σ hSmooth i.val z)) (fun _ => 0)
          (ball z₀ r) := by
  obtain ⟨r, hr, hrU, s, Q, hs, hQ, hseq, heq⟩ :=
    complexFibreScalarDirichletEuler_harmonic_primitive_locally
      C σ hSmooth P A j a g hEuler i hU hpos havoid ha
  refine ⟨r, hr, hrU, s, hs, hseq, ?_⟩
  exact complexFibreCanonicalUnitScalar_localEuclideanLaplacian_eqOn_zero
    C σ hSmooth i.val isOpen_ball (fun z hz => (hpos (hrU hz)).1)
      hs.contDiffOn hQ heq

/-- Every original smooth datum admits a disk-constrained, energy-controlled
completed input with genuine scalar-harmonic germs on the actual exterior. -/
theorem complexFibreScalarDirichletHarmonicExterior_exists
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    ∃ g : G,
      g - complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A f ∈ V ∧
      ‖D g‖ ≤ ‖D (complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A f)‖ ∧
      ∀ (i : P.frames) (z₀ : ℂ),
        z₀ ∈ complexFibreScalarDirichletExteriorPositiveTarget C σ hSmooth P j a i →
        ∃ r > 0,
          ball z₀ r ⊆ complexFibreScalarDirichletExteriorPositiveTarget C σ hSmooth P j a i ∧
          ∃ s : ℂ → ℂ, ContDiff ℝ ∞ s ∧
            (∀ᵐ z ∂volume, z ∈ ball z₀ r → s z =
              complexFibreLineL2FiniteCoordinates C σ hSmooth O P A H
                (complexFibreIntegratedGlobalGraphInput C σ hSmooth O P A H g) i z /
                  complexFibrePartitionComplexWeightTest C σ hSmooth O P i z) ∧
            EqOn (localEuclideanLaplacian (fun z => s z /
              complexFibreCanonicalUnitCoefficient C σ hSmooth i.val z)) (fun _ => 0)
                (ball z₀ r) := by
  apply Exists.imp _ (complexFibreScalarDirichletMinimizer_smooth_exists
    C σ hSmooth P A j a f)
  intro g hg
  refine ⟨hg.1, hg.2.2, ?_⟩
  intro i z₀ hz₀
  exact complexFibreScalarDirichletEuler_scalar_harmonic_locally
    C σ hSmooth P A j a g hg.2.1 i
    (complexFibreScalarDirichletExteriorPositiveTarget C σ hSmooth P j a i).isOpen
    (complexFibreScalarDirichletExteriorPositiveTarget_subset C σ hSmooth P j a i)
    (complexFibreScalarDirichletExteriorPositiveTarget_avoids C σ hSmooth P j a i) hz₀

end ArithCoh.Archimedean
end
