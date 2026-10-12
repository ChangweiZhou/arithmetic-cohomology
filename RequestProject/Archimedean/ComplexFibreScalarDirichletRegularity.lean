module

public import RequestProject.Archimedean.ComplexFibreScalarDirichletEuler
public import RequestProject.Archimedean.ComplexFibreHarmonicOneLocalRegularity
public import RequestProject.Archimedean.ComplexFibreIntegratedDbarSmoothRegularity

set_option autoImplicit false

/-! The constrained Euler equation is a genuine exterior-local distributional
equation for the original completed derivative. Tests are the original global
chart lifts, proved to vanish on the constrained disk. -/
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
local instance : TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance : MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) (a : ℝ)
local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H
local notation "V" => complexFibreScalarDirichletVariations C σ hSmooth P A j a
local notation "B" => OpenPartialHomeomorph.symm (complexFibreLineFrameChart C σ hSmooth O j) ''
  Metric.ball (0 : ℂ) (Real.exp a)

/-- The genuine open complement of the closed constrained coordinate disk. -/
def complexFibreScalarDirichletExteriorOpen : ComplexFibreAnalyticOpen C σ :=
  ⟨(closure B)ᶜ, isClosed_closure.isOpen_compl⟩

/-- Original positive frame coordinates restricted to the exterior open. -/
def complexFibreScalarDirichletExteriorPositiveTarget (i : P.frames) : Opens ℂ :=
  let Ω := complexFibreScalarDirichletExteriorOpen C σ hSmooth j a ⊓
    complexFibrePartitionPositiveOpen C σ hSmooth O P i
  ⟨(complexFibreOpenLineFrameChart C σ hSmooth O Ω i.val).target,
    (complexFibreOpenLineFrameChart C σ hSmooth O Ω i.val).open_target⟩

theorem complexFibreScalarDirichletExteriorPositiveTarget_subset (i : P.frames) :
    (complexFibreScalarDirichletExteriorPositiveTarget C σ hSmooth P j a i : Set ℂ) ⊆
      complexFibrePartitionPositiveTarget C σ hSmooth O P i := by
  intro z hz
  exact ⟨hz.1, hz.2.2⟩

theorem complexFibreScalarDirichletExteriorPositiveTarget_avoids (i : P.frames) :
    ∀ z ∈ complexFibreScalarDirichletExteriorPositiveTarget C σ hSmooth P j a i,
      (complexFibreLineFrameChart C σ hSmooth O i.val).symm z ∉ B := by
  intro z hz hp
  exact hz.2.1 (subset_closure hp)

/-- The actual exterior derivative has an analytic quotient after removal of
the positive partition cutoff. This retains the harmonicity certificate. -/
theorem complexFibreScalarDirichletEuler_derivative_analytic_locally
    (g : G) (hEuler : ∀ w : V, inner ℂ (D g) (D (w : G)) = 0)
    (i : P.frames) {U : Set ℂ} (hU : IsOpen U)
    (hpos : U ⊆ complexFibrePartitionPositiveTarget C σ hSmooth O P i)
    (havoid : ∀ z ∈ U, (complexFibreLineFrameChart C σ hSmooth O i.val).symm z ∉ B)
    {z₀ : ℂ} (ha : z₀ ∈ U) :
    ∃ r > 0, ball z₀ r ⊆ U ∧ ∃ F : ℂ → ℂ,
      ContDiff ℝ ∞ F ∧ AnalyticOnNhd ℂ F (ball z₀ r) ∧
      (∀ᵐ z ∂volume, z ∈ ball z₀ r → F z =
        chartL2Conj (complexFibreFormL2MetricCutoff C σ hSmooth O P H i (D g)) z /
          complexFibrePartitionComplexWeightTest C σ hSmooth O P i z) := by
  let η := D g
  let c := complexFibrePartitionComplexWeightTest C σ hSmooth O P i
  let u := complexFibreFormL2MetricCutoff C σ hSmooth O P H i η
  let e := complexFibreFormL2AdjointCutoffError C σ hSmooth O P H i η
  have hc (z : ℂ) (hz : z ∈ U) : c z ≠ 0 := by
    change (complexFibrePartitionChartWeight C σ hSmooth O P i z : ℂ) ≠ 0
    rw [complexFibrePartitionChartWeight_apply C σ hSmooth O P i (hpos hz).1]
    exact Complex.ofReal_ne_zero.mpr (hpos hz).2.ne'
  have hweak : ChartHasWeakDbarOn (chartL2Conj u) (chartL2Conj e) U :=
    complexFibreScalarDirichletEuler_hasWeakDbarOn C σ hSmooth P A j a
      g hEuler i havoid
  have hcancel : ∀ᵐ z ∂volume, z ∈ U →
      c z * chartL2Conj e z = localDbar c z * chartL2Conj u z := by
    filter_upwards [complexFibreAdjointCutoffCancellation_conj_ae C σ hSmooth O P H i η]
      with z hz
    exact fun _ => hz
  exact hweak.exists_analytic_quotient_ae_eq_nhds hU c.contDiff.contDiffOn hc
    hcancel ha

/-- The genuine constrained derivative has smooth local coordinates outside
the fixed disk. Only the exterior-local weak equation is used. -/
theorem complexFibreScalarDirichletEuler_derivative_coordinate_locally
    (g : G) (hEuler : ∀ w : V, inner ℂ (D g) (D (w : G)) = 0)
    (i : P.frames) {U : Set ℂ} (hU : IsOpen U)
    (hpos : U ⊆ complexFibrePartitionPositiveTarget C σ hSmooth O P i)
    (havoid : ∀ z ∈ U, (complexFibreLineFrameChart C σ hSmooth O i.val).symm z ∉ B)
    {z₀ : ℂ} (ha : z₀ ∈ U) :
    ∃ r > 0, ball z₀ r ⊆ U ∧ ∃ f : ℂ → ℂ, ContDiff ℝ ∞ f ∧
      (∀ᵐ w ∂volume, w ∈ ball z₀ r → f w =
        complexFibreFormL2FiniteCoordinates C σ hSmooth O P H (D g) i w) := by
  let η := D g
  let c := complexFibrePartitionComplexWeightTest C σ hSmooth O P i
  let u := complexFibreFormL2MetricCutoff C σ hSmooth O P H i η
  have hc (z : ℂ) (hz : z ∈ U) : c z ≠ 0 := by
    change (complexFibrePartitionChartWeight C σ hSmooth O P i z : ℂ) ≠ 0
    rw [complexFibrePartitionChartWeight_apply C σ hSmooth O P i (hpos hz).1]
    exact Complex.ofReal_ne_zero.mpr (hpos hz).2.ne'
  obtain ⟨r, hr, hrU, F, hF, _, hFeq⟩ :=
    complexFibreScalarDirichletEuler_derivative_analytic_locally
      C σ hSmooth P A j a g hEuler i hU hpos havoid ha
  let f : ℂ → ℂ := fun z => c z * star (F z) / ((H).weight i.val z : ℂ)
  have hH : ContDiffOn ℝ ∞ (fun z => ((H).weight i.val z : ℂ)) (ball z₀ r) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (((H).smooth i.val).mono (fun z hz => (hpos (hrU hz)).1))
  have hHne (z : ℂ) (hz : z ∈ ball z₀ r) : ((H).weight i.val z : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr ((H).positive i.val z (hpos (hrU hz)).1).ne'
  have hf : ContDiffOn ℝ ∞ f (ball z₀ r) := by
    simpa only [f, div_eq_mul_inv] using
      (c.contDiff.mul (Complex.conjCLE.toContinuousLinearMap.contDiff.comp hF)).contDiffOn.mul
        (hH.inv hHne)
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
  obtain ⟨s, hs, hsr, f', hf', _, hff'⟩ :=
    exists_smoothCompactSupport_eqOn_ball isOpen_ball (mem_ball_self hr) hf
  refine ⟨s, hs, hsr.trans hrU, f', hf', ?_⟩
  filter_upwards [hfeq] with z hz
  intro hzB
  exact (hff' hzB).trans (hz (hsr hzB))


/-- A locally smooth coordinate of the original completed derivative gives
an actual local primitive, with its pointwise differential equation retained. -/
theorem complexFibreScalarGraph_localPrimitive
    (g : G) (i : P.frames) {U : Set ℂ} (hU : IsOpen U)
    (hpos : U ⊆ complexFibrePartitionPositiveTarget C σ hSmooth O P i)
    (F : ℂ → ℂ) (hF : ContDiffOn ℝ ∞ F U)
    (hFeq : ∀ᵐ z ∂volume, z ∈ U → F z =
      complexFibreFormL2FiniteCoordinates C σ hSmooth O P H (D g) i z)
    {z₀ : ℂ} (ha : z₀ ∈ U) :
    ∃ r > 0, ball z₀ r ⊆ U ∧ ∃ f : ℂ → ℂ, ContDiff ℝ ∞ f ∧
      (∀ᵐ z ∂volume, z ∈ ball z₀ r → f z =
        complexFibreLineL2FiniteCoordinates C σ hSmooth O P A H
          (complexFibreIntegratedGlobalGraphInput C σ hSmooth O P A H g) i z /
            complexFibrePartitionComplexWeightTest C σ hSmooth O P i z) ∧
      EqOn (localDbar f) (fun z => F z /
        complexFibrePartitionComplexWeightTest C σ hSmooth O P i z) (ball z₀ r) := by
  let c := complexFibrePartitionComplexWeightTest C σ hSmooth O P i
  let u := complexFibreLineL2FiniteCoordinates C σ hSmooth O P A H
    (complexFibreIntegratedGlobalGraphInput C σ hSmooth O P A H g) i
  let e := complexFibreLineL2DbarError C σ hSmooth O P A H i
    (complexFibreIntegratedGlobalGraphInput C σ hSmooth O P A H g)
  let v := complexFibreFormL2FiniteCoordinates C σ hSmooth O P H (D g) i + e
  let q : ℂ → ℂ := fun z => F z / c z
  have hc (z : ℂ) (hz : z ∈ U) : c z ≠ 0 := by
    change (complexFibrePartitionChartWeight C σ hSmooth O P i z : ℂ) ≠ 0
    rw [complexFibrePartitionChartWeight_apply C σ hSmooth O P i (hpos hz).1]
    exact Complex.ofReal_ne_zero.mpr (hpos hz).2.ne'
  have hweak : ChartHasWeakDbar u v :=
    complexFibreIntegratedGlobalGraph_hasWeakDbar C σ hSmooth O P A H i g
  have hq : ContDiffOn ℝ ∞ q U := by
    simpa only [q, div_eq_mul_inv] using hF.mul (c.contDiff.contDiffOn.inv hc)
  have hrhs : ∀ᵐ z ∂volume, z ∈ U → v z = c z * q z + e z := by
    filter_upwards [Lp.coeFn_add
      (complexFibreFormL2FiniteCoordinates C σ hSmooth O P H (D g) i) e, hFeq]
      with z hadd hz
    intro hzW
    simp only [Pi.add_apply] at hadd
    rw [hadd, ← hz hzW]
    change F z + e z = c z * (F z / c z) + e z
    rw [mul_div_cancel₀ _ (hc z hzW)]
  have herr : ∀ᵐ z ∂volume, z ∈ U → c z * e z = localDbar c z * u z := by
    filter_upwards [complexFibreDbarCutoffCancellation_ae C σ hSmooth O P A H i
      (complexFibreIntegratedGlobalGraphInput C σ hSmooth O P A H g)] with z hz
    exact fun hzW => hz (hc z hzW)
  exact hweak.exists_smooth_quotient_of_cutoff_error hU c.contDiff.contDiffOn hc
    hq hrhs herr ha

/-- A second application of the actual weak dbar regularity theorem gives
smooth local representatives of the constrained solution itself. -/
theorem complexFibreScalarDirichletEuler_input_coordinate_locally
    (g : G) (hEuler : ∀ w : V, inner ℂ (D g) (D (w : G)) = 0)
    (i : P.frames) {U : Set ℂ} (hU : IsOpen U)
    (hpos : U ⊆ complexFibrePartitionPositiveTarget C σ hSmooth O P i)
    (havoid : ∀ z ∈ U, (complexFibreLineFrameChart C σ hSmooth O i.val).symm z ∉ B)
    {z₀ : ℂ} (ha : z₀ ∈ U) :
    ∃ r > 0, ball z₀ r ⊆ U ∧ ∃ f : ℂ → ℂ, ContDiff ℝ ∞ f ∧
      (∀ᵐ z ∂volume, z ∈ ball z₀ r → f z =
        complexFibreLineL2FiniteCoordinates C σ hSmooth O P A H
          (complexFibreIntegratedGlobalGraphInput C σ hSmooth O P A H g) i z) := by
  obtain ⟨r₀, hr₀, hrU, F, hF, hFeq⟩ :=
    complexFibreScalarDirichletEuler_derivative_coordinate_locally
      C σ hSmooth P A j a g hEuler i hU hpos havoid ha
  obtain ⟨r, hr, hrW, f, hf, hfe, _⟩ :=
    complexFibreScalarGraph_localPrimitive C σ hSmooth P A g i isOpen_ball
      (hrU.trans hpos) F hF.contDiffOn hFeq (mem_ball_self hr₀)
  let c := complexFibrePartitionComplexWeightTest C σ hSmooth O P i
  refine ⟨r, hr, hrW.trans hrU, fun z => c z * f z, c.contDiff.mul hf, ?_⟩
  filter_upwards [hfe] with z hz
  intro hzB
  have hcz : c z ≠ 0 := by
    change (complexFibrePartitionChartWeight C σ hSmooth O P i z : ℂ) ≠ 0
    rw [complexFibrePartitionChartWeight_apply C σ hSmooth O P i
      (hpos (hrU (hrW hzB))).1]
    exact Complex.ofReal_ne_zero.mpr (hpos (hrU (hrW hzB))).2.ne'
  rw [hz hzB]
  exact mul_div_cancel₀ _ hcz

end ArithCoh.Archimedean
end
