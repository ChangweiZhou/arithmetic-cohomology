module

public import RequestProject.Jorgenson.JoLu.ScalarLaplace
public import RequestProject.Jorgenson.Gluing.ConvergenceCappedInputs
public import RequestProject.Jorgenson.Gluing.SpectralResidualFibre
public import RequestProject.Jorgenson.Gluing.GateMatchedBase
public import RequestProject.Jorgenson.Surface.ZetaZeroGenusScalarShift

/-!
# R3a: the scalar Krein forms on the four surfaces of the scalar gate

The four surfaces of `JoLu.scalarDD` carry the AtlasPort scalar Laplacian (trivial line, unit
metric):

* the flat-neck fibre `flatFibreStructureConst`: atlas `plumbingLineAtlas`, partition
  `plumbingPartition`, area `flatNeckWeightScalar.conformalArea plumbingArea 1`, metric
  `plumbingUnitMetric`;
* the matched capped base `matchedCappedBaseStructureConst`: atlas `baseLineAtlas`, partition
  `basePartition`, area `matchedCappedBaseWeightScalar.conformalArea baseArea 1`, metric
  `baseUnitMetric`.

The spin chain's cut geometry is generic in the twist (`NeckCircle.τ`), and the following are
stated for an arbitrary `TwoCircleCut` / `TwoChartCut` of an arbitrary AtlasPort surface:
`twoCircleClosedForm`, `twoChartClosedForm`, `twoCircle_kreinSpectralInputs`,
`twoChart_kreinSpectralInputs`, `ClosedForm.trace_resolvent_sub_eq_trace_dtnInv_deriv_of_hs`.
So this file instantiates them at **twist 0**:

* `plumbingScalarTwoCircleCut`, **`scalarFibreForm`**: two circles `|z| = ρ₁ < ρ₂` in the neck;
* `matchedScalarCut`, **`scalarCappedForm`**: `|z| = r₀` in both marked disks;
* `scalarFibre_kreinSpectralInputs`, `scalarCapped_kreinSpectralInputs`: the spectral inputs,
  and `scalarFibre_isNuclear_deriv`, `scalarCapped_isNuclear_deriv`: nuclearity of `R′`, from
  the single residual R3b, Hilbert–Schmidt of the Poisson operator (`PoissonHS`);
* `scalarFibre_zeroModes_card`, `scalarCapped_zeroModes_card`: exactly one zero mode on each
  surface (connected base), hence `scalar_zeroModeCancel` (input of R3d).
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarForms

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.HeatZetaBridge
open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.CollarDtN
open ArithCoh.Jorgenson.Gluing.NeckTrace ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.Nuclear ArithCoh.Jorgenson.Gluing.CappedHS
open ArithCoh.Jorgenson.Gluing.SpectralInputs ArithCoh.Jorgenson.Gluing.KreinAtlas
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.JoLu.ScalarLaplace

/-- **R3b residual**: the Poisson operator `P(t)` of a closed form is Hilbert–Schmidt for
every `t > 0`. -/
def PoissonHS {V B W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (F : ClosedForm V B W) : Prop :=
  ∀ t, 0 < t → IsHilbertSchmidt (F.P t)

/-! ### The flat-neck fibre -/

section Fibre

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))

/-- The flat-neck scalar area density of the fibre (that of `flatFibreStructureConst`). -/
abbrev flatScalarArea : ComplexFibreSmoothAreaDensity (plumbingLineAtlas B τ S hcharts hfirst hsecond A) :=
  (flatNeckWeightScalar B τ S hcharts hfirst hsecond A).conformalArea
    (plumbingArea B τ S hcharts hfirst hsecond A) 1

/-- **The scalar two-circle cut of the plumbing neck**: circles `|z| = ρ₁ < ρ₂`,
`4|τ| < ρ₁`, `ρ₂ < ¼`, twist `0`. -/
def plumbingScalarTwoCircleCut (ρ₁ ρ₂ : ℝ) (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂)
    (h₂ : ρ₂ < 1 / 4) : TwoCircleCut (plumbingLineAtlas B τ S hcharts hfirst hsecond A) where
  c₁ :=
    { j := Sum.inr ()
      r₁ := 4 * ‖τ.value‖
      r₀ := ρ₁
      r₂ := ρ₁ + (ρ₂ - ρ₁) / 3
      pos := by have := norm_pos_iff.mpr τ.nonzero; positivity
      lt₁ := h₁
      lt₂ := by linarith
      sub := by
        rw [NeckTrace.plumbingLineAtlas_neck_target]
        intro z hz
        apply NeckTrace.annulus_subset_neck τ (r₂ := 1 / 2) (by norm_num)
        exact ⟨hz.1, by linarith [hz.2]⟩
      τ := 0
      τ_nonneg := le_rfl
      τ_le := zero_le_one }
  c₂ :=
    { j := Sum.inr ()
      r₁ := ρ₂ - (ρ₂ - ρ₁) / 3
      r₀ := ρ₂
      r₂ := 1 / 4
      pos := by have := norm_nonneg τ.value; linarith
      lt₁ := by linarith
      lt₂ := h₂
      sub := by
        rw [NeckTrace.plumbingLineAtlas_neck_target]
        intro z hz
        apply NeckTrace.annulus_subset_neck τ (r₂ := 1 / 4) (by norm_num)
        exact ⟨by linarith [hz.1], hz.2⟩
      τ := 0
      τ_nonneg := le_rfl
      τ_le := zero_le_one }
  same_chart := rfl
  sep := by simp only; linarith

variable {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)

/-- **R3a: the scalar fibre form**: the two-circle Krein form of the flat-neck fibre with the
partition, area and unit metric of `flatFibreStructureConst`. -/
abbrev scalarFibreForm :=
  twoCircleClosedForm (plumbingPartition B τ S hcharts hfirst hsecond A)
    (flatScalarArea B τ S hcharts hfirst hsecond A)
    (plumbingUnitMetric B τ S hcharts hfirst hsecond A)
    (plumbingScalarTwoCircleCut B τ S hcharts hfirst hsecond A ρ₁ ρ₂ h₁ h₁₂ h₂)

/-- Spectral inputs of the scalar fibre form from R3b. -/
theorem scalarFibre_kreinSpectralInputs
    (hP : PoissonHS (scalarFibreForm B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂))
    {t : ℝ} (ht : 0 < t) :
    ∃ S' : KreinSpectralInputs (scalarFibreForm B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂) t ht,
      ∀ u, 0 < u → spectralTrace S'.ℓ u =
        2 * spectralTrace (complexFibreIntegratedResolventBasisLaplacianEigenvalue
          (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
          (plumbingPartition B τ S hcharts hfirst hsecond A)
          (flatScalarArea B τ S hcharts hfirst hsecond A)
          (plumbingUnitMetric B τ S hcharts hfirst hsecond A)) u := by
  have h := hP t ht
  rw [ClosedForm.P_of_pos _ ht] at h
  exact twoCircle_kreinSpectralInputs _ _ _ _ ht h

/-- Nuclearity of `R′` on the scalar fibre form from R3b. -/
theorem scalarFibre_isNuclear_deriv
    (hP : PoissonHS (scalarFibreForm B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂))
    {t : ℝ} (ht : 0 < t) :
    IsNuclear (deriv (scalarFibreForm B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂).R t) :=
  (ClosedForm.trace_resolvent_sub_eq_trace_dtnInv_deriv_of_hs _ ht (hP t ht)).2.1

/-- **One zero mode on the flat-neck fibre** (connected base). -/
theorem scalarFibre_zeroModes_card [ConnectedSpace X] :
    (Nat.card (ZeroIndex (complexFibreIntegratedResolventBasisLaplacianEigenvalue
      (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
      (plumbingPartition B τ S hcharts hfirst hsecond A)
      (flatScalarArea B τ S hcharts hfirst hsecond A)
      (plumbingUnitMetric B τ S hcharts hfirst hsecond A))) : ℝ) = 1 := by
  have hsc : IsScalarAtlas (plumbingLineAtlas B τ S hcharts hfirst hsecond A) := by
    unfold plumbingLineAtlas; exact scalarLineAtlas_isScalar _ _ _
  exact ZetaZeroGenus.scalar_zeroModes_card _ _ _ hsc (inferInstance : ConnectedSpace (Fiber B τ))

end Fibre

/-! ### The matched capped base -/

section Capped

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second) (L : ℝ)

/-- The matched capped scalar area density of the base (that of
`matchedCappedBaseStructureConst`). -/
abbrev matchedScalarArea : ComplexFibreSmoothAreaDensity (CitedInputs.baseLineAtlas S hcharts A) :=
  (matchedCappedBaseWeightScalar B S hcharts A e₁ e₂ he₁ he₂ L).conformalArea
    (CitedInputs.baseArea S hcharts A) 1

variable {r₀ : ℝ} (h₁ : Real.sqrt 2 * capRadius L < r₀) (h₂ : r₀ < 1 / 4)

theorem sqrt_two_capRadius_pos : 0 < Real.sqrt 2 * capRadius L :=
  mul_pos (Real.sqrt_pos.2 (by norm_num)) (capRadius_pos L)

/-- **The scalar two-chart cut of the matched capped base**: `|z| = r₀` in both marked disks,
collars `[√2 δ, ¼]`, twist `0`. -/
def matchedScalarCut : TwoChartCut (CitedInputs.baseLineAtlas S hcharts A) where
  c₁ :=
    { j := e₁
      r₁ := Real.sqrt 2 * capRadius L
      r₀ := r₀
      r₂ := 1 / 4
      pos := sqrt_two_capRadius_pos L
      lt₁ := h₁
      lt₂ := h₂
      sub := fun z hz => marked_first_disk B S e₁ he₁
        (by rw [Metric.mem_closedBall, dist_zero_right]; linarith [hz.2])
      τ := 0
      τ_nonneg := le_rfl
      τ_le := zero_le_one }
  c₂ :=
    { j := e₂
      r₁ := Real.sqrt 2 * capRadius L
      r₀ := r₀
      r₂ := 1 / 4
      pos := sqrt_two_capRadius_pos L
      lt₁ := h₁
      lt₂ := h₂
      sub := fun z hz => marked_second_disk B S e₂ he₂
        (by rw [Metric.mem_closedBall, dist_zero_right]; linarith [hz.2])
      τ := 0
      τ_nonneg := le_rfl
      τ_le := zero_le_one }
  disj := marked_disjoint B S e₁ e₂ he₁ he₂

/-- **R3a: the scalar capped form**: the two-chart Krein form of the matched capped base with
the partition, area and unit metric of `matchedCappedBaseStructureConst`. -/
abbrev scalarCappedForm :=
  twoChartClosedForm (CitedInputs.basePartition S hcharts A)
    (matchedScalarArea B S hcharts A e₁ e₂ he₁ he₂ L) (CitedInputs.baseUnitMetric S hcharts A)
    (matchedScalarCut B S hcharts A e₁ e₂ he₁ he₂ L h₁ h₂)

/-- Spectral inputs of the scalar capped form from R3b. -/
theorem scalarCapped_kreinSpectralInputs
    (hP : PoissonHS (scalarCappedForm B S hcharts A e₁ e₂ he₁ he₂ L h₁ h₂))
    {t : ℝ} (ht : 0 < t) :
    ∃ S' : KreinSpectralInputs (scalarCappedForm B S hcharts A e₁ e₂ he₁ he₂ L h₁ h₂) t ht,
      ∀ u, 0 < u → spectralTrace S'.ℓ u =
        2 * spectralTrace (complexFibreIntegratedResolventBasisLaplacianEigenvalue
          (CitedInputs.baseLineAtlas S hcharts A) (CitedInputs.basePartition S hcharts A)
          (matchedScalarArea B S hcharts A e₁ e₂ he₁ he₂ L)
          (CitedInputs.baseUnitMetric S hcharts A)) u := by
  have h := hP t ht
  rw [ClosedForm.P_of_pos _ ht] at h
  exact twoChart_kreinSpectralInputs _ _ _ _ ht h

/-- Nuclearity of `R′` on the scalar capped form from R3b. -/
theorem scalarCapped_isNuclear_deriv
    (hP : PoissonHS (scalarCappedForm B S hcharts A e₁ e₂ he₁ he₂ L h₁ h₂))
    {t : ℝ} (ht : 0 < t) :
    IsNuclear (deriv (scalarCappedForm B S hcharts A e₁ e₂ he₁ he₂ L h₁ h₂).R t) :=
  (ClosedForm.trace_resolvent_sub_eq_trace_dtnInv_deriv_of_hs _ ht (hP t ht)).2.1

/-- **One zero mode on the matched capped base** (connected base). -/
theorem scalarCapped_zeroModes_card [ConnectedSpace X] :
    (Nat.card (ZeroIndex (complexFibreIntegratedResolventBasisLaplacianEigenvalue
      (CitedInputs.baseLineAtlas S hcharts A) (CitedInputs.basePartition S hcharts A)
      (matchedScalarArea B S hcharts A e₁ e₂ he₁ he₂ L)
      (CitedInputs.baseUnitMetric S hcharts A))) : ℝ) = 1 := by
  have hsc : IsScalarAtlas (CitedInputs.baseLineAtlas S hcharts A) := by
    unfold CitedInputs.baseLineAtlas; exact scalarLineAtlas_isScalar _ _ _
  exact ZetaZeroGenus.scalar_zeroModes_card _ _ _ hsc (inferInstance : ConnectedSpace X)

end Capped

end ArithCoh.Jorgenson.JoLu.ScalarForms
