module

public import RequestProject.Jorgenson.Degeneration.FayKernelCorrection
public import RequestProject.Jorgenson.Degeneration.FayFixedBaseNormalization
public import RequestProject.Jorgenson.Degeneration.SurfaceGluedDifferentialRestriction
public import RequestProject.Jorgenson.Degeneration.PlumbingArbitraryCorePeriod
public import RequestProject.Jorgenson.Degeneration.PlumbingExteriorChains

/-! # Removing the actual neck principal parts from an arbitrary form

An actual global form is restricted to the fixed exterior. Subtracting the
actual fixed-kernel corrections leaves regular marked-disk germs when its
pinching period vanishes. Old A-periods are preserved by zero normalized
kernel periods. No coefficient sewing equation is assumed.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

open ArithCoh.Jorgenson.Surface Conformal Differentials Fay

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
variable (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
variable (ω : Differential (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond) ℂ)

def arbitraryExteriorRestriction : Differential (openAtlas S B.exterior B.exterior_nonempty) ℂ :=
  restrictGluedLeft (exterior_openEmbedding B τ) (neck_openEmbedding B τ)
    (openAtlas S B.exterior B.exterior_nonempty) (neckDifferentialAtlas τ)
    (fiber_cover B τ) (differentialChart_holomorphic B τ S hcharts hfirst hsecond) ω

theorem arbitrary_first_sewn (e : S.ι) (he : S.chart e = B.first)
    (a : CoeffSpace) (c : ℂ)
    (hrep : ∀ z ∈ τ.neck, coefficient ω (Sum.inr ()) z =
      sewnDifferential τ c (coefficientFunction a 0) (coefficientFunction a 1) z)
    (x : B.exterior) (hx : (x : X) ∈ B.first.source) (hhi : ‖B.first x‖ < 1) :
    coefficient ω (Sum.inl e) (B.first x) =
      sewnDifferential τ c (coefficientFunction a 0) (coefficientFunction a 1) (B.first x) := by
  have hb := firstBranch_mem_source B τ x hx hhi
  have hm : B.first x ∈ τ.neck := by
    rw [← firstBranch_apply B τ x hb]
    exact (firstBranch B τ x).property
  rw [arbitrary_first_overlap B τ S hcharts hfirst hsecond ω e he x hb, hrep _ hm]

theorem arbitrary_second_sewn (e : S.ι) (he : S.chart e = B.second)
    (a : CoeffSpace) (c : ℂ)
    (hrep : ∀ z ∈ τ.neck, coefficient ω (Sum.inr ()) z =
      sewnDifferential τ c (coefficientFunction a 0) (coefficientFunction a 1) z)
    (x : B.exterior) (hx : (x : X) ∈ B.second.source) (hhi : ‖B.second x‖ < 1) :
    coefficient ω (Sum.inl e) (B.second x) =
      sewnDifferential τ (-c) (coefficientFunction a 1) (coefficientFunction a 0) (B.second x) := by
  have hb := secondBranch_mem_source B τ x hx hhi
  have hm : τ.value / B.second x ∈ τ.neck := by
    rw [← secondBranch_apply B τ x hb]
    exact (secondBranch B τ x).property
  have hz0 : B.second x ≠ 0 := norm_ne_zero_iff.mp
    (ne_of_gt (lt_trans (by norm_num : (0 : ℝ) < 1 / 4) (B.exterior_norm_second x hx)))
  have hs := sewnDifferential_transform τ (-c) (coefficientFunction a 1) (coefficientFunction a 0) hz0
  simp only [neg_neg, (neckSwap_hasDerivAt τ hz0).deriv] at hs
  rw [arbitrary_second_overlap B τ S hcharts hfirst hsecond ω e he x hb, hrep _ hm]
  simpa only [mul_comm] using hs

variable {e₁ e₂ : S.ι}

def fixedExteriorRemainder (D : FixedKernelData B S e₁ e₂) (a : CoeffSpace)
    (hτ : ‖τ.value‖ < D.radius) : Differential (openAtlas S B.exterior B.exterior_nonempty) ℂ :=
  arbitraryExteriorRestriction B τ S hcharts hfirst hsecond ω - D.correction a τ.value hτ

theorem fixedExteriorRemainder_regular (D : FixedKernelData B S e₁ e₂)
    (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
    (a : CoeffSpace) (hτ : ‖τ.value‖ < D.radius)
    (hrep : ∀ z ∈ τ.neck, coefficient ω (Sum.inr ()) z =
      sewnDifferential τ 0 (coefficientFunction a 0) (coefficientFunction a 1) z) :
    RegularFixedExterior B S e₁ e₂ (fixedExteriorRemainder B τ S hcharts hfirst hsecond ω D a hτ) := by
  refine ⟨fun i z => coefficientFunction a i z - D.correctionRegular a τ.value hτ i z, ?_, ?_, ?_⟩
  · intro i
    exact (coefficientFunction_holomorphic a i).sub
      ((D.correctionRegular_holomorphic a τ.value hτ i).mono Metric.ball_subset_closedBall)
  · intro x hx hhi
    change coefficient ω (Sum.inl e₁) (B.first x) -
      coefficient (D.correction a τ.value hτ) e₁ (B.first x) = _
    rw [arbitrary_first_sewn B τ S hcharts hfirst hsecond ω e₁ he₁ a 0 hrep x hx hhi,
      D.correction_first a τ hτ x hx hhi]
    simp only [sewnDifferential, zero_div, zero_add, neckSwap]
    ring
  · intro x hx hhi
    change coefficient ω (Sum.inl e₂) (B.second x) -
      coefficient (D.correction a τ.value hτ) e₂ (B.second x) = _
    rw [arbitrary_second_sewn B τ S hcharts hfirst hsecond ω e₂ he₂ a 0 hrep x hx hhi,
      D.correction_second a τ hτ x hx hhi]
    simp only [sewnDifferential, neg_zero, zero_div, zero_add, neckSwap]
    ring

theorem fixedExteriorRemainder_period_zero (D : FixedKernelData B S e₁ e₂)
    (a : CoeffSpace) (hτ : ‖τ.value‖ < D.radius) {n : ℕ}
    (C : ChartChain (openAtlas S B.exterior B.exterior_nonempty) n)
    (hkernel : ∀ j, C.integral (D.kernel j) = 0)
    (hω : (exteriorChartChain τ hcharts hfirst hsecond C).integral ω = 0) :
    C.integral (fixedExteriorRemainder B τ S hcharts hfirst hsecond ω D a hτ) = 0 := by
  change C.integralLinearMap
    (arbitraryExteriorRestriction B τ S hcharts hfirst hsecond ω - D.correction a τ.value hτ) = 0
  rw [map_sub]
  change C.integral (arbitraryExteriorRestriction B τ S hcharts hfirst hsecond ω) -
    C.integral (D.correction a τ.value hτ) = 0
  rw [D.correction_chain_zero a τ.value hτ C hkernel, sub_zero]
  exact hω

end ArithCoh.Jorgenson.Degeneration.Plumbing
