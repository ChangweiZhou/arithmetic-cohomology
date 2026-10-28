module

public import RequestProject.Jorgenson.Degeneration.FayArbitraryExteriorReduction
public import RequestProject.Jorgenson.Degeneration.FayDiskCoefficientUniqueness

/-! # Deriving the sewing equation of an arbitrary zero-period form

Once the regular fixed-base remainder vanishes, its actual marked exterior
coefficients identify both disk functions with the regular kernel tails.
Analytic continuation and Cauchy coefficient uniqueness derive a = T_τ a;
this equation is a conclusion, never a hypothesis about the global form.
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
variable {e₁ e₂ : S.ι} (D : FixedKernelData B S e₁ e₂)
variable (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (a : CoeffSpace) (hτ : ‖τ.value‖ < D.radius)
variable (hrep : ∀ z ∈ τ.neck, coefficient ω (Sum.inr ()) z =
  sewnDifferential τ 0 (coefficientFunction a 0) (coefficientFunction a 1) z)
variable (hrem : ∀ i z, z ∈ ((openAtlas S B.exterior B.exterior_nonempty).chart i).target →
  coefficient (fixedExteriorRemainder B τ S hcharts hfirst hsecond ω D a hτ) i z = 0)

include hrep hrem he₁ in
theorem remainder_zero_first_tail {z : ℂ} (hlo : (1 / 4 : ℝ) < ‖z‖) (hhi : ‖z‖ < 1) :
    coefficientFunction a 0 z = D.correctionRegular a τ.value hτ 0 z := by
  have hzT : z ∈ B.first.target := B.first_disk (by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hhi.le)
  have hxE : B.first.symm z ∈ B.exterior :=
    B.first_outer_mem_exterior (B.first.map_target hzT) (by rwa [B.first.right_inv hzT])
  let x : B.exterior := ⟨B.first.symm z, hxE⟩
  have hx : (x : X) ∈ B.first.source := B.first.map_target hzT
  have hv : B.first x = z := B.first.right_inv hzT
  have hzext := first_exteriorCoordinateTarget B S e₁ he₁ hzT hlo
  have hη := hrem e₁ z hzext
  change coefficient ω (Sum.inl e₁) z - coefficient (D.correction a τ.value hτ) e₁ z = 0 at hη
  have hω := arbitrary_first_sewn B τ S hcharts hfirst hsecond ω e₁ he₁ a 0 hrep x hx
    (by rw [hv]; exact hhi)
  have hκ := D.correction_first a τ hτ x hx (by rw [hv]; exact hhi)
  rw [hv] at hω hκ
  simp only [sewnDifferential, zero_div, zero_add, neckSwap] at hω
  linear_combination hη - hω + hκ

include hrep hrem he₂ in
theorem remainder_zero_second_tail {z : ℂ} (hlo : (1 / 4 : ℝ) < ‖z‖) (hhi : ‖z‖ < 1) :
    coefficientFunction a 1 z = D.correctionRegular a τ.value hτ 1 z := by
  have hzT : z ∈ B.second.target := B.second_disk (by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hhi.le)
  have hxE : B.second.symm z ∈ B.exterior :=
    B.second_outer_mem_exterior (B.second.map_target hzT) (by rwa [B.second.right_inv hzT])
  let x : B.exterior := ⟨B.second.symm z, hxE⟩
  have hx : (x : X) ∈ B.second.source := B.second.map_target hzT
  have hv : B.second x = z := B.second.right_inv hzT
  have hzext := second_exteriorCoordinateTarget B S e₂ he₂ hzT hlo
  have hη := hrem e₂ z hzext
  change coefficient ω (Sum.inl e₂) z - coefficient (D.correction a τ.value hτ) e₂ z = 0 at hη
  have hω := arbitrary_second_sewn B τ S hcharts hfirst hsecond ω e₂ he₂ a 0 hrep x hx
    (by rw [hv]; exact hhi)
  have hκ := D.correction_second a τ hτ x hx (by rw [hv]; exact hhi)
  rw [hv] at hω hκ
  simp only [sewnDifferential, neg_zero, zero_div, zero_add, neckSwap] at hω
  linear_combination hη - hω + hκ

include hrep hrem he₁ he₂ in
theorem remainder_zero_disk_tail (i : Fin 2) :
    EqOn (coefficientFunction a i) (D.correctionRegular a τ.value hτ i) (Metric.ball 0 1) := by
  have hd : DifferentiableOn ℂ (D.correctionRegular a τ.value hτ i) (Metric.ball 0 1) :=
    (D.correctionRegular_holomorphic a τ.value hτ i).mono Metric.ball_subset_closedBall
  apply disk_eq_of_exterior_annulus (coefficientFunction_holomorphic a i) hd
  intro z hlo hhi
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · exact remainder_zero_first_tail B τ S hcharts hfirst hsecond ω D he₁ a hτ hrep hrem hlo hhi
  · exact remainder_zero_second_tail B τ S hcharts hfirst hsecond ω D he₂ a hτ hrep hrem hlo hhi

include hrep hrem he₁ he₂ in
theorem arbitrary_sewing_equation (hadm : D.columns.admissible τ.value) :
    a = D.columns.sewingOperator τ.value a := by
  apply BoundedContinuousFunction.ext
  intro i
  obtain ⟨j, n⟩ := i
  have hc := bounded_coefficient_eq_circleCoefficient a j (D.correctionRegular a τ.value hτ j)
    (D.correctionRegular_holomorphic a τ.value hτ j)
    (remainder_zero_disk_tail B τ S hcharts hfirst hsecond ω D he₁ he₂ a hτ hrep hrem j) n
  have hk := regularKernelTail_coefficients D.scalarRegular D.regular (fun _ _ => 0)
    D.columns 0 a τ.value D.radius D.radius_pos hτ (by linarith [hadm.1])
    (fun _ _ _ => rfl) D.scalar_realization D.regular_holomorphic
    (fun _ => differentiableOn_const 0) (by intro j n; simp [circleCoefficient, circleIntegral]) j n
  change a (j, n) = _
  rw [hc]
  simpa only [FixedKernelData.correctionRegular, BoundedContinuousFunction.coe_zero, Pi.zero_apply, zero_add] using hk

end ArithCoh.Jorgenson.Degeneration.Plumbing
