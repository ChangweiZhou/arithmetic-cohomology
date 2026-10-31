module

public import RequestProject.Jorgenson.Surface.HolAtlasSurface
public import RequestProject.Jorgenson.Degeneration.SurfacePeriodBounds
public import RequestProject.Jorgenson.Degeneration.FayPlumbingDifferentialFamily

/-! # Actual exterior period convergence of the global plumbing family

Compactness supplies bounds on the fixed kernel and on curve speed. The global
coefficient error then gives a uniform first-order bound on each fixed exterior
period, with no period convergence hypothesis.
-/

@[expose] public noncomputable section

open Set Topology Filter

namespace ArithCoh.Jorgenson.Degeneration.Fay.FixedKernelData

open ArithCoh.Jorgenson.Surface Differentials Plumbing Conformal

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
variable {B : BaseCharts X} {S : FiniteHolAtlas X} {e₁ e₂ : S.ι}

theorem exterior_period_first_order (D : FixedKernelData B S e₁ e₂)
    (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (i : S.ι) (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ)
    (hmem : MapsTo γ (uIcc (0 : ℝ) 1) ((openAtlas S B.exterior B.exterior_nonempty).chart i).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : Parameter) (hτ : ‖τ.value‖ < D.radius)
      (ha : D.columns.admissible τ.value), ‖τ.value‖ ≤ D.radius / 2 →
      ‖period (D.differential he₁ he₂ hcharts hfirst hsecond τ hτ ha) (Sum.inl i) γ -
        period D.seed i γ‖ ≤ C * ‖τ.value‖ := by
  obtain ⟨V, hV, hspeed⟩ := curve_speed_bound γ hγ
  obtain ⟨N, hN, hkernel⟩ := pair_coefficient_bound D.kernel i γ hγ.continuous hmem
  let A := 2 * Real.pi * ((2 * ‖D.seedCoefficients‖) / (Real.pi * D.radius))
  have hA : 0 ≤ A := mul_nonneg (by positivity)
    (div_nonneg (by positivity) (mul_nonneg Real.pi_pos.le D.radius_pos.le))
  refine ⟨V * (A * N), mul_nonneg hV (mul_nonneg hA hN), ?_⟩
  intro τ hτ ha hsmall
  have hp (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      ‖coefficient (D.exterior τ.value hτ) i (γ t) - coefficient D.seed i (γ t)‖ ≤
        (A * N) * ‖τ.value‖ := by
    have he := D.differential_exterior_error he₁ he₂ hcharts hfirst hsecond τ hτ ha hsmall i (γ t)
    change ‖coefficient (D.exterior τ.value hτ) i (γ t) - coefficient D.seed i (γ t)‖ ≤
      (A * (‖coefficient (D.kernel 0) i (γ t)‖ + ‖coefficient (D.kernel 1) i (γ t)‖)) * ‖τ.value‖ at he
    exact he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hkernel t ht) hA) (norm_nonneg _))
  change ‖period (D.exterior τ.value hτ) i γ - period D.seed i γ‖ ≤ _
  apply (period_difference_bound (D.exterior τ.value hτ) D.seed i γ hγ hmem hV hspeed hp).trans_eq
  ring

theorem exterior_period_tendsto (D : FixedKernelData B S e₁ e₂)
    (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (i : S.ι) (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ)
    (hmem : MapsTo γ (uIcc (0 : ℝ) 1) ((openAtlas S B.exterior B.exterior_nonempty).chart i).target)
    {α : Type*} {F : Filter α} (τ : α → Parameter)
    (hsmall : ∀ t, ‖(τ t).value‖ < D.radius) (ha : ∀ t, D.columns.admissible (τ t).value)
    (hτ : Tendsto (fun t => (τ t).value) F (𝓝 0)) :
    Tendsto (fun t => period (D.differential he₁ he₂ hcharts hfirst hsecond (τ t) (hsmall t) (ha t))
      (Sum.inl i) γ) F (𝓝 (period D.seed i γ)) := by
  obtain ⟨C, hC, hbound⟩ := D.exterior_period_first_order he₁ he₂ hcharts hfirst hsecond i γ hγ hmem
  have hn : Tendsto (fun t => ‖(τ t).value‖) F (𝓝 (0 : ℝ)) := by simpa using hτ.norm
  have hs := hn.eventually_lt_const (half_pos D.radius_pos)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
  · filter_upwards [hs] with t ht
    exact hbound (τ t) (hsmall t) (ha t) ht.le
  · simpa using hn.const_mul C

end ArithCoh.Jorgenson.Degeneration.Fay.FixedKernelData
