module

public import RequestProject.Archimedean.ChartSourceFrozenResidualTest

/-! New literal first spatial derivative of the genuine frozen test column.
The source area-line density cancels using its actual positivity, as in the
accepted column formula. The target cutoff and its derivative remain explicit.
Fresh Lean validation is required. -/

@[expose] public noncomputable section

open TopologicalSpace
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

variable {Ω : Opens ℂ}

theorem chartSourceFrozenHeatColumn_dbar_apply
    (A H : ℂ → ℝ) (hApos : ∀ y ∈ Ω, 0 < A y) (hHpos : ∀ y ∈ Ω, 0 < H y)
    (θ χ : 𝓓(Ω, ℂ)) (t : ℝ) (x y : ℂ) :
    chartDbar Ω (chartSourceFrozenHeatColumn A H θ χ t y) x =
      χ y * (chartDbar Ω θ x - ((A y / t : ℝ) : ℂ) * (x - y) * θ x) *
        (chartFrozenHeatGaussian (A y) t (x - y) : ℂ) := by
  let g : ℂ → ℂ := fun z => (chartFrozenHeatGaussian (A y) t (z - y) : ℂ)
  have hg : DifferentiableAt ℝ g x :=
    (chartFrozenHeatGaussian_hasFDerivAt (A y) t x y).differentiableAt
  have hθ : DifferentiableAt ℝ (θ : ℂ → ℂ) x :=
    (θ.contDiff.differentiable (by simp)).differentiableAt
  have hq : (chartSourceFrozenHeatColumn A H θ χ t y : ℂ → ℂ) =
      (fun z => χ y * (θ z * g z)) := by
    funext z
    rw [chartSourceFrozenHeatColumn_apply A H hApos hHpos θ χ t z y]
    exact mul_assoc _ _ _
  have hd : localDbar g x =
      -((A y / t : ℝ) : ℂ) * (x - y) * g x := by
    rw [localDbar_eq_chartPlaneDbar]
    exact chartFrozenHeatGaussian_dbar (A y) t x y
  have hθg : DifferentiableAt ℝ (fun z : ℂ => θ z * g z) x := hθ.mul hg
  rw [chartDbar_apply, hq, localDbar_const_mul hθg (χ y),
    chartLocalDbar_mul hθ hg, hd]
  change χ y * (θ x * (-((A y / t : ℝ) : ℂ) * (x - y) * g x) +
    g x * chartDbar Ω θ x) = _
  dsimp only [g]
  ring

theorem chartSourceFrozenHeatColumn_dbar_support
    (A H : ℂ → ℝ) (θ χ : 𝓓(Ω, ℂ)) (t : ℝ) (y : ℂ) :
    tsupport (chartDbar Ω (chartSourceFrozenHeatColumn A H θ χ t y)) ⊆ tsupport θ :=
  (chartDbar_support Ω _).trans (chartSourceFrozenHeatColumn_support A H θ χ t y)

end ArithCoh.Archimedean
