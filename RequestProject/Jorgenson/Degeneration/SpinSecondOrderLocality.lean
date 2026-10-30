module
public import RequestProject.Jorgenson.Degeneration.SpinLogWeightedCoefficient
@[expose] public noncomputable section
open Filter
open scoped Topology
namespace ArithCoh.Jorgenson.Degeneration.Spin
open ArithCoh.Archimedean

theorem localDbar_eventuallyEq {f g : ℂ → ℂ} {z : ℂ}
    (he : f =ᶠ[𝓝 z] g) : localDbar f =ᶠ[𝓝 z] localDbar g := by
  have hd := he.fderiv (𝕜 := ℝ)
  filter_upwards [hd] with w hw
  exact congrArg dbarCoefficient hw

theorem weightedSecondOrder_germ {A H f B K g : ℂ → ℂ} {z : ℂ}
    (hA : A =ᶠ[𝓝 z] B) (hH : H =ᶠ[𝓝 z] K) (hf : f =ᶠ[𝓝 z] g) :
    weightedSecondOrderCoefficient A H f z = weightedSecondOrderCoefficient B K g z := by
  have hd := localDbar_eventuallyEq hf
  have hp : (fun w => H w * localDbar f w) =ᶠ[𝓝 z]
      (fun w => K w * localDbar g w) := by
    filter_upwards [hH, hd] with w hw hdw
    rw [hw, hdw]
  unfold weightedSecondOrderCoefficient chartComplementaryCoefficient
  rw [hA.eq_of_nhds, hH.eq_of_nhds, hp.fderiv_eq (𝕜 := ℝ)]
end ArithCoh.Jorgenson.Degeneration.Spin
