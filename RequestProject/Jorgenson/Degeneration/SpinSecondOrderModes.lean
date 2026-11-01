module
public import RequestProject.Jorgenson.Degeneration.SpinComplementaryModes
public import RequestProject.Jorgenson.Degeneration.SpinLogWeightedCoefficient

/-! The separated second-order expression follows by differentiating the
original angular modes and the actual weighted dbar profile. -/
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Spin
open Cylinder ArithCoh.Archimedean

theorem weightedSecondOrder_mode (n : ℤ) (A H v : ℝ → ℂ) (w : ℂ)
    (hv : ∀ s, DifferentiableAt ℝ v s)
    (H' v'' : ℂ) (hH : HasDerivAt H H' w.re)
    (hv2 : HasDerivAt (deriv v) v'' w.re) :
    weightedSecondOrderCoefficient (fun z => A z.re) (fun z => H z.re)
      (complexModeCoefficient n v) w =
      -(A w.re * H w.re)⁻¹ *
        (H w.re * (v'' - (((n : ℝ)+1/2 : ℂ))^2 * v w.re) +
          H' * (deriv v w.re - (((n : ℝ)+1/2 : ℂ)) * v w.re)) *
        angularMode n (1/2) (w.im/(2*Real.pi)) := by
  let k : ℂ := ((n : ℝ) + 1/2 : ℝ)
  let t : ℝ → ℂ := fun s => H s * (deriv v s - k * v s) / 2
  have he : (fun z : ℂ => H z.re * localDbar (complexModeCoefficient n v) z) =
      complexModeCoefficient n t := by
    funext z
    rw [localDbar_complexModeCoefficient n v z (deriv v z.re) ((hv z.re).hasDerivAt)]
    unfold complexModeCoefficient t k
    ring
  have ht : HasDerivAt t
      ((H' * (deriv v w.re - k * v w.re) + H w.re * (v'' - k * deriv v w.re)) / 2) w.re :=
    (hH.mul (hv2.sub (((hv w.re).hasDerivAt).const_mul k))).div_const 2
  unfold weightedSecondOrderCoefficient
  rw [he, complementary_complexModeCoefficient n t w _ ht]
  dsimp only [t, k]
  push_cast
  ring
end ArithCoh.Jorgenson.Degeneration.Spin
