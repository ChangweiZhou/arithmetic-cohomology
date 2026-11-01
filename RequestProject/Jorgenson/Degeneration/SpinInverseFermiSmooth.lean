module
public import RequestProject.Jorgenson.Degeneration.SpinFermiMassSubstitution
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
@[expose] public noncomputable section
open Set
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem inverseOrientedCoordinate_contDiffOn {a : ℝ} (ha : 0 < a) :
    ContDiffOn ℝ ∞ (inverseOrientedCoordinate a) (Ioo (-Real.pi/a) 0) := by
  intro s hs
  have h0 : 0 < -a*s/2 := by nlinarith [hs.2]
  have hp : -a*s/2 < Real.pi/2 := by
    have hh := (div_lt_iff₀ ha).mp hs.1
    nlinarith
  have hc : Real.cos (-a*s/2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hp⟩).ne'
  have ht : Real.tan (-a*s/2) ≠ 0 :=
    (Real.tan_pos_of_pos_of_lt_pi_div_two h0 hp).ne'
  have hl : ContDiffAt ℝ ∞ (fun x : ℝ => -a*x/2) s :=
    (contDiff_const.mul contDiff_id).div_const (2 : ℝ) |>.contDiffAt
  have htan : ContDiffAt ℝ ∞ (fun x : ℝ => Real.tan (-a*x/2)) s := by
    simpa only [Real.tan_eq_sin_div_cos] using hl.sin.div hl.cos hc
  exact (htan.log ht).neg.contDiffWithinAt
end ArithCoh.Jorgenson.Degeneration.Spin
