import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open Set Metric

namespace ArithCoh.Parshin.HodgePatch

def quarticEval (a b c d e z : ℂ) : ℂ := a*z^4+b*z^3+c*z^2+d*z+e

def quarticDerivative (a b c d z : ℂ) : ℂ := 4*a*z^3+3*b*z^2+2*c*z+d

theorem quarticEval_norm_le (a b c d e z : ℂ) {r : ℝ} (_hr : 0 ≤ r) (hz : ‖z‖ ≤ r) :
    ‖quarticEval a b c d e z‖ ≤
      ‖a‖*r^4+‖b‖*r^3+‖c‖*r^2+‖d‖*r+‖e‖ := by
  unfold quarticEval
  calc
    _ ≤ ‖a*z^4+b*z^3+c*z^2+d*z‖+‖e‖ := norm_add_le _ _
    _ ≤ (‖a*z^4+b*z^3+c*z^2‖+‖d*z‖)+‖e‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ((‖a*z^4+b*z^3‖+‖c*z^2‖)+‖d*z‖)+‖e‖ := by gcongr; exact norm_add_le _ _
    _ ≤ (((‖a*z^4‖+‖b*z^3‖)+‖c*z^2‖)+‖d*z‖)+‖e‖ := by
      gcongr; exact norm_add_le _ _
    _ ≤ _ := by simp only [norm_mul, norm_pow]; gcongr

theorem quarticDerivative_norm_le (a b c d z : ℂ) {r : ℝ}
    (_hr : 0 ≤ r) (hz : ‖z‖ ≤ r) :
    ‖quarticDerivative a b c d z‖ ≤ 4*‖a‖*r^3+3*‖b‖*r^2+2*‖c‖*r+‖d‖ := by
  unfold quarticDerivative
  calc
    _ ≤ ‖4*a*z^3+3*b*z^2+2*c*z‖+‖d‖ := norm_add_le _ _
    _ ≤ (‖4*a*z^3+3*b*z^2‖+‖2*c*z‖)+‖d‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ((‖4*a*z^3‖+‖3*b*z^2‖)+‖2*c*z‖)+‖d‖ := by
      gcongr; exact norm_add_le _ _
    _ ≤ _ := by norm_num only [norm_mul, norm_pow, Complex.norm_ofNat]; gcongr

theorem hasDerivAt_quarticEval (a b c d e z : ℂ) :
    HasDerivAt (quarticEval a b c d e) (quarticDerivative a b c d z) z := by
  convert (((((hasDerivAt_id z).pow 4).const_mul a).add
    (((hasDerivAt_id z).pow 3).const_mul b)).add
    (((hasDerivAt_id z).pow 2).const_mul c)).add
    ((hasDerivAt_id z).const_mul d) |>.add_const e using 1
  simp [quarticDerivative]
  ring

/-- A root on a prescribed closed disc is constructed by Banach's theorem.
The hypotheses concern explicit coefficient majorants, not existence of a root. -/
theorem quartic_contraction_root (a b c d e m : ℂ) {r : ℝ} (hr : 0 < r)
    (hm : m ≠ 0) (K : NNReal) (hK : K < 1)
    (hmap : ‖a‖*r^4+‖b‖*r^3+‖c‖*r^2+‖d‖*r+‖e‖ ≤ r*‖m‖)
    (hder : 4*‖a‖*r^3+3*‖b‖*r^2+2*‖c‖*r+‖d‖ ≤ (K : ℝ)*‖m‖) :
    ∃! z : ℂ, ‖z‖ ≤ r ∧ quarticEval a b c d e z + m*z = 0 := by
  let T : ℂ → ℂ := fun z => -quarticEval a b c d e z / m
  have hmn : 0 < ‖m‖ := norm_pos_iff.mpr hm
  have hmaps : MapsTo T (closedBall 0 r) (closedBall 0 r) := by
    intro z hz
    simp only [mem_closedBall, dist_zero_right] at hz ⊢
    simp only [T, norm_div, norm_neg]
    apply (div_le_iff₀ hmn).mpr
    exact (quarticEval_norm_le a b c d e z hr.le hz).trans hmap
  have hd (z : ℂ) : HasDerivAt T (-quarticDerivative a b c d z / m) z :=
    (hasDerivAt_quarticEval a b c d e z).neg.div_const m
  have hlip : LipschitzOnWith K T (closedBall 0 r) := by
    apply (convex_closedBall (0 : ℂ) r).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun z _ => (hd z).hasDerivWithinAt)
    intro z hz
    apply NNReal.coe_le_coe.mp
    simp only [coe_nnnorm, norm_div, norm_neg]
    apply (div_le_iff₀ hmn).mpr
    exact (quarticDerivative_norm_le a b c d z hr.le
      (by simpa only [mem_closedBall, dist_zero_right] using hz)).trans hder
  have hcontract : ContractingWith K (hmaps.restrict T _ _) :=
    ⟨hK, fun z w => hlip z.property w.property⟩
  obtain ⟨z, hz, hfix, _⟩ := hcontract.exists_fixedPoint'
    isClosed_closedBall.isComplete hmaps
    (by simpa using hr.le : (0 : ℂ) ∈ closedBall 0 r) (edist_ne_top _ _)
  have heq (z : ℂ) : T z = z ↔ quarticEval a b c d e z + m*z = 0 := by
    simp only [T, div_eq_iff hm]
    constructor <;> intro h <;> linear_combination -h
  refine ⟨z, ⟨by simpa only [mem_closedBall, dist_zero_right] using hz,
    (heq z).mp hfix⟩, ?_⟩
  intro w hw
  have hwball : w ∈ closedBall (0 : ℂ) r := by
    simpa only [mem_closedBall, dist_zero_right] using hw.1
  have hweq : T w = w := (heq w).mpr hw.2
  have hdist := hlip.dist_le_mul w hwball z hz
  rw [hweq, hfix] at hdist
  have hk : (K : ℝ) < 1 := hK
  have : dist w z = 0 := by nlinarith [dist_nonneg (x := w) (y := z)]
  exact dist_eq_zero.mp this

/-- The same coefficient contraction bound proves nonvanishing of the full
polynomial derivative at every point of the disc. -/
theorem quartic_contraction_derivative_ne (a b c d m z : ℂ) {r : ℝ}
    (hr : 0 ≤ r) (hm : m ≠ 0) {K : ℝ} (hK : K < 1) (hz : ‖z‖ ≤ r)
    (hder : 4*‖a‖*r^3+3*‖b‖*r^2+2*‖c‖*r+‖d‖ ≤ K*‖m‖) :
    quarticDerivative a b c d z + m ≠ 0 := by
  have hb := (quarticDerivative_norm_le a b c d z hr hz).trans hder
  intro he
  have heq : quarticDerivative a b c d z = -m := by linear_combination he
  rw [heq, norm_neg] at hb
  have hp := norm_pos_iff.mpr hm
  nlinarith

end ArithCoh.Parshin.HodgePatch
