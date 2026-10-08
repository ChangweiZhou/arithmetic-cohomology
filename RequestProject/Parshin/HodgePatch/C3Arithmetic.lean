import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section

namespace ArithCoh.Parshin.HodgePatch

/-- The proposed finite node mass, not a geometric discriminant producer. -/
def c3NodeInteger : ℕ := 3493052454045453575247500

/-- The three-disc rational Gram bound from the report. -/
def c3GramLower : ℝ := 2187/184960000000000

/-- Even a single ordered product of patches (losing the factor 3!) leaves
sufficient room. The integer certificate is checked by the Lean kernel. -/
theorem c3_single_patch_margin : (2:ℝ)^90 < (c3NodeInteger:ℝ)^4*(c3GramLower/6)^6 := by
  norm_num [c3NodeInteger, c3GramLower]

/-- A sufficient Gram criterion from standard Noether and Wilms inputs.
This theorem does not claim to construct an arithmetic curve or its Hodge lattice. -/
theorem bmy_of_gram_budget {G N h W D δ : ℝ}
    (hG : 0 < G) (hN : 0 < N)
    (hh : h = -(1/2)*Real.log G) (hD : Real.log N ≤ D)
    (hNoether : 12*h = W+D+δ-12*Real.log (2*Real.pi))
    (hWilms : -6*Real.log (2*Real.pi^4) < δ)
    (hbudget : (2:ℝ)^18*Real.pi^36 ≤ N^4*G^6) : W < 3*D := by
  have hp : 0 < Real.pi := Real.pi_pos
  have hprod : 0 < N^4*G^6 := mul_pos (pow_pos hN _) (pow_pos hG _)
  have hb := Real.log_le_log (by positivity : 0 < (2:ℝ)^18*Real.pi^36) hbudget
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hb
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hWilms
  rw [Real.log_mul (by norm_num) (ne_of_gt hp)] at hNoether
  norm_num at hb hWilms hh
  linarith

/-- This conclusion remains conditional only on the explicitly stated arithmetic
and metric identifications, and on an actual Gram lower bound. -/
theorem c3_bmy_of_single_patch {G h W D δ : ℝ}
    (hGram : c3GramLower/6 ≤ G)
    (hh : h = -(1/2)*Real.log G)
    (hD : Real.log (c3NodeInteger:ℝ) ≤ D)
    (hNoether : 12*h = W+D+δ-12*Real.log (2*Real.pi))
    (hWilms : -6*Real.log (2*Real.pi^4) < δ) : W < 3*D := by
  have hl : 0 < c3GramLower/6 := by norm_num [c3GramLower]
  have hG : 0 < G := hl.trans_le hGram
  apply bmy_of_gram_budget hG (by norm_num [c3NodeInteger]) hh hD hNoether hWilms
  calc
    (2:ℝ)^18*Real.pi^36 ≤ 2^18*4^36 := by gcongr; exact (le_of_lt Real.pi_lt_four)
    _ = (2:ℝ)^90 := by norm_num
    _ ≤ (c3NodeInteger:ℝ)^4*(c3GramLower/6)^6 := c3_single_patch_margin.le
    _ ≤ _ := by gcongr

end ArithCoh.Parshin.HodgePatch
