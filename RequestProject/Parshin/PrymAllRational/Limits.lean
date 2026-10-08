import RequestProject.Parshin.PrymAllRational.Arithmetic
import RequestProject.Parshin.PrymDoubleConicPell.Boundary
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace ArithCoh.Parshin.PrymAllRational
open PrymFixedModelRealization PrymDoubleConicPell

def pellHeight (n : ℕ) : ℝ := fubiniStudyHeight ((pell n).2:ℝ) ((pell n).1:ℝ)

theorem pell_height_error (n : ℕ) :
    |pellHeight n-Real.log (denominator n)| ≤ Real.log 2/2 := by
  have hn : (denominator n)^2-2*((pell n).2:ℝ)^2=1 := by
    dsimp [denominator]
    exact_mod_cast pell_norm n
  have hu : 0 ≤ ((pell n).2:ℝ) := by exact_mod_cast (pell_positive n).2
  have hv := denominator_pos n
  have huv : ((pell n).2:ℝ) ≤ denominator n := by nlinarith
  have hm : max |((pell n).2:ℝ)| |((pell n).1:ℝ)|=denominator n := by
    change max |((pell n).2:ℝ)| |denominator n|=denominator n
    rw [abs_of_nonneg hu,abs_of_pos hv,max_eq_right huv]
  have he := fubiniStudyHeight_maximum_error (u := ((pell n).2:ℝ)) (v := ((pell n).1:ℝ))
    (Or.inr (ne_of_gt hv))
  rw [maximumHeight,hm] at he
  change |fubiniStudyHeight ((pell n).2:ℝ) ((pell n).1:ℝ)-Real.log (denominator n)| ≤ _
  rw [abs_of_nonneg he.1]
  exact he.2

theorem pell_ratio_from_correlated_error {W D : ℕ → ℝ} {CD CC : ℝ}
    (hD : ∀ n, |D n-Real.log (|(boundaryCoordinate n:ℝ)|)| ≤ CD)
    (hCorr : ∀ n, |9*W n-2*D n-38*pellHeight n| ≤ CC) :
    Tendsto (fun n => W n/D n) atTop (𝓝 (43/108:ℝ)) := by
  have hd n := boundary_error_from_comparison n (hD n)
  have hc n : |9*W n-2*D n-38*Real.log (denominator n)| ≤ CC+19*Real.log 2 := by
    obtain ⟨hcl,hcu⟩ := abs_le.mp (hCorr n)
    obtain ⟨hhl,hhu⟩ := abs_le.mp (pell_height_error n)
    apply abs_le.mpr
    constructor <;> linarith
  convert ratio_from_correlated_error denominator_log_atTop
    (by norm_num : (24:ℝ) ≠ 0) hd hc using 1
  norm_num
end ArithCoh.Parshin.PrymAllRational
