import RequestProject.Parshin.PrymDoubleConicPell.Boundary
import RequestProject.Parshin.PrymDoubleConicPell.Noether

/-!
Closure from comparisons for the actual two homogeneous section
coordinates and independent analytic inputs. Unlike the integer tail,
the archimedean parameter approaches a node: delta is not assumed bounded.

F is the normalized finite Hodge section degree and N is the archimedean
log norm of the same section. Their common-section realization, stable
Cartier comparisons, actual Hodge/delta asymptotics and numerical Noether
remain hypotheses. This file does not identify an arbitrary scalar model
with a curve invariant.
-/
set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

namespace ArithCoh.Parshin.PrymDoubleConicPell

theorem finite_hodge_coordinate_log (n : ℕ) :
    Real.log |(((pell n).1^3:ℤ):ℝ)| = 3*Real.log (denominator n) := by
  have hv := denominator_pos n
  rw [Int.cast_pow]
  change Real.log |denominator n^3| = _
  rw [abs_of_pos (pow_pos hv 3), Real.log_pow]
  norm_num

/-- The W and ratio conclusions are derived, not producer fields. The
arithmetic boundary coefficient24 is proved from the explicit polynomial. -/
theorem conditional_pell_closure
    {F N W D delta : ℕ → ℝ} {constant CF CN CD Cdelta : ℝ}
    (hNoether : ∀ n, 12*(F n-N n) = W n+D n+delta n+constant)
    (hFiniteSection : ∀ n, |F n-Real.log (|(((pell n).1^3:ℤ):ℝ)|)| ≤ CF)
    (hNorm : ∀ n, |N n-(1/2:ℝ)*Real.log (nodeLength n)| ≤ CN)
    (hBoundarySection : ∀ n, |D n-Real.log (|(boundaryCoordinate n:ℝ)|)| ≤ CD)
    (hDelta : ∀ n, |delta n-((11/9:ℝ)*nodeLength n-6*Real.log (nodeLength n))| ≤ Cdelta) :
    (∀ n, |D n-24*Real.log (denominator n)| ≤ CD+boundaryErrorConstant) ∧
    (∀ n, |W n+(11/9:ℝ)*Real.log 2-(86/9:ℝ)*Real.log (denominator n)| ≤
      12*CF+12*CN+CD+boundaryErrorConstant+Cdelta+|constant|) ∧
    Tendsto (fun n => W n/D n) atTop (𝓝 (43/108:ℝ)) ∧
    Tendsto D atTop atTop := by
  have hF n : |F n-3*Real.log (denominator n)| ≤ CF := by
    simpa only [finite_hodge_coordinate_log] using hFiniteSection n
  have hD n := boundary_error_from_comparison n (hBoundarySection n)
  refine ⟨hD, ?_, ?_⟩
  · intro n
    have h := pell_noether_error n (hNoether n) (hF n) (hNorm n) (hD n) (hDelta n)
    convert h using 1 <;> ring
  · exact conditional_pell_ratio_limit hNoether hF hNorm hD hDelta

end ArithCoh.Parshin.PrymDoubleConicPell
