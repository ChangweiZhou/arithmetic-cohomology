module

public import RequestProject.Archimedean.ChartCompactSchurColumns
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A literal receiving-column formula identifies the received operator
with its genuine compact Schur kernel. All absolute Fubini bounds are
discharged by the compact-column theorem. -/

@[expose] public noncomputable section

open Set MeasureTheory Filter

namespace ArithCoh.Archimedean

theorem compactSchur_operator_eq_receiving_columns
    (E : L2SchurKernel (volume : Measure ℂ) (volume : Measure ℂ))
    (R Q : Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ))
    (F : ℂ → Lp ℂ 2 (volume : Measure ℂ)) (S T : Set ℂ)
    (hS : IsCompact S) (hT : IsCompact T)
    (hF : ∀ y, (R (F y) : ℂ → ℂ) =ᵐ[volume] fun x => E.kernel x y)
    (htarget : ∀ x y, x ∉ S → E.kernel x y = 0)
    (hsource : ∀ x y, y ∉ T → E.kernel x y = 0)
    (hcont : Continuous (fun p : ℂ × ℂ => E.kernel p.1 p.2))
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ x y, ‖E.kernel x y‖ ≤ B)
    (u : Lp ℂ 2 (volume : Measure ℂ))
    (hFi : Integrable (fun y : ℂ => u y • F y))
    (hQ : Q u = ∫ y : ℂ, u y • F y) :
    E.operator u = R (Q u) := by
  rw [compactSchur_operator_eq_integral_columns E (fun y => R (F y)) S T hS hT hF
    htarget hsource hcont hB hbound u, hQ, ← R.integral_comp_comm hFi]
  apply integral_congr_ae
  exact Eventually.of_forall (fun y => (R.map_smul (u y) (F y)).symm)

end ArithCoh.Archimedean
