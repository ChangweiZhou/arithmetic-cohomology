module
public import RequestProject.Parshin.Tangential.Initial
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.Tangential
open ArithCoh.Parshin.Horikawa

def corrected (δ residual logG : ℝ) : ℝ :=
  12*Real.log (2*Real.pi)-δ-4/3*Real.log |residual|-6*logG

theorem corrected_identity {δ residual logG modularLog s : ℝ}
    (hm : modularLog = 2*Real.log |s|+2*Real.log |residual|+9*logG) :
    phi δ modularLog-4/3*Real.log |s|⁻¹ = corrected δ residual logG := by
  unfold phi corrected; rw [Real.log_inv]; linarith

/-- Several variables vary on the same compact smooth parameter space.
Neither a one-parameter boundary theorem nor a final metric bound is supplied. -/
theorem compact_corrected {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {δ residual gram : X → ℝ} (hδ : Continuous δ) (hB : Continuous residual)
    (hG : Continuous gram) (hBn : ∀ x, residual x ≠ 0) (hGp : ∀ x, 0 < gram x) :
    Continuous (fun x => corrected (δ x) (residual x) (Real.log (gram x))) ∧
    ∃ C : ℝ, ∀ x, |corrected (δ x) (residual x) (Real.log (gram x))| ≤ C := by
  have hh : Continuous (fun x => corrected (δ x) (residual x) (Real.log (gram x))) := by
    unfold corrected
    exact ((continuous_const.sub hδ).sub (continuous_const.mul
      (hB.abs.log (fun x => abs_ne_zero.mpr (hBn x))))).sub
      (continuous_const.mul (hG.log (fun x => (hGp x).ne')))
  exact ⟨hh,ArithCoh.Parshin.Atlas.compact_remainder_bound hh⟩

theorem central_value {δ B logG D8 : ℝ} (hB : B = 2^12*D8) :
    corrected δ B logG = 12*Real.log (2*Real.pi)-δ-4/3*Real.log |2^12*D8|-6*logG := by rw [hB]; rfl

theorem full_chart_remaining_target {e Δ δ0 δ1 hyp Φ L R : ℝ}
    (he : e = 1/3*δ0+3*δ1+4/3*hyp+Φ) (hΔ : Δ = δ0+δ1)
    (hΦ : Φ = 4/3*L+R) :
    e-3*Δ = 4/3*(hyp+L-2*δ0)+R := by linarith
end ArithCoh.Parshin.Tangential
