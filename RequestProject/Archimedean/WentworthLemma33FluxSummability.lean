module

public import RequestProject.Archimedean.WentworthFourierGreenForm

set_option autoImplicit false

/-!
# Infinite ℓ² Green flux: convert the form and Hilbert pairing to a tsum

The initial Green flux of the genuine Fourier ODE is the scalar
sequence n f_n² + (Qf)_n f_n. The frequency term is summable on
the already constructed weighted form domain; the mixed pairing
is summable by a direct Cauchy/Young majorant for two actual lp²
vectors, without treating the unbounded frequency multiplier as a CLM.

These results constitute only the initial-flux bridge; they do NOT
assume the desired expanding harmonic continuation.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthLemma33

open ArithCoh.Archimedean.WentworthHilbert
open ArithCoh.Archimedean.WentworthFourierGreen
open InnerProductSpace

/-- A direct real Cauchy/Young majorant for two lp² coordinate vectors. -/
theorem lp_pairing_term_abs_le (f g : H) (n : ℕ) :
    |f n * g n| ≤ (f n)^2 + (g n)^2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|f n| - |g n|),
    sq_abs (f n), sq_abs (g n)]

/-- Mixed Fourier coordinates are absolutely summable, *derived*
from the two native Mathlib lp² norms. -/
theorem lp_pairing_summable (f g : H) :
    Summable (fun n : ℕ => f n * g n) := by
  have hs : Summable (fun n : ℕ => (f n)^2 + (g n)^2) :=
    (hilbert_squareSummable f).add (hilbert_squareSummable g)
  have habs : Summable (fun n : ℕ => |f n * g n|) :=
    Summable.of_nonneg_of_le (fun n => abs_nonneg _)
      (lp_pairing_term_abs_le f g) hs
  have hnorm : Summable (fun n : ℕ => ‖f n * g n‖) := by
    simpa only [Real.norm_eq_abs] using habs
  exact hnorm.of_norm

/-- The actual lp² inner product is the convergent scalar pairing.
No abstract summability input is postulated. -/
theorem lp_pairing_tsum_eq_inner (f g : H) :
    (∑' n : ℕ, f n * g n) = ⟪f,g⟫_ℝ := by
  rw [lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  simp only [RCLike.inner_apply, RCLike.conj_to_real]
  ring

/-- The literal initial harmonic flux is summable on the weighted
form domain and equals the **actual** Hilbert Green quadratic form. -/
theorem green_initial_flux_tsum_eq (Q : H →L[ℝ] H)
    (f : H) (hf : FormDomain f) :
    (∑' n : ℕ, ((n : ℝ) * (f n)^2 + ((Q f) n) * (f n))) =
      formEnergy f + ⟪Q f,f⟫_ℝ := by
  have hpair := lp_pairing_summable (Q f) f
  rw [hf.tsum_add hpair]
  change formEnergy f + (∑' n : ℕ, ((Q f) n * (f n))) =
    formEnergy f + ⟪Q f, f⟫_ℝ
  rw [lp_pairing_tsum_eq_inner]

/-- This initial Fourier flux is nonnegative precisely when the
checked weighted Green positivity hypothesis is available. -/
theorem green_initial_flux_nonneg (Q : H →L[ℝ] H)
    (hGreen : GreenPositive Q) (f : H) (hf : FormDomain f) :
    0 ≤ (∑' n : ℕ, ((n : ℝ) * (f n)^2 + ((Q f) n) * (f n))) := by
  rw [green_initial_flux_tsum_eq Q f hf]
  exact hGreen f hf

end ArithCoh.Archimedean.WentworthLemma33

end
