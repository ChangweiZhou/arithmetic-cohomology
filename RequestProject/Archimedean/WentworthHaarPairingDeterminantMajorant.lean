module

public import RequestProject.Archimedean.WentworthPlumbingFiniteFredholmSewing
public import Mathlib.Data.Fintype.Perm

set_option autoImplicit false

/-!
# A factorial majorant for the original Haar rank-one determinant entries

Uncompiled candidate. The vectors lie in the original complex probability-Haar
boundary space. This proves a concrete finite determinant bound rather than
assuming an infinite determinant comparison. The factorial cancels the expansion
coefficient in a later nuclear presentation series. Summability of that series
and its identification with the spectral determinant remain separate.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

open ArithCoh.Archimedean.WentworthCircle

/-- Elementary Leibniz/Cauchy--Schwarz bound on the literal Haar pairings.
No finite-dimensional assumption is imposed on the original Hilbert space. -/
theorem haar_pairing_det_norm_le_factorial_mass
    {ι : Type*} [Fintype ι] [DecidableEq ι] (u v : ι → H) :
    ‖Matrix.det (fun i j => inner ℂ (v i) (u j))‖ ≤
      (Nat.factorial (Fintype.card ι) : ℝ) * ∏ i, (‖v i‖ * ‖u i‖) := by
  classical
  rw [Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ σ : Equiv.Perm ι,
        ‖(((Equiv.Perm.sign σ : ℤ) : ℂ)) *
          ∏ i, inner ℂ (v (σ i)) (u i)‖ ≤
      ∑ _σ : Equiv.Perm ι, ∏ i, (‖v i‖ * ‖u i‖) := by
        apply Finset.sum_le_sum
        intro σ hσ
        have hSign : ‖(((Equiv.Perm.sign σ : ℤ) : ℂ))‖ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [norm_mul, hSign, one_mul, norm_prod]
        calc
          ∏ i, ‖inner ℂ (v (σ i)) (u i)‖ ≤
              ∏ i, (‖v (σ i)‖ * ‖u i‖) :=
            Finset.prod_le_prod (fun i _ => norm_nonneg _)
              (fun i _ => norm_inner_le_norm (v (σ i)) (u i))
          _ = ∏ i, (‖v i‖ * ‖u i‖) := by
            rw [Finset.prod_mul_distrib, Equiv.prod_comp σ (fun i : ι => ‖v i‖),
              ← Finset.prod_mul_distrib]
    _ = (Nat.factorial (Fintype.card ι) : ℝ) *
        ∏ i, (‖v i‖ * ‖u i‖) := by
      simp [Fintype.card_perm]

/-- The literal factorial-normalized coefficient has the product-mass bound
needed for an absolutely convergent rank-one determinant expansion. -/
theorem haar_normalized_pairing_det_norm_le_mass
    {ι : Type*} [Fintype ι] [DecidableEq ι] (u v : ι → H) :
    ‖Matrix.det (fun i j => inner ℂ (v i) (u j)) /
      (Nat.factorial (Fintype.card ι) : ℂ)‖ ≤ ∏ i, (‖v i‖ * ‖u i‖) := by
  rw [norm_div, Complex.norm_natCast]
  have hFact : (0 : ℝ) < (Nat.factorial (Fintype.card ι) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (Fintype.card ι)
  apply (div_le_iff₀ hFact).2
  exact (haar_pairing_det_norm_le_factorial_mass u v).trans_eq (mul_comm _ _)

/-- The same coefficient bound holds after the original physical sewing,
using its checked actual-adjoint determinant identity. -/
theorem sewn_haar_normalized_pairing_det_norm_le_mass
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (phi : Angle) (u v : ι → H) :
    ‖Matrix.det (fun i j =>
      inner ℂ ((angleExchangeHaarIsometry phi).toContinuousLinearMap.adjoint (v i))
        (angleExchangeHaarIsometry phi (u j))) /
      (Nat.factorial (Fintype.card ι) : ℂ)‖ ≤ ∏ i, (‖v i‖ * ‖u i‖) := by
  rw [angleExchangeHaar_finite_pairing_det]
  exact haar_normalized_pairing_det_norm_le_mass u v

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
