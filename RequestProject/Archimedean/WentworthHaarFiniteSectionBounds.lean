module

public import RequestProject.Archimedean.WentworthHaarFiniteTupleCoefficients
public import RequestProject.Archimedean.WentworthHaarDeterminantCoefficients

set_option autoImplicit false

/-!
# Uniform bounds for the literal finite Haar determinant coefficients

UNCOMPILED CANDIDATE. This is the finite-section domination needed to apply
Mathlib's existing Tannery theorem to the accepted Haar presentation series.
It introduces no alternative Hilbert carrier or generic determinant value.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthPlumbingSeam
open ArithCoh.Archimedean.WentworthCircle

theorem haarFiniteDeterminantCoefficient_norm_le
    {ι : Type*} [Fintype ι] (u v : ι → H) (n : ℕ) :
    ‖haarFiniteDeterminantCoefficient u v n‖ ≤
      (∑ k, ‖v k‖ * ‖u k‖) ^ n := by
  classical
  unfold haarFiniteDeterminantCoefficient
  calc
    _ ≤ ∑ t : Fin n → ι,
        ‖Matrix.det (fun i j => inner ℂ (v (t i)) (u (t j))) /
          (n.factorial : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ t : Fin n → ι, ∏ i : Fin n, (‖v (t i)‖ * ‖u (t i)‖) := by
      apply Finset.sum_le_sum
      intro t ht
      simpa only [Fintype.card_fin] using
        haar_normalized_pairing_det_norm_le_mass (fun i => u (t i)) (fun i => v (t i))
    _ = _ := (Fintype.sum_pow (fun k => ‖v k‖ * ‖u k‖) n).symm

theorem haarFiniteDeterminantCoefficient_eq_zero_of_card_lt
    {ι : Type*} [Fintype ι] [DecidableEq ι] (u v : ι → H)
    (n : ℕ) (hn : Fintype.card ι < n) :
    haarFiniteDeterminantCoefficient u v n = 0 := by
  classical
  rw [haarFiniteDeterminantCoefficient_eq_principal_sum]
  apply Finset.sum_eq_zero
  intro s hs
  exact if_neg (ne_of_lt ((Finset.card_le_univ s).trans_lt hn))

/-- The genuine finite determinant is also its finitely supported degree tsum. -/
theorem haar_finite_det_eq_tsum_tuple_coefficients
    {ι : Type*} [Fintype ι] [DecidableEq ι] (u v : ι → H) :
    Matrix.det (fun i j => (if i = j then (1 : ℂ) else 0) +
      inner ℂ (v i) (u j)) = ∑' n, haarFiniteDeterminantCoefficient u v n := by
  classical
  rw [haar_finite_det_eq_sum_tuple_coefficients]
  symm
  apply tsum_eq_sum
  intro n hn
  exact haarFiniteDeterminantCoefficient_eq_zero_of_card_lt u v n
    (Nat.lt_of_succ_le (by simpa only [Finset.mem_range, not_lt] using hn))

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
