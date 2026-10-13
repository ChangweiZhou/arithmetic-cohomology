module

public import RequestProject.Archimedean.WentworthHaarPairingDeterminantMajorant
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false

/-!
# Coefficients of the original Haar rank-one presentation

UNCOMPILED CANDIDATE. These are the factorial-normalized determinants of the
literal pairings on the original probability-Haar Hilbert space. This file
establishes the inner tuple sums and their product-mass bounds. It does not
assert independence of a rank-one presentation or identify a spectral determinant.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthPlumbingSeam
open ArithCoh.Archimedean.WentworthCircle

/-- Absolute rank-one mass of this particular original Haar presentation. -/
def haarRankOnePresentationMass (u v : ℕ → H) : ℝ :=
  ∑' k, ‖v k‖ * ‖u k‖

/-- This is exactly the sum of the original individual rank-one operator
norms used by the geometric annulus and continuation mass producers. -/
theorem haarRankOnePresentationMass_eq_tsum_norm (u v : ℕ → H) :
    haarRankOnePresentationMass u v =
      ∑' k, ‖InnerProductSpace.rankOne ℂ (u k) (v k)‖ := by
  simp only [haarRankOnePresentationMass, InnerProductSpace.norm_rankOne, mul_comm]

/-- The degree-n determinant coefficient, before any infinite degree summation. -/
def haarDeterminantCoefficient (u v : ℕ → H) (n : ℕ) : ℂ :=
  ∑' t : Fin n → ℕ,
    Matrix.det (fun i j => inner ℂ (v (t i)) (u (t j))) / (n.factorial : ℂ)

private theorem tupleMass_hasSum (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hs : Summable a) (n : ℕ) :
    HasSum (fun t : Fin n → ℕ => ∏ i, a (t i)) ((∑' k, a k) ^ n) := by
  classical
  induction n with
  | zero =>
      simpa using (hasSum_fintype (fun _ : Fin 0 → ℕ => (1 : ℝ)))
  | succ n ih =>
      have hi : Summable (fun t : Fin n → ℕ => ∏ i : Fin n, a (t i)) :=
        HasSum.summable ih
      have hn : 0 ≤ (fun t : Fin n → ℕ => ∏ i : Fin n, a (t i)) := by
        intro t
        exact Finset.prod_nonneg (fun i _ => ha (t i))
      have hp : Summable (fun x : ℕ × (Fin n → ℕ) => a x.1 * ∏ i, a (x.2 i)) :=
        Summable.mul_of_nonneg (f := a)
          (g := fun t : Fin n → ℕ => ∏ i : Fin n, a (t i)) hs hi ha hn
      have hh : HasSum (fun x : ℕ × (Fin n → ℕ) => a x.1 * ∏ i, a (x.2 i))
          ((∑' k, a k) * (∑' k, a k) ^ n) :=
        HasSum.mul (α := ℝ) (ι := ℕ) (κ := Fin n → ℕ)
          (f := a) (g := fun t : Fin n → ℕ => ∏ i : Fin n, a (t i))
          (s := ∑' k, a k) (t := (∑' k, a k) ^ n) hs.hasSum ih hp
      apply (Equiv.hasSum_iff
        (f := fun t : Fin (n + 1) → ℕ => ∏ i : Fin (n + 1), a (t i))
        (a := (∑' k, a k) ^ (n + 1))
        (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ))).mp
      simpa only [Function.comp_def, Fin.consEquiv_apply, Fin.prod_univ_succ,
        Fin.cons_zero, Fin.cons_succ, pow_succ'] using hh

/-- The literal normalized determinant terms are absolutely summable over all
ordered tuples, including repeated indices, whose determinant vanishes. -/
theorem haarDeterminantCoefficient_summable_norm (u v : ℕ → H)
    (hm : Summable (fun k => ‖v k‖ * ‖u k‖)) (n : ℕ) :
    Summable (fun t : Fin n → ℕ =>
      ‖Matrix.det (fun i j => inner ℂ (v (t i)) (u (t j))) / (n.factorial : ℂ)‖) := by
  have ht := tupleMass_hasSum (fun k => ‖v k‖ * ‖u k‖)
    (fun k => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hm n
  apply ht.summable.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro t
  simpa only [Fintype.card_fin] using
    haar_normalized_pairing_det_norm_le_mass (fun i => u (t i)) (fun i => v (t i))

/-- The coefficient has the exact geometric-series majorant required near
zero nuclear mass, without an infinite-dimensional trace convention. -/
theorem haarDeterminantCoefficient_norm_le (u v : ℕ → H)
    (hm : Summable (fun k => ‖v k‖ * ‖u k‖)) (n : ℕ) :
    ‖haarDeterminantCoefficient u v n‖ ≤ haarRankOnePresentationMass u v ^ n := by
  apply tsum_of_norm_bounded (tupleMass_hasSum (fun k => ‖v k‖ * ‖u k‖)
    (fun k => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hm n)
  intro t
  simpa only [Fintype.card_fin] using
    haar_normalized_pairing_det_norm_le_mass (fun i => u (t i)) (fun i => v (t i))

/-- The empty determinant supplies the constant coefficient one. -/
theorem haarDeterminantCoefficient_zero (u v : ℕ → H) :
    haarDeterminantCoefficient u v 0 = 1 := by
  simp [haarDeterminantCoefficient, Matrix.det_isEmpty]

/-- Each coefficient is preserved by the literal physical angular sewing. -/
theorem haarDeterminantCoefficient_sewing (phi : Angle) (u v : ℕ → H) (n : ℕ) :
    haarDeterminantCoefficient
      (fun k => angleExchangeHaarIsometry phi (u k))
      (fun k => (angleExchangeHaarIsometry phi).toContinuousLinearMap.adjoint (v k)) n =
    haarDeterminantCoefficient u v n := by
  unfold haarDeterminantCoefficient
  apply tsum_congr
  intro t
  rw [angleExchangeHaar_finite_pairing_det]

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
