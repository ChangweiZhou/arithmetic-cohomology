import TateCurvesTheta.TateCurve.AbelStep
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The first coordinate algebraization: weight two

For the actual pinned Tate coefficient families, the normalized weight-two
space is spanned by theta(-u)^2 and X(u)*theta(-u)^2. Thus every member,
divided by theta(-u)^2 off its actual zero orbit, is a linear polynomial in
Tate X. This is a coordinate-span theorem, not an assumed rationality interface.
It does not yet handle the arbitrary weights/divisors needed for F_N.
-/

noncomputable section
namespace Iut.SourceFaithful.GateAFiniteThetaWeightTwo
open TateCurvesTheta Module
open scoped BigOperators
variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
variable (T : TateParameter K)

abbrev W := T.weightSpace 2 ((T.q * (-1))⁻¹ ^ 2)
def constantVector : W T := ⟨T.thetaSqFam, T.isWeightFamily_thetaSqFam⟩
def coordinateVector : W T := ⟨T.XThetaSqCoeff, T.isWeightFamily_XThetaSq⟩

theorem eval_constant (u : Kˣ) :
    T.evalAt u 2 ((T.q * (-1))⁻¹ ^ 2) (constantVector T) = T.theta (-u) ^ 2 :=
  (T.hasSum_thetaSqFam u).tsum_eq

theorem eval_coordinate (u : Kˣ)
    (hu : ∀ n : ℤ, (T.q : K) ^ n * (u : K) ≠ 1) :
    T.evalAt u 2 ((T.q * (-1))⁻¹ ^ 2) (coordinateVector T) =
      T.X u * T.theta (-u) ^ 2 := (T.hasSum_XThetaSqCoeff hu).tsum_eq

/-- Two literal coordinate-series values are distinct; no curve-point or hmem premise. -/
theorem coordinate_witness_ne : T.X (T.sphereWitness 0) ≠ T.X (T.sphereWitness 1) := by
  intro h
  have h0 := T.norm_X_sphereWitness 0
  have h1 := T.norm_X_sphereWitness 1
  have hlt : ‖(T.q : K)‖⁻¹ ^ (2 * (0 + 1)) < ‖(T.q : K)‖⁻¹ ^ (2 * (1 + 1)) :=
    pow_lt_pow_right₀ ((one_lt_inv₀ T.norm_q_pos).mpr T.norm_lt_one) (by norm_num)
  rw [← h0, ← h1, h] at hlt
  exact lt_irrefl _ hlt

/-- The actual coordinate and constant sections are independent in weight two. -/
theorem coordinate_constant_independent :
    LinearIndependent K ![coordinateVector T, constantVector T] := by
  apply linearIndependent_fin2.mpr
  constructor
  · change constantVector T ≠ 0
    intro h
    have he := congrArg (T.evalAt (T.sphereWitness 0) 2 ((T.q * (-1))⁻¹ ^ 2)) h
    rw [eval_constant, map_zero] at he
    exact (pow_ne_zero 2 (T.theta_neg_ne_zero (T.sphereWitness_off_orbit 0))) he
  · intro a h
    change a • constantVector T = coordinateVector T at h
    have hx : ∀ u : Kˣ, (∀ n : ℤ, (T.q : K) ^ n * (u : K) ≠ 1) → T.X u = a := by
      intro u hu
      have he := congrArg (T.evalAt u 2 ((T.q * (-1))⁻¹ ^ 2)) h
      rw [map_smul, eval_constant, eval_coordinate T u hu] at he
      exact (mul_right_cancel₀ (pow_ne_zero 2 (T.theta_neg_ne_zero hu)) he).symm
    exact coordinate_witness_ne T
      ((hx _ (T.sphereWitness_off_orbit 0)).trans (hx _ (T.sphereWitness_off_orbit 1)).symm)

/-- The pinned coordinate families give the entire normalized weight-two space. -/
def coordinateBasis : Basis (Fin 2) K (W T) :=
  basisOfLinearIndependentOfCardEqFinrank (coordinate_constant_independent T) (by
      simpa using (T.finrank_weightSpace (A := ((T.q * (-1))⁻¹ ^ 2)) (by decide : 0 < 2)).symm)

/-- Concrete rationality for weight two: the normalized value is `a*X+b`. -/
theorem normalized_weightTwo_is_linear (c : W T) : ∃ a b : K,
    ∀ u : Kˣ, (∀ n : ℤ, (T.q : K) ^ n * (u : K) ≠ 1) →
      (T.evalAt u 2 ((T.q * (-1))⁻¹ ^ 2) c) / T.theta (-u) ^ 2 = a * T.X u + b := by
  let B := coordinateBasis T
  refine ⟨B.repr c 0, B.repr c 1, ?_⟩
  intro u hu
  have hc : (B.repr c 0) • coordinateVector T + (B.repr c 1) • constantVector T = c := by
    have h0 : B 0 = coordinateVector T := by simp [B, coordinateBasis]
    have h1 : B 1 = constantVector T := by simp [B, coordinateBasis]
    simpa only [Fin.sum_univ_two, h0, h1] using B.sum_repr c
  have he := congrArg (T.evalAt u 2 ((T.q * (-1))⁻¹ ^ 2)) hc
  rw [map_add, map_smul, map_smul, eval_coordinate T u hu, eval_constant] at he
  rw [← he]
  change ((B.repr c 0) * (T.X u * T.theta (-u) ^ 2) +
    (B.repr c 1) * T.theta (-u) ^ 2) / T.theta (-u) ^ 2 = _
  rw [show (B.repr c 0) * (T.X u * T.theta (-u) ^ 2) +
      (B.repr c 1) * T.theta (-u) ^ 2 =
      ((B.repr c 0) * T.X u + B.repr c 1) * T.theta (-u) ^ 2 by ring,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 (T.theta_neg_ne_zero hu))]

end Iut.SourceFaithful.GateAFiniteThetaWeightTwo
#print axioms Iut.SourceFaithful.GateAFiniteThetaWeightTwo.normalized_weightTwo_is_linear
