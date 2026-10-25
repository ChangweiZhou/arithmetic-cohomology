import GateAFiniteThetaWeightTwo
import TateCurvesTheta.TateCurve.TatePointOnCurve

/-!
# The actual coordinate span in weight three

Uses the original pinned theta coefficient families, their dimension, and the
proved Weierstrass equation. No algebraization conclusion is assumed. The
explicit characteristic requirement belongs to the upstream equation proof.
This is still a bounded-weight result; no all-N theta-cover identification follows.
-/
noncomputable section
namespace Iut.SourceFaithful.GateAFiniteThetaWeightThree
open TateCurvesTheta Module Polynomial
variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
variable (T : TateParameter K)

theorem X_witness_injective : Function.Injective (fun n : ℕ => T.X (T.sphereWitness n)) := by
  intro i j hij
  have h := congrArg norm hij
  rw [T.norm_X_sphereWitness, T.norm_X_sphereWitness] at h
  have he := pow_right_injective₀ (inv_pos.mpr T.norm_q_pos)
    (ne_of_gt ((one_lt_inv₀ T.norm_q_pos).mpr T.norm_lt_one)) h
  omega

/-- The actual Tate series cannot lie on one affine line. -/
theorem no_affine_relation (h12 : (12 : K) ≠ 0) (a b : K) :
    ¬ ∀ u : Kˣ, (∀ n : ℤ, (T.q : K) ^ n * (u : K) ≠ 1) →
      T.Y u = a * T.X u + b := by
  intro hline
  let P : K[X] := -X ^ 3 + C (a ^ 2 + a) * X ^ 2 +
    C (2 * a * b + b - T.a₄) * X + C (b ^ 2 - T.a₆)
  have hroot (n : ℕ) : P.IsRoot (T.X (T.sphereWitness n)) := by
    let u := T.sphereWitness n
    have hu := T.sphereWitness_off_orbit n
    have heq := (T.tateCurve_equation_iff (T.X u) (T.Y u)).mp
      (T.tatePoint_mem' h12 hu)
    rw [hline u hu] at heq
    change Polynomial.eval (T.X u) P = 0
    simp only [P, eval_add, eval_neg, eval_pow, eval_X, eval_mul, eval_C]
    linear_combination heq
  have hpzero : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P
    ((Set.infinite_range_of_injective (X_witness_injective T)).mono (by
      rintro x ⟨n, rfl⟩
      exact hroot n))
  have hc := congrArg (fun Q : K[X] => Q.coeff 3) hpzero
  have hPC : P.coeff 3 = (-1 : K) := by
    simp only [P, coeff_add, coeff_neg, coeff_X_pow, coeff_C_mul_X_pow,
      coeff_C_mul_X, coeff_C]
    norm_num
  have hc' : (-1 : K) = 0 := by
    rw [hPC] at hc
    simpa only [coeff_zero] using hc
  exact neg_ne_zero.mpr one_ne_zero hc'

abbrev W := T.weightSpace 3 ((T.q * (-1))⁻¹ ^ 3)
def constantVector : W T := ⟨T.thetaCubeFam, T.isWeightFamily_thetaCubeFam⟩
def coordinateVector : W T := ⟨T.xThetaCubeFam, T.isWeightFamily_xThetaCubeFam⟩
def ordinateVector : W T := ⟨T.YThetaCubeCoeff, T.isWeightFamily_YThetaCube⟩

theorem eval_constant (u : Kˣ) :
    T.evalAt u 3 ((T.q * (-1))⁻¹ ^ 3) (constantVector T) = T.theta (-u) ^ 3 :=
  (T.hasSum_thetaCubeFam u).tsum_eq

theorem eval_coordinate (u : Kˣ)
    (hu : ∀ n : ℤ, (T.q : K) ^ n * (u : K) ≠ 1) :
    T.evalAt u 3 ((T.q * (-1))⁻¹ ^ 3) (coordinateVector T) =
      T.X u * T.theta (-u) ^ 3 := by
  have h := (T.hasSum_xThetaCubeFam hu).tsum_eq
  change (∑' n : ℤ, T.xThetaCubeFam n * (u : K) ^ n) = _
  rw [h]
  ring

theorem eval_ordinate (u : Kˣ)
    (hu : ∀ n : ℤ, (T.q : K) ^ n * (u : K) ≠ 1) :
    T.evalAt u 3 ((T.q * (-1))⁻¹ ^ 3) (ordinateVector T) =
      T.Y u * T.theta (-u) ^ 3 := (T.hasSum_YThetaCubeCoeff hu).tsum_eq

/-- Coordinate and constant sections remain independent after multiplying by theta. -/
theorem coordinate_constant_independent :
    LinearIndependent K ![coordinateVector T, constantVector T] := by
  apply linearIndependent_fin2.mpr
  constructor
  · change constantVector T ≠ 0
    intro h
    have he := congrArg (T.evalAt (T.sphereWitness 0) 3 ((T.q * (-1))⁻¹ ^ 3)) h
    rw [eval_constant, map_zero] at he
    exact (pow_ne_zero 3 (T.theta_neg_ne_zero (T.sphereWitness_off_orbit 0))) he
  · intro a h
    change a • constantVector T = coordinateVector T at h
    have hx : ∀ u : Kˣ, (∀ n : ℤ, (T.q : K) ^ n * (u : K) ≠ 1) → T.X u = a := by
      intro u hu
      have he := congrArg (T.evalAt u 3 ((T.q * (-1))⁻¹ ^ 3)) h
      rw [map_smul, eval_constant, eval_coordinate T u hu] at he
      exact (mul_right_cancel₀ (pow_ne_zero 3 (T.theta_neg_ne_zero hu)) he).symm
    exact GateAFiniteThetaWeightTwo.coordinate_witness_ne T
      ((hx _ (T.sphereWitness_off_orbit 0)).trans (hx _ (T.sphereWitness_off_orbit 1)).symm)

/-- The genuine Y section supplies the third, independent coordinate. -/
theorem coordinate_independent (h12 : (12 : K) ≠ 0) :
    LinearIndependent K ![ordinateVector T, coordinateVector T, constantVector T] := by
  apply linearIndependent_finCons.mpr
  refine ⟨coordinate_constant_independent T, ?_⟩
  intro hspan
  have hrange : Set.range ![coordinateVector T, constantVector T] =
      {coordinateVector T, constantVector T} := Matrix.range_cons_cons_empty _ _ _
  rw [hrange, Submodule.mem_span_pair] at hspan
  obtain ⟨a, b, hab⟩ := hspan
  apply no_affine_relation T h12 a b
  intro u hu
  have he := congrArg (T.evalAt u 3 ((T.q * (-1))⁻¹ ^ 3)) hab
  rw [map_add, map_smul, map_smul, eval_coordinate T u hu, eval_constant,
    eval_ordinate T u hu] at he
  have he' : (a * T.X u + b) * T.theta (-u) ^ 3 = T.Y u * T.theta (-u) ^ 3 := by
    convert he using 1 <;> ring
  exact (mul_right_cancel₀ (pow_ne_zero 3 (T.theta_neg_ne_zero hu)) he').symm

/-- Every normalized weight-three section is an affine polynomial in the actual X,Y. -/
def coordinateBasis (h12 : (12 : K) ≠ 0) : Basis (Fin 3) K (W T) :=
  basisOfLinearIndependentOfCardEqFinrank (coordinate_independent T h12) (by
    simpa using (T.finrank_weightSpace (A := ((T.q * (-1))⁻¹ ^ 3)) (by decide : 0 < 3)).symm)

/-- Explicit rational expression supplied by the coordinate basis, off the true zero orbit. -/
theorem normalized_weightThree_is_affine (h12 : (12 : K) ≠ 0) (c : W T) :
    ∃ a b d : K, ∀ u : Kˣ,
      (∀ n : ℤ, (T.q : K) ^ n * (u : K) ≠ 1) →
      (T.evalAt u 3 ((T.q * (-1))⁻¹ ^ 3) c) / T.theta (-u) ^ 3 =
        a * T.Y u + b * T.X u + d := by
  let B := coordinateBasis T h12
  refine ⟨B.repr c 0, B.repr c 1, B.repr c 2, ?_⟩
  intro u hu
  have hc : (B.repr c 0) • ordinateVector T + (B.repr c 1) • coordinateVector T +
      (B.repr c 2) • constantVector T = c := by
    have h0 : B 0 = ordinateVector T := by simp [B, coordinateBasis]
    have h1 : B 1 = coordinateVector T := by simp [B, coordinateBasis]
    have h2 : B 2 = constantVector T := by simp [B, coordinateBasis]
    simpa only [Fin.sum_univ_three, h0, h1, h2] using B.sum_repr c
  have he := congrArg (T.evalAt u 3 ((T.q * (-1))⁻¹ ^ 3)) hc
  rw [map_add, map_add, map_smul, map_smul, map_smul,
    eval_ordinate T u hu, eval_coordinate T u hu, eval_constant] at he
  rw [← he]
  change ((B.repr c 0) * (T.Y u * T.theta (-u) ^ 3) +
    (B.repr c 1) * (T.X u * T.theta (-u) ^ 3) +
    (B.repr c 2) * T.theta (-u) ^ 3) / T.theta (-u) ^ 3 = _
  rw [show (B.repr c 0) * (T.Y u * T.theta (-u) ^ 3) +
      (B.repr c 1) * (T.X u * T.theta (-u) ^ 3) +
      (B.repr c 2) * T.theta (-u) ^ 3 =
      ((B.repr c 0) * T.Y u + (B.repr c 1) * T.X u + B.repr c 2) *
        T.theta (-u) ^ 3 by ring,
    mul_div_cancel_right₀ _ (pow_ne_zero 3 (T.theta_neg_ne_zero hu))]

end Iut.SourceFaithful.GateAFiniteThetaWeightThree
#print axioms Iut.SourceFaithful.GateAFiniteThetaWeightThree.coordinateBasis

#print axioms Iut.SourceFaithful.GateAFiniteThetaWeightThree.normalized_weightThree_is_affine
