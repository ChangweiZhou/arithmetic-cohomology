import GateAFiniteThetaMonomialFamilies
import GateAFiniteThetaCoordinateEvaluation

/-!
# Coordinate span of the actual normalized theta weight spaces

The k explicit sections indexed by pole degrees 0,2,...,k are constructed by
pinned theta/coordinate convolution, not postulated. Independence is transferred
from the actual coordinate ring's polynomial/Weierstrass basis through faithful
evaluation. Dimension k then gives the span. This does not assert that F_N has
been supplied with the required same-weight coefficient families or a divisor.
-/
noncomputable section
namespace Iut.SourceFaithful.GateAFiniteThetaCoordinateSpan
open TateCurvesTheta Module Polynomial WeierstrassCurve.Affine
open GateAFiniteThetaMonomialFamilies GateAFiniteThetaCoordinateEvaluation
variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
variable (T : TateParameter K)

abbrev Space (k : ℕ) := T.weightSpace k (multiplier T ^ k)
def poleDegree {k : ℕ} (j : Fin k) : ℕ := if j.val = 0 then 0 else j.val+1
def yExponent {k : ℕ} (j : Fin k) : ℕ := poleDegree j % 2
def xExponent {k : ℕ} (j : Fin k) : ℕ := (poleDegree j - 3 * yExponent j) / 2
def padding {k : ℕ} (j : Fin k) : ℕ := k - poleDegree j
def yIndex {k : ℕ} (j : Fin k) : Fin 2 := ⟨yExponent j, Nat.mod_lt _ (by decide)⟩
def monomialIndex {k : ℕ} (j : Fin k) : ℕ × Fin 2 := (xExponent j, yIndex j)

theorem exponent_degree {k : ℕ} (j : Fin k) :
    2 * xExponent j + 3 * yExponent j = poleDegree j := by
  have hd : poleDegree j = 0 ∨ 2 ≤ poleDegree j := by
    unfold poleDegree
    split_ifs <;> omega
  have hm := Nat.mod_two_eq_zero_or_one (poleDegree j)
  unfold xExponent yExponent
  rcases hm with hm | hm <;> rcases hd with hd | hd <;> omega

theorem full_weight {k : ℕ} (j : Fin k) :
    2 * xExponent j + 3 * yExponent j + padding j = k := by
  have hj := j.isLt
  have hd : poleDegree j ≤ k := by
    unfold poleDegree
    split_ifs <;> omega
  rw [exponent_degree]
  unfold padding
  omega

theorem monomialIndex_injective {k : ℕ} : Function.Injective (@monomialIndex k) := by
  intro i j hij
  have hx := congrArg Prod.fst hij
  have hy := congrArg (fun ij : ℕ × Fin 2 => ij.2.val) hij
  change xExponent i = xExponent j at hx
  change yExponent i = yExponent j at hy
  have hi := exponent_degree i
  have hj := exponent_degree j
  have hd : poleDegree i = poleDegree j := by omega
  apply Fin.ext
  unfold poleDegree at hd
  split_ifs at hd <;> omega

def family {k : ℕ} (j : Fin k) : Space T k :=
  ⟨monomialCoeff T (xExponent j) (yExponent j) (padding j), by
    have h := monomial_weight T (xExponent j) (yExponent j) (padding j)
    change T.IsWeightFamily k (multiplier T ^ k)
      (monomialCoeff T (xExponent j) (yExponent j) (padding j))
    simpa only [full_weight] using h⟩

def normalizedEvaluation (k : ℕ) : Space T k →ₗ[K] (OffOrbit T → K) where
  toFun c u := T.evalAt u.1 k (multiplier T ^ k) c / T.theta (-u.1) ^ k
  map_add' c d := by
    funext u
    simp only [map_add, Pi.add_apply, add_div]
  map_smul' a c := by
    funext u
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem normalized_family {k : ℕ} (j : Fin k) (u : OffOrbit T) :
    normalizedEvaluation T k (family T j) u = T.X u.1 ^ xExponent j * T.Y u.1 ^ yExponent j := by
  change (∑' n : ℤ, monomialCoeff T (xExponent j) (yExponent j) (padding j) n *
    (u.1 : K) ^ n) / T.theta (-u.1) ^ k = _
  rw [monomial_value T _ _ _ u.1 u.2, full_weight]
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ (T.theta_neg_ne_zero u.2))

theorem evaluated_coordinate_monomial (h12 : (12 : K) ≠ 0) {k : ℕ}
    (j : Fin k) (u : OffOrbit T) :
    evaluationAlg T h12 (GateAFiniteThetaCoordinateEvaluation.coordinateBasis T (monomialIndex j)) u =
      T.X u.1 ^ xExponent j * T.Y u.1 ^ yExponent j := by
  have hpoly : (Polynomial.basisMonomials K) (xExponent j) = X ^ xExponent j := by
    change Polynomial.monomial (xExponent j) (1 : K) = _
    rw [← C_mul_X_pow_eq_monomial, C_1, one_mul]
  rw [GateAFiniteThetaCoordinateEvaluation.coordinateBasis, Basis.smulTower_apply]
  change evaluation T h12
    ((Polynomial.basisMonomials K) (xExponent j) •
      CoordinateRing.basis (Curve T) (yIndex j)) u = _
  rw [hpoly]
  rcases Nat.mod_two_eq_zero_or_one (poleDegree j) with hy | hy
  · have hy' : yExponent j = 0 := hy
    have hi : yIndex j = 0 := Fin.ext hy'
    rw [hi, CoordinateRing.basis_zero, hy', pow_zero, mul_one]
    simpa only [zero_smul, add_zero, eval_pow, eval_X, eval_zero, zero_mul] using
      evaluation_basis T h12 (X ^ xExponent j) 0 u
  · have hy' : yExponent j = 1 := hy
    have hi : yIndex j = 1 := Fin.ext hy'
    rw [hi, CoordinateRing.basis_one, hy', pow_one]
    simpa only [zero_smul, zero_add, eval_zero, eval_pow, eval_X] using
      evaluation_basis T h12 0 (X ^ xExponent j) u

/-- Every explicit normalized theta coordinate section is independent. -/
theorem family_independent (h12 : (12 : K) ≠ 0) (k : ℕ) :
    LinearIndependent K (@family K _ _ _ T k) := by
  have himages : LinearIndependent K
      (fun j : Fin k => evaluationAlg T h12
        (GateAFiniteThetaCoordinateEvaluation.coordinateBasis T (monomialIndex j))) :=
    (coordinate_monomials_independent T h12).comp monomialIndex monomialIndex_injective
  have heq : normalizedEvaluation T k ∘ (@family K _ _ _ T k) =
      fun j : Fin k => evaluationAlg T h12
        (GateAFiniteThetaCoordinateEvaluation.coordinateBasis T (monomialIndex j)) := by
    funext j u
    rw [Function.comp_apply, normalized_family, evaluated_coordinate_monomial]
  apply LinearIndependent.of_comp (normalizedEvaluation T k)
  rw [heq]
  exact himages

/-- The actual coordinate sections form the entire normalized positive-weight space. -/
def coordinateSectionBasis (h12 : (12 : K) ≠ 0) {k : ℕ} (hk : 0 < k) :
    Basis (Fin k) K (Space T k) := by
  letI : FiniteDimensional K (Space T k) := T.finiteDimensional_weightSpace hk
  exact basisOfLinearIndependentOfCardEqFinrank' (family T) (family_independent T h12 k)
    (by simpa using (T.finrank_weightSpace (A := multiplier T ^ k) hk).symm)

/-- Concrete coordinate algebraization for a supplied actual normalized theta section. -/
theorem normalized_section_polynomial (h12 : (12 : K) ≠ 0) {k : ℕ} (hk : 0 < k)
    (c : Space T k) :
    ∃ r : WeierstrassCurve.Affine.CoordinateRing (Curve T),
      normalizedEvaluation T k c = evaluationAlg T h12 r := by
  let B := coordinateSectionBasis T h12 hk
  refine ⟨∑ j : Fin k, B.repr c j •
    GateAFiniteThetaCoordinateEvaluation.coordinateBasis T (monomialIndex j), ?_⟩
  have hb (j : Fin k) : B j = family T j := by simp [B, coordinateSectionBasis]
  have hc : ∑ j : Fin k, B.repr c j • family T j = c := by
    simpa only [hb] using B.sum_repr c
  have he := congrArg (normalizedEvaluation T k) hc
  simp only [map_sum, map_smul] at he
  rw [← he, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  congr 1
  funext u
  rw [normalized_family, evaluated_coordinate_monomial]

end Iut.SourceFaithful.GateAFiniteThetaCoordinateSpan
#print axioms Iut.SourceFaithful.GateAFiniteThetaCoordinateSpan.coordinateSectionBasis
#print axioms Iut.SourceFaithful.GateAFiniteThetaCoordinateSpan.normalized_section_polynomial
