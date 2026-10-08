import RequestProject.Parshin.PrymDoubleConic.PolynomialGrowth
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
The actual double-conic boundary polynomial along a rational parameter.
All coefficients below are explicit integers. The factor at `T = 1/2`, its
degree-twelve cofactor, and a positive Bernstein certificate are proved here.
The homogeneous evaluations are integer section coordinates, rather than
finite-place or metric invariants. Their geometric comparison is separate.
-/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.PrymDoubleConicPell

def cofactorLeading : ℤ := 1414373655276224

def cofactorCoefficients : Fin 12 → ℤ :=
  ![131769647919104, -487988093673472, 162182439883264,
    3305458839391360, -8506432438040848, 4877980727524056,
    15059423629864939, -40991338314266050, 54333206733113363,
    -47099349563859224, 27098725485932096, -9297541006669248]

def cofactorPolynomial : Polynomial ℤ :=
  Polynomial.C cofactorLeading * Polynomial.X ^ 12 +
    ∑ i : Fin 12, Polynomial.C (cofactorCoefficients i) * Polynomial.X ^ (i : ℕ)

def cofactorValue {K : Type*} [CommRing K] (T : K) : K :=
  (cofactorLeading : K) * T ^ 12 +
    ∑ i : Fin 12, (cofactorCoefficients i : K) * T ^ (i : ℕ)

theorem cofactorPolynomial_eval₂ {K : Type*} [CommRing K] (T : K) :
    cofactorPolynomial.eval₂ (Int.castRingHom K) T = cofactorValue T := by
  simp only [cofactorPolynomial, cofactorValue, Polynomial.eval₂_add,
    Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C,
    Polynomial.eval₂_X, Polynomial.eval₂_finset_sum, Int.coe_castRingHom]

/-- An equality of the actual integer polynomials, not just an equality at
the distinguished root. -/
theorem criticalPolynomial_factor :
    PrymDoubleConic.criticalPolynomial =
      (2 * Polynomial.X - 1) * cofactorPolynomial := by
  norm_num [PrymDoubleConic.criticalPolynomial, PrymDoubleConic.leading,
    PrymDoubleConic.coefficients, cofactorPolynomial, cofactorLeading,
    cofactorCoefficients, Fin.sum_univ_succ]
  ring

private theorem cofactor_tail_natDegree_le :
    (∑ i : Fin 12, Polynomial.C (cofactorCoefficients i) *
      Polynomial.X ^ (i : ℕ)).natDegree ≤ 11 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem cofactorPolynomial_natDegree : cofactorPolynomial.natDegree = 12 := by
  have hlead : cofactorLeading ≠ 0 := by norm_num [cofactorLeading]
  have htop := Polynomial.natDegree_C_mul_X_pow 12 cofactorLeading hlead
  have hlt :
      (∑ i : Fin 12, Polynomial.C (cofactorCoefficients i) *
        Polynomial.X ^ (i : ℕ)).natDegree <
      (Polynomial.C cofactorLeading * Polynomial.X ^ 12).natDegree := by
    rw [htop]
    exact lt_of_le_of_lt cofactor_tail_natDegree_le (by norm_num)
  exact (Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt).trans htop

theorem cofactorPolynomial_leadingCoeff :
    cofactorPolynomial.leadingCoeff = cofactorLeading := by
  have hlead : cofactorLeading ≠ 0 := by norm_num [cofactorLeading]
  have htop := Polynomial.natDegree_C_mul_X_pow 12 cofactorLeading hlead
  have hlt :
      (∑ i : Fin 12, Polynomial.C (cofactorCoefficients i) *
        Polynomial.X ^ (i : ℕ)).natDegree <
      (Polynomial.C cofactorLeading * Polynomial.X ^ 12).natDegree := by
    rw [htop]
    exact lt_of_le_of_lt cofactor_tail_natDegree_le (by norm_num)
  exact (Polynomial.leadingCoeff_add_of_degree_lt'
    (Polynomial.degree_lt_degree hlt)).trans
      (Polynomial.leadingCoeff_C_mul_X_pow _ _)

theorem criticalReal_factor (T : ℝ) :
    PrymDoubleConic.criticalReal T = (2*T-1) * cofactorValue T := by
  have h := congrArg (fun P : Polynomial ℤ => P.eval₂ (Int.castRingHom ℝ) T)
    criticalPolynomial_factor
  simpa [PrymDoubleConic.criticalReal_eval, cofactorPolynomial_eval₂] using h

def cofactorLower : ℝ := 5085276642893043 / 256
def cofactorUpper : ℝ := 131769647919104

theorem cofactorValue_half : cofactorValue ((1 : ℝ)/2) = cofactorLower := by
  norm_num [cofactorValue, cofactorLeading, cofactorCoefficients, cofactorLower,
    Fin.sum_univ_succ]

theorem cofactorValue_zero : cofactorValue (0 : ℝ) = cofactorUpper := by
  norm_num [cofactorValue, cofactorLeading, cofactorCoefficients, cofactorUpper,
    Fin.sum_univ_succ]

theorem cofactorLower_pos : 0 < cofactorLower := by norm_num [cofactorLower]
theorem cofactorUpper_pos : 0 < cofactorUpper := by norm_num [cofactorUpper]

/-- Coefficients before the binomial factor, after multiplying by `4096`. -/
def bernsteinCoefficients : Fin 13 → ℤ :=
  ![539728477876649984, 5477342118676529152, 24794758584023384064,
    67126429371656110080, 122791934392399818752, 161721484690559921152,
    158383742803770355392, 116469839464170357824, 63667044071708294448,
    25093983143746970752, 6726406088564424864, 1094485682164051008,
    81364426286288688]

def bernsteinTerm {K : Type*} [CommRing K] (T : K) (i : Fin 13) : K :=
  (2*T) ^ (i : ℕ) * (1-2*T) ^ (12-(i : ℕ))

theorem cofactor_bernstein_identity {K : Type*} [CommRing K] (T : K) :
    4096 * cofactorValue T =
      ∑ i : Fin 13, (bernsteinCoefficients i : K) * bernsteinTerm T i := by
  norm_num [cofactorValue, cofactorLeading, cofactorCoefficients,
    bernsteinCoefficients, bernsteinTerm, Fin.sum_univ_succ]
  ring

theorem bernstein_partition {K : Type*} [CommRing K] (T : K) :
    (∑ i : Fin 13, ((12 : ℕ).choose (i : ℕ) : K) * bernsteinTerm T i) = 1 := by
  calc
    (∑ i : Fin 13, ((12 : ℕ).choose (i : ℕ) : K) * bernsteinTerm T i) =
        ∑ i ∈ Finset.range 13, (2*T)^i * (1-2*T)^(12-i) * ((12 : ℕ).choose i : K) := by
      dsimp [bernsteinTerm]
      rw [Fin.sum_univ_eq_sum_range
        (fun i : ℕ => ((12 : ℕ).choose i : K) * ((2*T)^i * (1-2*T)^(12-i))) 13]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = (2*T+(1-2*T))^12 := (add_pow (2*T) (1-2*T) 12).symm
    _ = 1 := by ring

theorem bernstein_coefficient_lower (i : Fin 13) :
    4096 * cofactorLower * ((12 : ℕ).choose (i : ℕ) : ℝ) ≤
      (bernsteinCoefficients i : ℝ) := by
  fin_cases i <;> norm_num [cofactorLower, bernsteinCoefficients, Nat.choose]

theorem bernstein_coefficient_upper (i : Fin 13) :
    (bernsteinCoefficients i : ℝ) ≤
      4096 * cofactorUpper * ((12 : ℕ).choose (i : ℕ) : ℝ) := by
  fin_cases i <;> norm_num [cofactorUpper, bernsteinCoefficients, Nat.choose]

theorem bernsteinTerm_nonneg (T : ℝ) (h0 : 0 ≤ T) (hhalf : T ≤ 1/2)
    (i : Fin 13) : 0 ≤ bernsteinTerm T i := by
  exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)

/-- A uniform positive cofactor bound over the entire interval. No
continuity assumption or eventual nonvanishing premise is used. -/
theorem cofactorValue_bounds (T : ℝ) (h0 : 0 ≤ T) (hhalf : T ≤ 1/2) :
    cofactorLower ≤ cofactorValue T ∧ cofactorValue T ≤ cofactorUpper := by
  have hlo : 4096 * cofactorLower ≤ 4096 * cofactorValue T := by
    calc
      4096 * cofactorLower =
          (4096 * cofactorLower) *
            (∑ i : Fin 13, ((12 : ℕ).choose (i : ℕ) : ℝ) * bernsteinTerm T i) := by
        rw [bernstein_partition, mul_one]
      _ = ∑ i : Fin 13,
          (4096 * cofactorLower * ((12 : ℕ).choose (i : ℕ) : ℝ)) *
            bernsteinTerm T i := by simp only [Finset.mul_sum, mul_assoc]
      _ ≤ ∑ i : Fin 13, (bernsteinCoefficients i : ℝ) * bernsteinTerm T i := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_right (bernstein_coefficient_lower i)
          (bernsteinTerm_nonneg T h0 hhalf i)
      _ = 4096 * cofactorValue T := (cofactor_bernstein_identity T).symm
  have hhi : 4096 * cofactorValue T ≤ 4096 * cofactorUpper := by
    calc
      4096 * cofactorValue T =
          ∑ i : Fin 13, (bernsteinCoefficients i : ℝ) * bernsteinTerm T i :=
        cofactor_bernstein_identity T
      _ ≤ ∑ i : Fin 13,
          (4096 * cofactorUpper * ((12 : ℕ).choose (i : ℕ) : ℝ)) *
            bernsteinTerm T i := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_right (bernstein_coefficient_upper i)
          (bernsteinTerm_nonneg T h0 hhalf i)
      _ = (4096 * cofactorUpper) *
          (∑ i : Fin 13, ((12 : ℕ).choose (i : ℕ) : ℝ) * bernsteinTerm T i) := by
        simp only [Finset.mul_sum, mul_assoc]
      _ = 4096 * cofactorUpper := by rw [bernstein_partition, mul_one]
  constructor <;> linarith

theorem cofactorValue_pos (T : ℝ) (h0 : 0 ≤ T) (hhalf : T ≤ 1/2) :
    0 < cofactorValue T := cofactorLower_pos.trans_le (cofactorValue_bounds T h0 hhalf).1

/-- Degree-twenty-six homogeneous section coordinate of the actual boundary
polynomial. -/
def homogeneousBoundaryValue {K : Type*} [CommRing K] (u v : K) : K :=
  (PrymDoubleConic.leading : K) * u ^ 26 +
    ∑ i : Fin 13, (PrymDoubleConic.coefficients i : K) *
      u ^ (2*(i : ℕ)) * v ^ (26-2*(i : ℕ))

/-- Degree-twenty-four homogeneous coordinate of the proved cofactor. -/
def homogeneousCofactorValue {K : Type*} [CommRing K] (u v : K) : K :=
  (cofactorLeading : K) * u ^ 24 +
    ∑ i : Fin 12, (cofactorCoefficients i : K) *
      u ^ (2*(i : ℕ)) * v ^ (24-2*(i : ℕ))

def homogeneousBoundary (u v : ℤ) : ℤ := homogeneousBoundaryValue u v
def homogeneousCofactor (u v : ℤ) : ℤ := homogeneousCofactorValue u v

theorem homogeneousBoundaryValue_factor {K : Type*} [CommRing K] (u v : K) :
    homogeneousBoundaryValue u v = (2*u^2-v^2) * homogeneousCofactorValue u v := by
  norm_num [homogeneousBoundaryValue, PrymDoubleConic.leading, PrymDoubleConic.coefficients,
    homogeneousCofactorValue, cofactorLeading, cofactorCoefficients, Fin.sum_univ_succ]
  ring

theorem homogeneousBoundary_factor (u v : ℤ) :
    homogeneousBoundary u v = (2*u^2-v^2) * homogeneousCofactor u v :=
  homogeneousBoundaryValue_factor u v

/-- The coordinate is homogeneous of degree twenty-six under every ring
specialization. -/
theorem homogeneousBoundaryValue_scale {K : Type*} [CommRing K] (a u v : K) :
    homogeneousBoundaryValue (a*u) (a*v) = a^26 * homogeneousBoundaryValue u v := by
  norm_num [homogeneousBoundaryValue, PrymDoubleConic.leading,
    PrymDoubleConic.coefficients, Fin.sum_univ_succ]
  ring

theorem homogeneousCofactorValue_scale {K : Type*} [CommRing K] (a u v : K) :
    homogeneousCofactorValue (a*u) (a*v) = a^24 * homogeneousCofactorValue u v := by
  norm_num [homogeneousCofactorValue, cofactorLeading, cofactorCoefficients,
    Fin.sum_univ_succ]
  ring

theorem homogeneousCofactorValue_quotient {K : Type*} [Field K]
    (u v : K) (hv : v ≠ 0) :
    homogeneousCofactorValue u v = v^24 * cofactorValue ((u/v)^2) := by
  norm_num [homogeneousCofactorValue, cofactorValue, cofactorLeading,
    cofactorCoefficients, Fin.sum_univ_succ]
  field_simp [hv]

theorem homogeneousBoundaryValue_quotient (u v : ℝ) (hv : v ≠ 0) :
    homogeneousBoundaryValue u v = v^26 * PrymDoubleConic.criticalReal ((u/v)^2) := by
  norm_num [homogeneousBoundaryValue, PrymDoubleConic.criticalReal,
    PrymDoubleConic.leading, PrymDoubleConic.coefficients, Fin.sum_univ_succ]
  field_simp [hv]

theorem homogeneousCofactor_real (u v : ℤ) (hv : (v : ℝ) ≠ 0) :
    (homogeneousCofactor u v : ℝ) =
      (v : ℝ)^24 * cofactorValue (((u : ℝ)/(v : ℝ))^2) := by
  have hc : (homogeneousCofactor u v : ℝ) =
      homogeneousCofactorValue (u : ℝ) (v : ℝ) := by
    simp [homogeneousCofactor, homogeneousCofactorValue, Int.cast_sum,
      Int.cast_mul, Int.cast_pow]
  rw [hc, homogeneousCofactorValue_quotient _ _ hv]

theorem homogeneousBoundary_real (u v : ℤ) (hv : (v : ℝ) ≠ 0) :
    (homogeneousBoundary u v : ℝ) =
      (v : ℝ)^26 * PrymDoubleConic.criticalReal (((u : ℝ)/(v : ℝ))^2) := by
  have hc : (homogeneousBoundary u v : ℝ) =
      homogeneousBoundaryValue (u : ℝ) (v : ℝ) := by
    simp [homogeneousBoundary, homogeneousBoundaryValue, Int.cast_sum,
      Int.cast_mul, Int.cast_pow]
  rw [hc, homogeneousBoundaryValue_quotient _ _ hv]

end ArithCoh.Parshin.PrymDoubleConicPell
