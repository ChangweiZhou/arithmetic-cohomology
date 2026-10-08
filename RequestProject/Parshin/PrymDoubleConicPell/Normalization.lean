import RequestProject.Parshin.PrymDoubleConic.PolynomialCertificates
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.QuadraticDiscriminant

/-!
The actual affine nodal member has an irreducible quadratic presentation
after the substitution `x = z - 1`, `y = m*z`. Its discriminant is a
separable sextic, and its simple root at zero proves nonsquareness in the
rational-function field over every characteristic-zero coefficient field.

The chart identities below are scalar identities with their denominator
conditions explicit. They do not assert projective normalization, genus,
semistable realization, or any plumbing or Hodge metric identification.
-/

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section

namespace ArithCoh.Parshin.PrymDoubleConicPell.Normalization

open Polynomial

/-- A simple polynomial root obstructs a square even in the fraction field.
The square root must be a polynomial because the polynomial ring is
integrally closed; its derivative then vanishes at every zero. -/
theorem not_isSquare_ratFunc_of_simple_root {K : Type*} [Field K]
    (D : K[X]) (a : K) (hD : D.eval a = 0)
    (hD' : D.derivative.eval a ≠ 0) :
    ¬ IsSquare (algebraMap K[X] (RatFunc K) D) := by
  rintro ⟨r, hr⟩
  have hint : IsIntegral K[X] (r ^ 2) := by
    rw [pow_two, ← hr]
    exact isIntegral_algebraMap
  obtain ⟨q, hq⟩ :=
    IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
      (R := K[X]) (K := RatFunc K) (n := 2) (by decide) hint
  have hDq : D = q ^ 2 := (RatFunc.algebraMap_injective K) <| by
    calc
      algebraMap K[X] (RatFunc K) D = r ^ 2 := by simpa only [pow_two] using hr
      _ = algebraMap K[X] (RatFunc K) (q ^ 2) := by rw [map_pow, hq]
  have hqa : q.eval a = 0 := by
    apply eq_zero_of_pow_eq_zero (n := 2)
    simpa only [hDq, eval_pow] using hD
  apply hD'
  simp [hDq, derivative_sq, hqa]

/-- A nonsquare discriminant makes a genuine quadratic irreducible.
This direction does not require dividing by two. -/
theorem irreducible_quadratic_of_not_isSquare_discrim
    {F : Type*} [Field F] (a b c : F) (ha : a ≠ 0)
    (hD : ¬ IsSquare (discrim a b c)) :
    Irreducible (C a * X ^ 2 + C b * X + C c) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [Polynomial.natDegree_quadratic ha]
    norm_num
  · intro x hx
    apply hD
    refine ⟨2 * a * x + b, ?_⟩
    have hroot : a * (x * x) + b * x + c = 0 := by
      simpa [Polynomial.IsRoot, pow_two] using hx
    simpa only [pow_two] using discrim_eq_sq_of_quadratic_eq_zero hroot

section Coefficients

variable {K : Type} [CommRing K]

def A2 : K[X] := 4 * X ^ 2 - 5 * X - 4
def A3 : K[X] := -X ^ 3 - 4 * X ^ 2 + 3 * X + 4
def A4 : K[X] := X ^ 4 - X - 1

def discD : K[X] :=
  -15 * X ^ 6 + 28 * X ^ 5 + 26 * X ^ 4 -
    16 * X ^ 3 - 27 * X ^ 2 - 12 * X

theorem discD_eq_discrim : discD (K := K) = discrim A4 A3 A2 := by
  dsimp [discD, discrim, A2, A3, A4]
  ring

theorem discD_factor : discD (K := K) =
    -X * (15 * X ^ 5 - 28 * X ^ 4 - 26 * X ^ 3 +
      16 * X ^ 2 + 27 * X + 12) := by
  dsimp [discD]
  ring

@[simp] theorem discD_eval_zero : (discD (K := K)).eval 0 = 0 := by
  simp [discD]

theorem discD_derivative : (discD (K := K)).derivative =
    -90 * X ^ 5 + 140 * X ^ 4 + 104 * X ^ 3 -
      48 * X ^ 2 - 54 * X - 12 := by
  simp [discD, derivative_pow, derivative_mul]
  simp only [Polynomial.C_ofNat]
  ring

@[simp] theorem discD_derivative_eval_zero :
    (discD (K := K)).derivative.eval 0 = -12 := by
  rw [discD_derivative]
  simp

def bezoutU : K[X] :=
  7465337910 * X ^ 4 - 11101479640 * X ^ 3 - 8357587546 * X ^ 2 +
    305978840 * X + 7582929788

def bezoutV : K[X] :=
  -1244222985 * X ^ 5 + 2237338202 * X ^ 4 + 2138325853 * X ^ 3 -
    610161282 * X ^ 2 - 2773946090 * X - 1068663044

/-- Exact integral polynomial certificate, rather than a supplied
squarefreeness assumption. -/
theorem discD_bezout :
    bezoutU (K := K) * discD + bezoutV * discD.derivative = 12823956528 := by
  rw [discD_derivative]
  dsimp [bezoutU, bezoutV, discD]
  ring

def primitiveU : K[X] := -73 * X ^ 2 - 272 * X + 251
def primitiveV : K[X] := 445 - 292 * X

theorem coefficients_bezout :
    primitiveU (K := K) * A2 + primitiveV * A3 = 776 := by
  dsimp [primitiveU, primitiveV, A2, A3]
  ring

/-- The variable of this polynomial is `z`; its coefficients are
polynomials in the slope variable `m`. -/
def quadraticPolynomial : (K[X])[X] := C A4 * X ^ 2 + C A3 * X + C A2

end Coefficients

section Field

variable {K : Type} [Field K] [CharZero K]

/-- The previously verified critical-value injectivity identifies the
unique affine Jacobian zero on the actual central pencil member. -/
theorem central_affine_singular_iff (x y : K) :
    (PrymDoubleConic.Certificates.affinePencil ((1 : K) / 2) x y = 0 ∧
      PrymDoubleConic.Certificates.affineGradientX ((1 : K) / 2) x y = 0 ∧
      PrymDoubleConic.Certificates.affineGradientY ((1 : K) / 2) x y = 0) ↔
      x = -1 ∧ y = 0 := by
  rw [PrymDoubleConic.Certificates.affine_singular_iff (by norm_num : (1 : K) / 2 ≠ 0)]
  constructor
  · rintro ⟨hA, hC, hT⟩
    exact PrymDoubleConic.Certificates.critical_values_injective hA hC
      PrymDoubleConic.Certificates.half_critical_point.1
      PrymDoubleConic.Certificates.half_critical_point.2.1
      (hT.symm.trans PrymDoubleConic.Certificates.half_critical_point.2.2.symm)
  · rintro ⟨rfl, rfl⟩
    exact ⟨PrymDoubleConic.Certificates.half_critical_point.1,
      PrymDoubleConic.Certificates.half_critical_point.2.1,
      PrymDoubleConic.Certificates.half_critical_point.2.2.symm⟩

theorem central_hessian_value :
    PrymDoubleConic.Certificates.affineHessianDet ((1 : K) / 2) (-1) 0 = -89 / 4 := by
  norm_num [PrymDoubleConic.Certificates.affineHessianDet,
    PrymDoubleConic.Certificates.q, PrymDoubleConic.Certificates.fXX,
    PrymDoubleConic.Certificates.fXY, PrymDoubleConic.Certificates.fYY]

theorem central_hessian_nonzero :
    PrymDoubleConic.Certificates.affineHessianDet ((1 : K) / 2) (-1) 0 ≠ 0 := by
  rw [central_hessian_value]
  norm_num

theorem central_f_value : PrymDoubleConic.Certificates.f (-1 : K) 0 = 2 := by
  norm_num [PrymDoubleConic.Certificates.f]

theorem central_parameter_equation (T : K) :
    PrymDoubleConic.Certificates.affinePencil T (-1) 0 = 1 - 2 * T := by
  dsimp [PrymDoubleConic.Certificates.affinePencil,
    PrymDoubleConic.Certificates.q, PrymDoubleConic.Certificates.f]
  ring

/-- The coefficient of the family parameter at the actual Jacobian zero
is nonzero; this is the explicit scalar transversality certificate. -/
theorem central_parameter_coefficient : -PrymDoubleConic.Certificates.f (-1 : K) 0 ≠ 0 := by
  rw [central_f_value]
  norm_num

theorem discD_simple_zero : (discD (K := K)).eval 0 = 0 ∧
    (discD (K := K)).derivative.eval 0 ≠ 0 := by
  constructor
  · exact discD_eval_zero
  · rw [discD_derivative_eval_zero]
    norm_num

theorem discD_not_isSquare_ratFunc :
    ¬ IsSquare (algebraMap K[X] (RatFunc K) (discD (K := K))) :=
  not_isSquare_ratFunc_of_simple_root discD 0
    discD_simple_zero.1 discD_simple_zero.2

theorem discD_separable : (discD (K := K)).Separable := by
  rw [Polynomial.separable_def]
  refine ⟨C (1 / 12823956528 : K) * bezoutU,
    C (1 / 12823956528 : K) * bezoutV, ?_⟩
  calc
    (C (1 / 12823956528 : K) * bezoutU) * discD +
        (C (1 / 12823956528 : K) * bezoutV) * discD.derivative =
      C (1 / 12823956528 : K) * (bezoutU * discD + bezoutV * discD.derivative) := by
        ring
    _ = 1 := by
      rw [discD_bezout, ← Polynomial.C_ofNat 12823956528, ← Polynomial.C_mul]
      norm_num

theorem discD_squarefree : Squarefree (discD (K := K)) := discD_separable.squarefree

theorem discD_natDegree : (discD (K := K)).natDegree = 6 := by
  unfold discD
  compute_degree!

theorem discD_rootSet_card [IsAlgClosed K] :
    Fintype.card ((discD (K := K)).rootSet K) = 6 := by
  classical
  exact (Polynomial.card_rootSet_eq_natDegree discD_separable
    (IsAlgClosed.splits _)).trans discD_natDegree

/-- The integral certificate excludes a simultaneous zero over every
characteristic-zero coefficient field. -/
theorem discD_no_common_zero (m : K) :
    discD.eval m ≠ 0 ∨ discD.derivative.eval m ≠ 0 := by
  by_contra! hh
  have he := congrArg (Polynomial.eval m) (discD_bezout (K := K))
  norm_num [hh.1, hh.2] at he

theorem A4_ne_zero : A4 (K := K) ≠ 0 := by
  intro h
  have he := congrArg (Polynomial.eval 0) h
  norm_num [A4] at he

def rationalQuadratic : (RatFunc K)[X] :=
  C (algebraMap K[X] (RatFunc K) A4) * X ^ 2 +
    C (algebraMap K[X] (RatFunc K) A3) * X +
    C (algebraMap K[X] (RatFunc K) A2)

theorem rationalQuadratic_irreducible :
    Irreducible (rationalQuadratic (K := K)) := by
  apply irreducible_quadratic_of_not_isSquare_discrim
  · exact RatFunc.algebraMap_ne_zero A4_ne_zero
  · have hd :
        discrim (algebraMap K[X] (RatFunc K) A4)
          (algebraMap K[X] (RatFunc K) A3)
          (algebraMap K[X] (RatFunc K) A2) =
        algebraMap K[X] (RatFunc K) discD := by
      rw [discD_eq_discrim]
      simp only [discrim, map_sub, map_pow, map_mul, map_ofNat]
    rw [hd]
    exact discD_not_isSquare_ratFunc

theorem quadraticPolynomial_primitive : (quadraticPolynomial (K := K)).IsPrimitive := by
  intro r hr
  have hcoeff := (Polynomial.C_dvd_iff_dvd_coeff r quadraticPolynomial).mp hr
  have hA2 : r ∣ A2 (K := K) := by
    simpa [quadraticPolynomial] using hcoeff 0
  have hA3 : r ∣ A3 (K := K) := by
    simpa [quadraticPolynomial] using hcoeff 1
  have h776 : r ∣ (776 : K[X]) := by
    rw [← coefficients_bezout]
    exact dvd_add (dvd_mul_of_dvd_right hA2 _) (dvd_mul_of_dvd_right hA3 _)
  have hu : IsUnit (776 : K[X]) := by
    simpa only [map_natCast] using
      (isUnit_iff_ne_zero.mpr (by norm_num : (776 : K) ≠ 0)).map
        (Polynomial.C : K →+* K[X])
  exact isUnit_of_dvd_unit h776 hu

theorem quadraticPolynomial_irreducible :
    Irreducible (quadraticPolynomial (K := K)) := by
  apply quadraticPolynomial_primitive.irreducible_of_irreducible_map_of_injective
    (RatFunc.algebraMap_injective K)
  simpa [quadraticPolynomial, rationalQuadratic] using rationalQuadratic_irreducible (K := K)

def quadratic (m z : K) : K := A4.eval m * z ^ 2 + A3.eval m * z + A2.eval m
def normalizationCoordinate (m z : K) : K := 2 * A4.eval m * z + A3.eval m
def inverseCoordinate (m h : K) : K := (h - A3.eval m) / (2 * A4.eval m)

def slopeDerivative (m z : K) : K :=
  A4.derivative.eval m * z ^ 2 + A3.derivative.eval m * z + A2.derivative.eval m

def nodalGradientX (x y : K) : K :=
  4 * PrymDoubleConic.Certificates.q x y - PrymDoubleConic.Certificates.fX x y

def nodalGradientY (x y : K) : K :=
  -8 * y * PrymDoubleConic.Certificates.q x y - PrymDoubleConic.Certificates.fY x y

omit [CharZero K] in
/-- Exact chain-rule numerators for the actual affine nodal equation.
These identities prepare a residue-frame comparison without assuming
the corresponding analytic or differential-form identification. -/
theorem blowup_gradient_y (m z : K) :
    nodalGradientY (z - 1) (m * z) = z * slopeDerivative m z := by
  simp [nodalGradientY, slopeDerivative, A2, A3, A4,
    PrymDoubleConic.Certificates.q, PrymDoubleConic.Certificates.fY,
    derivative_pow, derivative_mul]
  ring

omit [CharZero K] in
theorem blowup_gradient_x (m z : K) :
    nodalGradientX (z - 1) (m * z) + m * nodalGradientY (z - 1) (m * z) =
      2 * z * quadratic m z + z ^ 2 * normalizationCoordinate m z := by
  simp [nodalGradientX, nodalGradientY, quadratic, normalizationCoordinate, A2, A3, A4,
    PrymDoubleConic.Certificates.q, PrymDoubleConic.Certificates.fX,
    PrymDoubleConic.Certificates.fY]
  ring

omit [CharZero K] in
theorem node_slope_discriminant (m : K) :
    (A2.derivative.eval m) ^ 2 - 89 = 16 * A2.eval m := by
  simp [A2, derivative_pow, derivative_mul]
  ring

theorem node_slope_derivative_nonzero (m : K) (hm : A2.eval m = 0) :
    A2.derivative.eval m ≠ 0 := by
  intro hd
  have he := node_slope_discriminant m
  rw [hm, hd] at he
  norm_num at he

/-- Actual scalar Jacobian test for the affine equation `h^2 = D(m)`.
This assertion does not package an unproved scheme smoothness theorem. -/
theorem hyperelliptic_gradient_nonzero (m h : K) (hh : h ^ 2 = discD.eval m) :
    discD.derivative.eval m ≠ 0 ∨ (2 * h) ≠ 0 := by
  by_cases hd : discD.derivative.eval m = 0
  · right
    intro htwo
    have hzero : h = 0 := (mul_eq_zero.mp htwo).resolve_left (by norm_num)
    have hD : discD.eval m = 0 := by rw [← hh, hzero]; simp
    rcases discD_no_common_zero m with hD' | hd'
    · exact hD' hD
    · exact hd' hd
  · exact Or.inl hd

omit [CharZero K] in
/-- Actual substitution in the previously verified affine pencil. -/
theorem nodal_substitution (m z : K) :
    2 * PrymDoubleConic.Certificates.q (z - 1) (m * z) ^ 2 -
      PrymDoubleConic.Certificates.f (z - 1) (m * z) = z ^ 2 * quadratic m z := by
  simp [quadratic, A2, A3, A4,
    PrymDoubleConic.Certificates.q, PrymDoubleConic.Certificates.f]
  ring

omit [CharZero K] in
theorem discriminant_completion (m z : K) :
    normalizationCoordinate m z ^ 2 - discD.eval m = 4 * A4.eval m * quadratic m z := by
  rw [discD_eq_discrim]
  simp [normalizationCoordinate, quadratic, discrim]
  ring

theorem quadratic_relation_iff (m z : K) (ha : A4.eval m ≠ 0) :
    quadratic m z = 0 ↔ normalizationCoordinate m z ^ 2 = discD.eval m := by
  have h := discriminant_completion m z
  constructor
  · intro hq
    rw [hq, mul_zero] at h
    exact sub_eq_zero.mp h
  · intro hd
    rw [hd, sub_self] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero (by norm_num) ha)

theorem coordinate_inverse (m h : K) (ha : A4.eval m ≠ 0) :
    normalizationCoordinate m (inverseCoordinate m h) = h := by
  dsimp [normalizationCoordinate, inverseCoordinate]
  field_simp [ha]
  <;> ring

theorem inverse_coordinate (m z : K) (ha : A4.eval m ≠ 0) :
    inverseCoordinate m (normalizationCoordinate m z) = z := by
  dsimp [normalizationCoordinate, inverseCoordinate]
  field_simp [ha]
  <;> ring

theorem inverse_preserves_relation (m h : K) (ha : A4.eval m ≠ 0)
    (hh : h ^ 2 = discD.eval m) : quadratic m (inverseCoordinate m h) = 0 := by
  apply (quadratic_relation_iff m _ ha).mpr
  rw [coordinate_inverse m h ha]
  exact hh

omit [CharZero K] in
/-- Inverse of the blow-up substitution on its stated affine chart. -/
theorem blowup_inverse (x y : K) (hx : x + 1 ≠ 0) :
    (x + 1) - 1 = x ∧ (y / (x + 1)) * (x + 1) = y := by
  constructor
  · ring
  · exact div_mul_cancel₀ y hx

omit [CharZero K] in
theorem blowup_slope_inverse (m z : K) (hz : z ≠ 0) :
    (m * z) / ((z - 1) + 1) = m := by
  have he : (z - 1) + 1 = z := by ring
  rw [he]
  exact mul_div_cancel_right₀ m hz

end Field

end ArithCoh.Parshin.PrymDoubleConicPell.Normalization
