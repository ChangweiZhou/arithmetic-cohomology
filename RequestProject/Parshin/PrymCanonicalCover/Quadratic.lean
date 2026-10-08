import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic

/-!
# Local quadratic cover algebra and its two involutions

For a commutative ring `R` and a local coefficient `w`, the actual algebra
`DoubleCover R w` has relation `z² = w` and free basis `1,z`. It is identified
with the polynomial quotient `R[X]/(X²-w)`, including both universal maps.

The algebra involution sends `z` to `-z`. The local module with a chosen
anti-invariant differential generator has the negative of this involution,
so its invariant coefficients are `z*a`, and their product is `w*a*b`.
This proves local algebra and a local coefficient module. It does not
construct a global curve, a dualizing sheaf, or geometric descent/gluing.

Eigenspace identifications use regularity of multiplication by two. A unit
two suffices over any ring; characteristic zero suffices when the ring has
no zero divisors. Characteristic zero alone on an arbitrary ring would not
exclude two-torsion and is deliberately not used for these statements.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.PrymCanonicalCover

abbrev DoubleCover (R : Type*) [CommRing R] (w : R) := QuadraticAlgebra R w 0

variable {R : Type*} [CommRing R]

def coverGenerator (w : R) : DoubleCover R w := QuadraticAlgebra.omega

def coverConstant (w r : R) : DoubleCover R w := algebraMap R (DoubleCover R w) r

@[simp] theorem coverConstant_re (w r : R) : (coverConstant w r).re = r := rfl
@[simp] theorem coverConstant_im (w r : R) : (coverConstant w r).im = 0 := rfl
@[simp] theorem coverGenerator_re (w : R) : (coverGenerator w).re = 0 := rfl
@[simp] theorem coverGenerator_im (w : R) : (coverGenerator w).im = 1 := rfl

theorem cover_algebraMap_injective (w : R) :
    Function.Injective (algebraMap R (DoubleCover R w)) :=
  QuadraticAlgebra.algebraMap_injective

theorem cover_multiplication_coefficients (w : R) (x y : DoubleCover R w) :
    (x * y).re = x.re * y.re + w * x.im * y.im ∧
    (x * y).im = x.re * y.im + x.im * y.re := by
  constructor
  · rfl
  · simp only [QuadraticAlgebra.im_mul, zero_mul, add_zero]

theorem coverGenerator_sq (w : R) :
    (coverGenerator w) ^ 2 = coverConstant w w := by
  ext <;> simp [coverGenerator, coverConstant, pow_two]

def coverCoefficientEquiv (w : R) : DoubleCover R w ≃ₗ[R] R × R where
  __ := QuadraticAlgebra.equivProd w 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coverCoefficientEquiv_apply (w : R) (x : DoubleCover R w) :
    coverCoefficientEquiv w x = (x.re, x.im) := rfl

@[simp] theorem coverCoefficientEquiv_symm_apply (w : R) (a b : R) :
    (coverCoefficientEquiv w).symm (a, b) = ⟨a, b⟩ := rfl

def coverBasis (w : R) : Module.Basis (Fin 2) R (DoubleCover R w) :=
  QuadraticAlgebra.basis w 0

theorem coverBasis_repr (w : R) (x : DoubleCover R w) :
    (coverBasis w).repr x = ![x.re, x.im] := rfl

theorem coverBasis_zero (w : R) : coverBasis w 0 = 1 := by
  apply (coverBasis w).repr.injective
  ext i
  fin_cases i <;> simp [coverBasis, QuadraticAlgebra.basis_repr_apply,
    QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

theorem coverBasis_one (w : R) : coverBasis w 1 = coverGenerator w := by
  apply (coverBasis w).repr.injective
  ext i
  fin_cases i <;> simp [coverBasis, QuadraticAlgebra.basis_repr_apply, coverGenerator]

theorem cover_module_free (w : R) : Module.Free R (DoubleCover R w) := inferInstance
theorem cover_module_finite (w : R) : Module.Finite R (DoubleCover R w) := inferInstance

theorem cover_finrank_two [StrongRankCondition R] (w : R) :
    Module.finrank R (DoubleCover R w) = 2 := QuadraticAlgebra.finrank_eq_two w 0

theorem cover_coefficients_decomposition (w : R) (x : DoubleCover R w) :
    x = coverConstant w x.re + x.im • coverGenerator w := by
  ext <;> simp [coverConstant, coverGenerator]

/-- The actual algebra deck involution, given directly on coefficients. -/
def coverInvolution (w : R) : DoubleCover R w ≃ₐ[R] DoubleCover R w where
  toFun x := ⟨x.re, -x.im⟩
  invFun x := ⟨x.re, -x.im⟩
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_add' x y := by ext <;> simp [add_comm]
  map_mul' x y := by ext <;> simp <;> ring
  commutes' r := by ext <;> simp

@[simp] theorem coverInvolution_re (w : R) (x : DoubleCover R w) :
    (coverInvolution w x).re = x.re := rfl
@[simp] theorem coverInvolution_im (w : R) (x : DoubleCover R w) :
    (coverInvolution w x).im = -x.im := rfl

theorem coverInvolution_eq_star (w : R) (x : DoubleCover R w) :
    coverInvolution w x = star x := by ext <;> simp

theorem coverInvolution_involutive (w : R) : Function.Involutive (coverInvolution w) := by
  intro x
  ext <;> simp

@[simp] theorem coverInvolution_generator (w : R) :
    coverInvolution w (coverGenerator w) = -coverGenerator w := by
  ext <;> simp

@[simp] theorem coverInvolution_constant (w r : R) :
    coverInvolution w (coverConstant w r) = coverConstant w r := by
  ext <;> simp

def TwoRegular (R : Type*) [CommRing R] : Prop :=
  ∀ a : R, (2 : R) * a = 0 → a = 0

theorem twoRegular_of_isUnit (hTwo : IsUnit (2 : R)) : TwoRegular R := by
  intro a ha
  exact hTwo.mul_left_cancel (by simpa using ha)

theorem twoRegular_of_charZero [NoZeroDivisors R] [CharZero R] : TwoRegular R := by
  intro a ha
  exact (mul_eq_zero.mp ha).resolve_left (by norm_num)

theorem cover_fixed_iff_im_zero (w : R) (hTwo : TwoRegular R) (x : DoubleCover R w) :
    coverInvolution w x = x ↔ x.im = 0 := by
  constructor
  · intro hx
    have hi : -x.im = x.im := congrArg QuadraticAlgebra.im hx
    apply hTwo x.im
    rw [two_mul]
    exact neg_eq_iff_add_eq_zero.mp hi
  · intro hi
    ext <;> simp [hi]

theorem cover_anti_iff_re_zero (w : R) (hTwo : TwoRegular R) (x : DoubleCover R w) :
    coverInvolution w x = -x ↔ x.re = 0 := by
  constructor
  · intro hx
    have hr : x.re = -x.re := congrArg QuadraticAlgebra.re hx
    apply hTwo x.re
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp hr
  · intro hr
    ext <;> simp [hr]

theorem cover_fixed_iff_constant (w : R) (hTwo : TwoRegular R) (x : DoubleCover R w) :
    coverInvolution w x = x ↔ ∃ a : R, x = coverConstant w a := by
  rw [cover_fixed_iff_im_zero w hTwo]
  constructor
  · intro hx
    exact ⟨x.re, by ext <;> simp [hx]⟩
  · rintro ⟨a, rfl⟩
    rfl

/-- Coefficients of local differentials in an anti-invariant chosen frame.
No global sheaf is constructed by this local module abbreviation. -/
abbrev LocalDifferentialModule (R : Type*) [CommRing R] (w : R) := DoubleCover R w

def differentialInvolution (w : R) :
    LocalDifferentialModule R w ≃ₗ[R] LocalDifferentialModule R w where
  toFun x := ⟨-x.re, x.im⟩
  invFun x := ⟨-x.re, x.im⟩
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_add' x y := by ext <;> simp [add_comm]
  map_smul' r x := by ext <;> simp

@[simp] theorem differentialInvolution_re (w : R) (x : LocalDifferentialModule R w) :
    (differentialInvolution w x).re = -x.re := rfl
@[simp] theorem differentialInvolution_im (w : R) (x : LocalDifferentialModule R w) :
    (differentialInvolution w x).im = x.im := rfl

theorem differentialInvolution_eq_negative_deck (w : R) (x : LocalDifferentialModule R w) :
    differentialInvolution w x = -(coverInvolution w x) := by ext <;> simp

theorem differentialInvolution_involutive (w : R) :
    Function.Involutive (differentialInvolution w) := by
  intro x
  ext <;> simp

def invariantDifferentialCoefficient (w a : R) : LocalDifferentialModule R w := ⟨0, a⟩

theorem invariantDifferentialCoefficient_eq_generator_mul (w a : R) :
    invariantDifferentialCoefficient w a = coverGenerator w * coverConstant w a := by
  ext <;> simp [invariantDifferentialCoefficient, coverGenerator, coverConstant]

theorem invariantDifferentialCoefficient_injective (w : R) :
    Function.Injective (invariantDifferentialCoefficient w) := by
  intro a b h
  exact congrArg QuadraticAlgebra.im h

@[simp] theorem invariantDifferentialCoefficient_fixed (w a : R) :
    differentialInvolution w (invariantDifferentialCoefficient w a) =
      invariantDifferentialCoefficient w a := by
  ext <;> simp [invariantDifferentialCoefficient]

theorem differential_fixed_iff_re_zero (w : R) (hTwo : TwoRegular R)
    (x : LocalDifferentialModule R w) :
    differentialInvolution w x = x ↔ x.re = 0 := by
  constructor
  · intro hx
    have hr : -x.re = x.re := congrArg QuadraticAlgebra.re hx
    apply hTwo x.re
    rw [two_mul]
    exact neg_eq_iff_add_eq_zero.mp hr
  · intro hr
    ext <;> simp [hr]

theorem differential_fixed_iff_generator_multiple (w : R) (hTwo : TwoRegular R)
    (x : LocalDifferentialModule R w) :
    differentialInvolution w x = x ↔
      ∃ a : R, x = coverGenerator w * coverConstant w a := by
  rw [differential_fixed_iff_re_zero w hTwo]
  constructor
  · intro hr
    refine ⟨x.im, ?_⟩
    ext <;> simp [hr, coverGenerator, coverConstant]
  · rintro ⟨a, rfl⟩
    simp [coverGenerator, coverConstant]

/-- Multiplication of invariant differential coefficients has the actual
branch coefficient `w`, including at `w = 0`. No division by `w` occurs. -/
theorem invariantDifferentialCoefficient_product (w a b : R) :
    invariantDifferentialCoefficient w a * invariantDifferentialCoefficient w b =
      coverConstant w (w * (a * b)) := by
  ext <;> simp [invariantDifferentialCoefficient, coverConstant] <;> ring

theorem invariant_differential_product (w : R) (hTwo : TwoRegular R)
    (x y : LocalDifferentialModule R w)
    (hx : differentialInvolution w x = x) (hy : differentialInvolution w y = y) :
    x * y = coverConstant w (w * (x.im * y.im)) := by
  have hxr := (differential_fixed_iff_re_zero w hTwo x).mp hx
  have hyr := (differential_fixed_iff_re_zero w hTwo y).mp hy
  ext <;> simp [hxr, hyr, coverConstant] <;> ring

def quadraticRelation (w : R) : Polynomial R := Polynomial.X ^ 2 - Polynomial.C w

theorem coverGenerator_aeval_relation (w : R) :
    Polynomial.aeval (coverGenerator w) (quadraticRelation w) = 0 := by
  simp [quadraticRelation, coverGenerator_sq, coverConstant]

theorem adjoinRoot_generator_sq (w : R) :
    (AdjoinRoot.root (quadraticRelation w)) ^ 2 =
      algebraMap R (AdjoinRoot (quadraticRelation w)) w := by
  have h := AdjoinRoot.eval₂_root (quadraticRelation w)
  have h' : (AdjoinRoot.root (quadraticRelation w)) ^ 2 -
      algebraMap R (AdjoinRoot (quadraticRelation w)) w = 0 := by
    simpa [quadraticRelation, AdjoinRoot.algebraMap_eq] using h
  exact sub_eq_zero.mp h'

def quotientToDoubleCover (w : R) : AdjoinRoot (quadraticRelation w) →ₐ[R] DoubleCover R w :=
  AdjoinRoot.liftAlgHom (quadraticRelation w) (Algebra.ofId R (DoubleCover R w))
    (coverGenerator w) (coverGenerator_aeval_relation w)

@[simp] theorem quotientToDoubleCover_root (w : R) :
    quotientToDoubleCover w (AdjoinRoot.root (quadraticRelation w)) = coverGenerator w := by
  simp [quotientToDoubleCover]

def doubleCoverToQuotient (w : R) : DoubleCover R w →ₐ[R] AdjoinRoot (quadraticRelation w) :=
  QuadraticAlgebra.lift ⟨AdjoinRoot.root (quadraticRelation w), by
    rw [← pow_two, adjoinRoot_generator_sq]
    simp only [zero_smul, add_zero]
    change algebraMap R (AdjoinRoot (quadraticRelation w)) w = w • 1
    exact Algebra.algebraMap_eq_smul_one w⟩

@[simp] theorem doubleCoverToQuotient_generator (w : R) :
    doubleCoverToQuotient w (coverGenerator w) = AdjoinRoot.root (quadraticRelation w) := by
  simp [doubleCoverToQuotient, QuadraticAlgebra.lift, coverGenerator]

theorem quotient_cover_composition (w : R) :
    (doubleCoverToQuotient w).comp (quotientToDoubleCover w) =
      AlgHom.id R (AdjoinRoot (quadraticRelation w)) := by
  apply AdjoinRoot.algHom_ext
  simp

theorem cover_quotient_composition (w : R) :
    (quotientToDoubleCover w).comp (doubleCoverToQuotient w) =
      AlgHom.id R (DoubleCover R w) := by
  apply QuadraticAlgebra.algHom_ext
  change quotientToDoubleCover w (doubleCoverToQuotient w (coverGenerator w)) = coverGenerator w
  simp

/-- The concrete coefficient algebra is the actual polynomial quotient
`R[X]/(X²-w)`, without a field, irreducibility, or étaleness hypothesis. -/
def doubleCoverEquivAdjoinRoot (w : R) :
    DoubleCover R w ≃ₐ[R] AdjoinRoot (quadraticRelation w) :=
  AlgEquiv.ofAlgHom (doubleCoverToQuotient w) (quotientToDoubleCover w)
    (quotient_cover_composition w) (cover_quotient_composition w)

@[simp] theorem doubleCoverEquivAdjoinRoot_generator (w : R) :
    doubleCoverEquivAdjoinRoot w (coverGenerator w) = AdjoinRoot.root (quadraticRelation w) :=
  doubleCoverToQuotient_generator w

end ArithCoh.Parshin.PrymCanonicalCover
