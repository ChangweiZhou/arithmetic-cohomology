module

public import RequestProject.Mumford.PlaneDiagonalCartier

/-!
# Actual difference coordinates on a plane-curve self-product

Both maps identifying `A tensor_R A` with the translated plane equation
quotient are constructed by polynomial evaluation and the actual quotient
maps. Their inverse laws identify the diagonal multiplication with evaluation
at the origin of the difference variables.
-/

@[expose] public section
noncomputable section

open Polynomial
open scoped TensorProduct

namespace ArithCoh.Mumford.PlaneDiagonalCoordinates

open PlaneSmoothResidue PlaneDiagonalCartier

variable (R : Type*) [CommRing R] (F : Ambient R)

abbrev ProductRing := PlaneRing R F ⊗[R] PlaneRing R F
abbrev DifferenceRing := DifferenceQuotient (PlaneRing R F) (translatedEquation R F)

local instance : Module (PlaneRing R F) (PlaneRing R F) := Semiring.toModule
local instance : DistribMulAction (PlaneRing R F) (PlaneRing R F) :=
  (Semiring.toModule : Module (PlaneRing R F) (PlaneRing R F)).toDistribMulAction
local instance : MulAction (PlaneRing R F) (PlaneRing R F) := Monoid.toMulAction _

def tensorDifference (i : Fin 2) : ProductRing R F :=
  1 ⊗ₜ[R] coordinate R F i - coordinate R F i ⊗ₜ[R] 1

def polynomialToProduct : DifferencePolynomial (PlaneRing R F) →ₐ[PlaneRing R F] ProductRing R F :=
  { toRingHom := Polynomial.eval₂RingHom
      (Polynomial.eval₂RingHom Algebra.TensorProduct.includeLeftRingHom (tensorDifference R F 0))
      (tensorDifference R F 1)
    commutes' a := by
      change (Polynomial.eval₂RingHom
        (Polynomial.eval₂RingHom Algebra.TensorProduct.includeLeftRingHom (tensorDifference R F 0))
        (tensorDifference R F 1)) (C (C a)) = a ⊗ₜ[R] 1
      simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        Algebra.TensorProduct.includeLeftRingHom_apply] }

@[simp] theorem polynomialToProduct_CC (a : PlaneRing R F) :
    polynomialToProduct R F (C (C a)) = a ⊗ₜ[R] 1 := by
  simp only [polynomialToProduct, AlgHom.coe_mk, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_C, Algebra.TensorProduct.includeLeftRingHom_apply]

@[simp] theorem polynomialToProduct_CX :
    polynomialToProduct R F (C X) = tensorDifference R F 0 := by
  simp only [polynomialToProduct, AlgHom.coe_mk, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_C, Polynomial.eval₂_X]

@[simp] theorem polynomialToProduct_X :
    polynomialToProduct R F X = tensorDifference R F 1 := by
  simp only [polynomialToProduct, AlgHom.coe_mk, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

theorem polynomialToProduct_translation (p : Ambient R) :
    polynomialToProduct R F (translation R F p) = 1 ⊗ₜ[R] Ideal.Quotient.mk _ p := by
  have h : ((polynomialToProduct R F).restrictScalars R).comp (translation R F) =
      (Algebra.TensorProduct.includeRight : PlaneRing R F →ₐ[R] ProductRing R F).comp
        (Ideal.Quotient.mkₐ R (Ideal.span {F})) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change polynomialToProduct R F (translation R F (MvPolynomial.X 0)) = 1 ⊗ₜ[R] coordinate R F 0
      simp only [translation, MvPolynomial.aeval_X, Matrix.cons_val_zero,
        map_add, polynomialToProduct_CX, polynomialToProduct_CC, tensorDifference]
      abel
    · change polynomialToProduct R F (translation R F (MvPolynomial.X 1)) = 1 ⊗ₜ[R] coordinate R F 1
      simp only [translation, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero,
        map_add, polynomialToProduct_X, polynomialToProduct_CC, tensorDifference]
      abel
  exact AlgHom.congr_fun h p

theorem polynomialToProduct_equation :
    polynomialToProduct R F (translatedEquation R F) = 0 := by
  rw [translatedEquation, polynomialToProduct_translation]
  have h : Ideal.Quotient.mk (Ideal.span {F}) F = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton F))
  rw [h, TensorProduct.tmul_zero]

def differenceToProduct : DifferenceRing R F →ₐ[PlaneRing R F] ProductRing R F :=
  Ideal.Quotient.liftₐ (Ideal.span {translatedEquation R F}) (polynomialToProduct R F) (by
    intro p hp
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hp
    rw [map_mul, polynomialToProduct_equation, zero_mul])

@[simp] theorem differenceToProduct_mk (p : DifferencePolynomial (PlaneRing R F)) :
    differenceToProduct R F (Ideal.Quotient.mk _ p) = polynomialToProduct R F p := rfl

def rightAmbient : Ambient R →ₐ[R] DifferenceRing R F :=
  ((Ideal.Quotient.mkₐ (PlaneRing R F) (Ideal.span {translatedEquation R F})).restrictScalars R).comp
    (translation R F)

theorem rightAmbient_equation : rightAmbient R F F = 0 := by
  change Ideal.Quotient.mk (Ideal.span {translatedEquation R F}) (translatedEquation R F) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

def rightPlane : PlaneRing R F →ₐ[R] DifferenceRing R F :=
  Ideal.Quotient.liftₐ (Ideal.span {F}) (rightAmbient R F) (by
    intro p hp
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hp
    rw [map_mul, rightAmbient_equation]
    exact zero_mul (rightAmbient R F a))

def productToDifference : ProductRing R F →ₐ[PlaneRing R F] DifferenceRing R F :=
  Algebra.TensorProduct.lift (Algebra.ofId (PlaneRing R F) (DifferenceRing R F))
    (rightPlane R F) (by
      intro a b
      exact (Commute.all (algebraMap (PlaneRing R F) (DifferenceRing R F) a)
        (rightPlane R F b)))

@[simp] theorem productToDifference_left (a : PlaneRing R F) :
    productToDifference R F (a ⊗ₜ[R] 1) = algebraMap (PlaneRing R F) (DifferenceRing R F) a := by
  change algebraMap (PlaneRing R F) (DifferenceRing R F) a * rightPlane R F 1 = _
  rw [map_one]
  exact mul_one (algebraMap (PlaneRing R F) (DifferenceRing R F) a)

@[simp] theorem productToDifference_right (b : PlaneRing R F) :
    productToDifference R F (1 ⊗ₜ[R] b) = rightPlane R F b := by
  change algebraMap (PlaneRing R F) (DifferenceRing R F) 1 * rightPlane R F b = _
  rw [map_one]
  exact one_mul (rightPlane R F b)

theorem differenceToProduct_rightPlane (b : PlaneRing R F) :
    differenceToProduct R F (rightPlane R F b) = 1 ⊗ₜ[R] b := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  change polynomialToProduct R F (translation R F p) = _
  exact polynomialToProduct_translation R F p

theorem differenceToProduct_productToDifference (t : ProductRing R F) :
    differenceToProduct R F (productToDifference R F t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul a b =>
    rw [productToDifference, Algebra.TensorProduct.lift_tmul, map_mul,
      differenceToProduct_rightPlane]
    change differenceToProduct R F (algebraMap (PlaneRing R F) (DifferenceRing R F) a) *
      (1 ⊗ₜ[R] b) = a ⊗ₜ[R] b
    rw [(differenceToProduct R F).commutes a]
    simp only [Algebra.TensorProduct.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul]

@[simp] theorem productToDifference_tensorDifference (i : Fin 2) :
    productToDifference R F (tensorDifference R F i) =
      Ideal.Quotient.mk (Ideal.span {translatedEquation R F}) (if i = 0 then firstDifference (PlaneRing R F)
        else secondDifference (PlaneRing R F)) := by
  have hC (a : PlaneRing R F) : algebraMap (PlaneRing R F) (DifferenceRing R F) a =
      Ideal.Quotient.mk (Ideal.span {translatedEquation R F}) (C (C a)) := rfl
  fin_cases i
  · change productToDifference R F (tensorDifference R F 0) =
      Ideal.Quotient.mk (Ideal.span {translatedEquation R F}) (C X)
    rw [tensorDifference, map_sub, productToDifference_right, productToDifference_left, hC]
    change Ideal.Quotient.mk _ (translation R F (MvPolynomial.X 0)) -
      Ideal.Quotient.mk _ (C (C (coordinate R F 0))) = _
    simp only [translation, MvPolynomial.aeval_X, Matrix.cons_val_zero]
    rw [← map_sub]
    congr 1
    simp only [Polynomial.C_add]
    abel
  · change productToDifference R F (tensorDifference R F 1) =
      Ideal.Quotient.mk (Ideal.span {translatedEquation R F}) X
    rw [tensorDifference, map_sub, productToDifference_right, productToDifference_left, hC]
    change Ideal.Quotient.mk _ (translation R F (MvPolynomial.X 1)) -
      Ideal.Quotient.mk _ (C (C (coordinate R F 1))) = _
    simp only [translation, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [← map_sub]
    congr 1
    abel

theorem productToDifference_polynomialToProduct (p : DifferencePolynomial (PlaneRing R F)) :
    productToDifference R F (polynomialToProduct R F p) = Ideal.Quotient.mk _ p := by
  have h : (productToDifference R F).toRingHom.comp (polynomialToProduct R F).toRingHom =
      Ideal.Quotient.mk (Ideal.span {translatedEquation R F}) := by
    apply Polynomial.ringHom_ext
    · intro a
      have hc : ((productToDifference R F).toRingHom.comp (polynomialToProduct R F).toRingHom).comp C =
          (Ideal.Quotient.mk (Ideal.span {translatedEquation R F})).comp C := by
        apply Polynomial.ringHom_ext
        · intro b
          change productToDifference R F (polynomialToProduct R F (C (C b))) = _
          rw [polynomialToProduct_CC, productToDifference_left]
          rfl
        · change productToDifference R F (polynomialToProduct R F (C X)) = _
          rw [polynomialToProduct_CX, productToDifference_tensorDifference]
          rfl
      exact RingHom.congr_fun hc a
    · change productToDifference R F (polynomialToProduct R F X) = _
      rw [polynomialToProduct_X, productToDifference_tensorDifference]
      rfl
  exact RingHom.congr_fun h p

theorem productToDifference_differenceToProduct (x : DifferenceRing R F) :
    productToDifference R F (differenceToProduct R F x) = x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact productToDifference_polynomialToProduct R F p

/-- Actual tensor coordinates, with both inverse laws proved. -/
def productCoordinates : ProductRing R F ≃ₐ[PlaneRing R F] DifferenceRing R F :=
  { productToDifference R F with
    invFun := differenceToProduct R F
    left_inv := differenceToProduct_productToDifference R F
    right_inv := productToDifference_differenceToProduct R F }

end ArithCoh.Mumford.PlaneDiagonalCoordinates
