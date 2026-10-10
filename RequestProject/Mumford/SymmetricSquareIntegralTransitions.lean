module

public import RequestProject.Mumford.SymmetricSquareIntegralDiagonal

/-!
# Actual integral affine-coordinate transitions of the quadratic chart

Replacing the generator by `uθ+v` gives a new quadratic presentation with
sum `us+2v` and product `u²p+uvs+v²`. The original coordinate formula defines
an actual coefficient-algebra isomorphism when `u` is a unit. It commutes
with actual conjugation. The induced quotient frame and diagonal generator
both transform by `u`, and the genuine difference map has the same
normalization. These are affine chart transitions, not global descent.
-/

@[expose] public section
noncomputable section
open MvPolynomial

namespace ArithCoh.Mumford.SymmetricSquareIntegralTransitions

open SymmetricSquareChart SymmetricSquareAntiLine SymmetricSquareIntegralQuotient
  SymmetricSquareIntegralDiagonal

variable (R : Type*) [CommRing R] (u : (CoefficientRing R)ˣ) (v : CoefficientRing R)

def transformedSum : CoefficientRing R := ↑u * sumCoefficient R + 2 * v

def transformedProduct : CoefficientRing R :=
  (↑u : CoefficientRing R) ^ 2 * productCoefficient R + ↑u * v * sumCoefficient R + v ^ 2

abbrev ChangedRing := QuadraticAlgebra (CoefficientRing R)
  (-transformedProduct R u v) (transformedSum R u v)

def transformedTheta : CoverRing R := u.val • theta R +
  algebraMap (CoefficientRing R) (CoverRing R) v

theorem transformedTheta_relation :
    transformedTheta R u v * transformedTheta R u v =
      (-transformedProduct R u v) • (1 : CoverRing R) +
        transformedSum R u v • transformedTheta R u v := by
  apply QuadraticAlgebra.ext <;>
    simp only [transformedTheta, transformedSum, transformedProduct, theta,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
      QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul,
      QuadraticAlgebra.omega_re, QuadraticAlgebra.omega_im,
      QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im,
      QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, smul_eq_mul] <;> ring

/-- The actual forward map is constructed from the proved transformed root. -/
def toOriginal : ChangedRing R u v →ₐ[CoefficientRing R] CoverRing R :=
  QuadraticAlgebra.lift ⟨transformedTheta R u v, transformedTheta_relation R u v⟩

@[simp] theorem toOriginal_re (z : ChangedRing R u v) :
    (toOriginal R u v z).re = z.re + v * z.im := by
  change (z.re • (1 : CoverRing R) + z.im • transformedTheta R u v).re = _
  simp only [transformedTheta, theta,
    QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul,
    QuadraticAlgebra.omega_re, QuadraticAlgebra.algebraMap_re,
    QuadraticAlgebra.re_one, smul_eq_mul]
  ring

@[simp] theorem toOriginal_im (z : ChangedRing R u v) :
    (toOriginal R u v z).im = ↑u * z.im := by
  change (z.re • (1 : CoverRing R) + z.im • transformedTheta R u v).im = _
  simp only [transformedTheta, theta,
    QuadraticAlgebra.im_add, QuadraticAlgebra.im_smul,
    QuadraticAlgebra.omega_im, QuadraticAlgebra.algebraMap_im,
    QuadraticAlgebra.im_one, smul_eq_mul]
  ring

theorem toOriginal_injective : Function.Injective (toOriginal R u v) := by
  intro z w h
  have hi : (↑u : CoefficientRing R) * z.im = ↑u * w.im := by
    simpa only [toOriginal_im] using congrArg QuadraticAlgebra.im h
  have he := congrArg (fun b : CoefficientRing R => ↑(u⁻¹) * b) hi
  have him : z.im = w.im := by
    simpa only [← mul_assoc, u.inv_mul, one_mul] using he
  have hr : z.re + v * z.im = w.re + v * w.im := by
    simpa only [toOriginal_re] using congrArg QuadraticAlgebra.re h
  rw [him] at hr
  exact QuadraticAlgebra.ext (add_right_cancel hr) him

theorem toOriginal_surjective : Function.Surjective (toOriginal R u v) := by
  intro z
  refine ⟨⟨z.re - v * (↑(u⁻¹) * z.im), ↑(u⁻¹) * z.im⟩, ?_⟩
  apply QuadraticAlgebra.ext
  · rw [toOriginal_re]
    exact sub_add_cancel _ _
  · rw [toOriginal_im]
    change ↑u * (↑(u⁻¹) * z.im) = z.im
    rw [← mul_assoc, u.mul_inv, one_mul]

/-- Both inverse laws follow from the actual two-coordinate formulas. -/
def coordinateEquiv : ChangedRing R u v ≃ₐ[CoefficientRing R] CoverRing R :=
  AlgEquiv.ofBijective (toOriginal R u v) ⟨toOriginal_injective R u v, toOriginal_surjective R u v⟩

theorem toOriginal_theta :
    toOriginal R u v (QuadraticAlgebra.omega : ChangedRing R u v) = transformedTheta R u v := by
  apply QuadraticAlgebra.ext <;> simp [toOriginal_re, toOriginal_im, transformedTheta, theta]

/-- The actual new presentation and original presentation have compatible swaps. -/
theorem toOriginal_star (z : ChangedRing R u v) :
    toOriginal R u v (star z) = star (toOriginal R u v z) := by
  apply QuadraticAlgebra.ext <;>
    simp only [toOriginal_re, toOriginal_im, QuadraticAlgebra.re_star,
      QuadraticAlgebra.im_star, transformedSum] <;> ring

def changedConstants : Submodule (CoefficientRing R) (ChangedRing R u v) :=
  Submodule.span (CoefficientRing R) {(1 : ChangedRing R u v)}

def changedImaginary : ChangedRing R u v →ₗ[CoefficientRing R] CoefficientRing R where
  toFun := QuadraticAlgebra.im
  map_add' := QuadraticAlgebra.im_add
  map_smul' b z := by simp only [QuadraticAlgebra.im_smul, smul_eq_mul, RingHom.id_apply]

theorem changedConstants_eq_kernel :
    changedConstants R u v = LinearMap.ker (changedImaginary R u v) := by
  ext z
  rw [changedConstants, Submodule.mem_span_singleton, LinearMap.mem_ker]
  change (∃ b : CoefficientRing R, b • (1 : ChangedRing R u v) = z) ↔ z.im = 0
  constructor
  · rintro ⟨b, rfl⟩
    simp [QuadraticAlgebra.im_one]
  · intro hz
    refine ⟨z.re, ?_⟩
    apply QuadraticAlgebra.ext <;> simp [hz, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

theorem changedImaginary_surjective : Function.Surjective (changedImaginary R u v) := by
  intro b
  refine ⟨⟨0, b⟩, rfl⟩

abbrev ChangedQuotient := ChangedRing R u v ⧸ changedConstants R u v

def changedQuotientEquiv : ChangedQuotient R u v ≃ₗ[CoefficientRing R] CoefficientRing R :=
  (Submodule.quotEquivOfEq _ _ (changedConstants_eq_kernel R u v)).trans
    ((changedImaginary R u v).quotKerEquivOfSurjective (changedImaginary_surjective R u v))

@[simp] theorem changedQuotientEquiv_mk (z : ChangedRing R u v) :
    changedQuotientEquiv R u v (Submodule.Quotient.mk z) = z.im := by
  simp only [changedQuotientEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

theorem toOriginal_preserves_constants :
    changedConstants R u v ≤ (constants R).comap (toOriginal R u v).toLinearMap := by
  intro z hz
  rw [changedConstants_eq_kernel, LinearMap.mem_ker] at hz
  rw [Submodule.mem_comap, constants_eq_kernel, LinearMap.mem_ker]
  change (toOriginal R u v z).im = 0
  rw [toOriginal_im, show z.im = 0 from hz, mul_zero]

/-- This transition is induced by the actual coefficient-algebra map. -/
def quotientTransition : ChangedQuotient R u v →ₗ[CoefficientRing R] IntegralQuotient R :=
  (changedConstants R u v).mapQ (constants R) (toOriginal R u v).toLinearMap
    (toOriginal_preserves_constants R u v)

@[simp] theorem quotientTransition_mk (z : ChangedRing R u v) :
    quotientTransition R u v (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (toOriginal R u v z) := rfl

theorem quotientTransition_coordinate (z : ChangedQuotient R u v) :
    quotientEquiv R (quotientTransition R u v z) =
      (↑u : CoefficientRing R) * changedQuotientEquiv R u v z := by
  induction z using Submodule.Quotient.induction_on with
  | _ z => simp only [quotientTransition_mk, quotientEquiv_mk,
      changedQuotientEquiv_mk, toOriginal_im]

theorem quotientTransition_bijective : Function.Bijective (quotientTransition R u v) := by
  constructor
  · intro z w h
    have he := congrArg (quotientEquiv R) h
    rw [quotientTransition_coordinate, quotientTransition_coordinate] at he
    have hi := congrArg (fun b : CoefficientRing R => ↑(u⁻¹) * b) he
    apply (changedQuotientEquiv R u v).injective
    simpa only [← mul_assoc, u.inv_mul, one_mul] using hi
  · intro z
    refine ⟨(changedQuotientEquiv R u v).symm (↑(u⁻¹) * quotientEquiv R z), ?_⟩
    apply (quotientEquiv R).injective
    rw [quotientTransition_coordinate, LinearEquiv.apply_symm_apply,
      ← mul_assoc, u.mul_inv, one_mul]

def quotientTransitionEquiv : ChangedQuotient R u v ≃ₗ[CoefficientRing R] IntegralQuotient R :=
  LinearEquiv.ofBijective (quotientTransition R u v) (quotientTransition_bijective R u v)

/-- The quotient basis changes by precisely the same unit as the generator. -/
theorem quotientTransition_theta :
    quotientTransition R u v
      (Submodule.Quotient.mk (QuadraticAlgebra.omega : ChangedRing R u v)) =
        u.val • (Submodule.Quotient.mk (theta R) : IntegralQuotient R) := by
  apply (quotientEquiv R).injective
  rw [quotientTransition_coordinate, changedQuotientEquiv_mk, map_smul, quotientEquiv_mk]
  simp [theta]

def changedGenerator : ChangedRing R u v :=
  2 * QuadraticAlgebra.omega - algebraMap (CoefficientRing R) (ChangedRing R u v)
    (transformedSum R u v)

theorem toOriginal_generator :
    toOriginal R u v (changedGenerator R u v) = u.val • antiGenerator R := by
  apply QuadraticAlgebra.ext <;>
    simp only [changedGenerator, toOriginal_re, toOriginal_im,
      QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat,
      QuadraticAlgebra.omega_re, QuadraticAlgebra.omega_im,
      QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im,
      QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul,
      antiGenerator_re, antiGenerator_im, transformedSum, smul_eq_mul] <;> ring

theorem transformedDiscriminant :
    transformedSum R u v ^ 2 - 4 * transformedProduct R u v =
      (↑u : CoefficientRing R) ^ 2 * branchDiscriminant R := by
  simp only [transformedSum, transformedProduct, branchDiscriminant]
  ring

/-- Actual quotient difference commutes with the actual coordinate map. -/
theorem quotientToFixed_transition (z : ChangedRing R u v) :
    (quotientToFixed R (quotientTransition R u v (Submodule.Quotient.mk z))).val.val =
      toOriginal R u v (z - star z) := by
  rw [quotientTransition_mk, quotientToFixed_mk, map_sub, toOriginal_star]

end ArithCoh.Mumford.SymmetricSquareIntegralTransitions
