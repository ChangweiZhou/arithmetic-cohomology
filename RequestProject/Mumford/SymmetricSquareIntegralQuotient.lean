module

public import RequestProject.Mumford.SymmetricSquareAffineCover
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The integral quotient line of the actual symmetric-square chart

The quotient of the concrete quadratic algebra by its coefficient line has
the integral basis `[θ]`. Actual conjugation induces minus the identity.
The actual difference map identifies this quotient with the coefficient-ring
span of `2θ-s`, without inverting `2`. Its injectivity uses the proved
regularity of the formal coefficient `s`, so it holds over every base ring.

The target is the rank-one coefficient submodule `B·(2θ-s)`. It is not asserted
to equal the whole minus eigenspace or the full cover-ring diagonal ideal.
No global descent or integral Mumford isomorphism is asserted here.
-/

@[expose] public section
noncomputable section
open MvPolynomial

namespace ArithCoh.Mumford.SymmetricSquareIntegralQuotient

open SymmetricSquareChart SymmetricSquareAntiLine SymmetricSquareAffineCover

variable (R : Type*) [CommRing R]

def constants : Submodule (CoefficientRing R) (CoverRing R) :=
  Submodule.span (CoefficientRing R) {(1 : CoverRing R)}

def imaginary : CoverRing R →ₗ[CoefficientRing R] CoefficientRing R where
  toFun := QuadraticAlgebra.im
  map_add' := QuadraticAlgebra.im_add
  map_smul' b z := by simp only [QuadraticAlgebra.im_smul, smul_eq_mul, RingHom.id_apply]

theorem constants_eq_kernel : constants R = LinearMap.ker (imaginary R) := by
  ext z
  rw [constants, Submodule.mem_span_singleton, LinearMap.mem_ker]
  change (∃ b : CoefficientRing R, b • (1 : CoverRing R) = z) ↔ z.im = 0
  constructor
  · rintro ⟨b, rfl⟩
    simp [QuadraticAlgebra.im_one]
  · intro hz
    refine ⟨z.re, ?_⟩
    apply QuadraticAlgebra.ext <;> simp [hz, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

theorem imaginary_surjective : Function.Surjective (imaginary R) := by
  intro b
  refine ⟨b • theta R, ?_⟩
  simp [imaginary, theta]

abbrev IntegralQuotient := CoverRing R ⧸ constants R

/-- The quotient coordinate is the original second coordinate of the algebra. -/
def quotientEquiv : IntegralQuotient R ≃ₗ[CoefficientRing R] CoefficientRing R :=
  (Submodule.quotEquivOfEq _ _ (constants_eq_kernel R)).trans
    ((imaginary R).quotKerEquivOfSurjective (imaginary_surjective R))

@[simp] theorem quotientEquiv_mk (z : CoverRing R) :
    quotientEquiv R (Submodule.Quotient.mk z) = z.im := by
  simp only [quotientEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

/-- The actual integral quotient has the specified one-vector basis. -/
def quotientBasis : Module.Basis PUnit (CoefficientRing R) (IntegralQuotient R) :=
  (Module.Basis.singleton PUnit (CoefficientRing R)).map (quotientEquiv R).symm

theorem quotientBasis_theta (i : PUnit) :
    quotientBasis R i = Submodule.Quotient.mk (theta R) := by
  apply (quotientEquiv R).injective
  rw [quotientBasis, Module.Basis.map_apply, Module.Basis.singleton_apply,
    LinearEquiv.apply_symm_apply, quotientEquiv_mk]
  simp [theta]

theorem conjugation_preserves_constants :
    constants R ≤ (constants R).comap (conjugation R) := by
  intro z hz
  rw [constants_eq_kernel, LinearMap.mem_ker] at hz
  rw [Submodule.mem_comap, constants_eq_kernel, LinearMap.mem_ker]
  change (star z).im = 0
  simp only [QuadraticAlgebra.im_star, show z.im = 0 from hz, neg_zero]

/-- This is the map induced by original quadratic conjugation on the quotient. -/
def quotientConjugation : IntegralQuotient R →ₗ[CoefficientRing R] IntegralQuotient R :=
  (constants R).mapQ (constants R) (conjugation R) (conjugation_preserves_constants R)

@[simp] theorem quotientConjugation_mk (z : CoverRing R) :
    quotientConjugation R (Submodule.Quotient.mk z) = Submodule.Quotient.mk (star z) := rfl

theorem quotientConjugation_eq_neg : quotientConjugation R = -LinearMap.id := by
  apply (constants R).quot_hom_ext
  intro z
  apply (quotientEquiv R).injective
  simp only [quotientConjugation_mk, quotientEquiv_mk, LinearMap.neg_apply,
    LinearMap.id_apply, map_neg, QuadraticAlgebra.im_star]

def principalLine : Submodule (CoefficientRing R) (CoverRing R) :=
  Submodule.span (CoefficientRing R) {antiGenerator R}

def principalMap : CoefficientRing R →ₗ[CoefficientRing R] principalLine R where
  toFun b := ⟨b • antiGenerator R,
    Submodule.smul_mem _ b (Submodule.subset_span (Set.mem_singleton _))⟩
  map_add' b c := Subtype.ext (add_smul b c (antiGenerator R))
  map_smul' b c := Subtype.ext (mul_smul b c (antiGenerator R))

/-- Regularity of the formal coefficient `s` gives injectivity even in
characteristic two; invertibility of `2` is not needed. -/
theorem principalMap_injective : Function.Injective (principalMap R) := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  have hr := congrArg (fun z : principalLine R => z.val.re) hb
  change (b • antiGenerator R).re = 0 at hr
  simp only [QuadraticAlgebra.re_smul, antiGenerator_re, smul_eq_mul] at hr
  have hs : sumCoefficient R * b = 0 := by linear_combination -hr
  exact sum_mul_eq_zero R hs

theorem principalMap_surjective : Function.Surjective (principalMap R) := by
  intro z
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp z.property
  exact ⟨b, Subtype.ext hb⟩

def principalEquiv : CoefficientRing R ≃ₗ[CoefficientRing R] principalLine R :=
  LinearEquiv.ofBijective (principalMap R)
    ⟨principalMap_injective R, principalMap_surjective R⟩

theorem difference_factor (z : CoverRing R) : z - star z = z.im • antiGenerator R := by
  apply QuadraticAlgebra.ext <;>
    simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
      QuadraticAlgebra.re_star, QuadraticAlgebra.im_star,
      QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul,
      antiGenerator_re, antiGenerator_im, smul_eq_mul] <;> ring

def differenceMap : CoverRing R →ₗ[CoefficientRing R] CoverRing R :=
  LinearMap.id - conjugation R

def differenceToLine : CoverRing R →ₗ[CoefficientRing R] principalLine R :=
  (differenceMap R).codRestrict (principalLine R) fun z => by
    change z - star z ∈ principalLine R
    rw [difference_factor]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

theorem constants_le_difference_kernel : constants R ≤ LinearMap.ker (differenceToLine R) := by
  intro z hz
  rw [constants_eq_kernel, LinearMap.mem_ker] at hz
  rw [LinearMap.mem_ker]
  apply Subtype.ext
  change z - star z = 0
  rw [difference_factor, show z.im = 0 from hz, zero_smul]

/-- The actual difference map descends through the actual constant quotient. -/
def quotientDifference : IntegralQuotient R →ₗ[CoefficientRing R] principalLine R :=
  (constants R).liftQ (differenceToLine R) (constants_le_difference_kernel R)

theorem quotientDifference_mk (z : CoverRing R) :
    (quotientDifference R (Submodule.Quotient.mk z)).val = z - star z := rfl

theorem quotientDifference_eq : quotientDifference R =
    (principalEquiv R).toLinearMap.comp (quotientEquiv R).toLinearMap := by
  apply (constants R).quot_hom_ext
  intro z
  apply Subtype.ext
  change z - star z = (quotientEquiv R (Submodule.Quotient.mk z)) • antiGenerator R
  rw [quotientEquiv_mk, difference_factor]

theorem quotientDifference_bijective : Function.Bijective (quotientDifference R) := by
  rw [quotientDifference_eq]
  exact (principalEquiv R).bijective.comp (quotientEquiv R).bijective

/-- The integral comparison retains the actual map `[z] ↦ z-σz`. -/
def integralDifferenceEquiv : IntegralQuotient R ≃ₗ[CoefficientRing R] principalLine R :=
  LinearEquiv.ofBijective (quotientDifference R) (quotientDifference_bijective R)

theorem integralDifferenceEquiv_theta :
    (integralDifferenceEquiv R (Submodule.Quotient.mk (theta R))).val = antiGenerator R := by
  change theta R - star (theta R) = antiGenerator R
  rw [difference_factor]
  simp [theta]

end ArithCoh.Mumford.SymmetricSquareIntegralQuotient
