module

public import RequestProject.Mumford.SymmetricSquareAntiLine
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.Trace.Defs

/-!
# The finite flat affine symmetric-square morphism

The actual coefficient homomorphism gives a scheme morphism
`Spec R[x₁,x₂] → Spec R[s,p]`, identified with the concrete quadratic
cover. Finiteness and faithful flatness are derived from its actual
two-element basis. Its swap is an automorphism over the coefficient
scheme, and the fixed elements of the actual quadratic conjugation are
exactly the coefficient ring, over every commutative base ring.

The branch polynomial is also calculated as the determinant of the
actual trace pairing. No global symmetric-square gluing is asserted.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped QuadraticAlgebra

namespace ArithCoh.Mumford.SymmetricSquareAffineCover

open SymmetricSquareChart SymmetricSquareAntiLine

variable (R : Type*) [CommRing R]

abbrev coefficientScheme := Spec (CommRingCat.of (CoefficientRing R))
abbrev coverScheme := Spec (CommRingCat.of (CoverRing R))
abbrev orderedScheme := Spec (CommRingCat.of (OrderedRing R))

def affineCover : coverScheme R ⟶ coefficientScheme R :=
  Spec.map (CommRingCat.ofHom (algebraMap (CoefficientRing R) (CoverRing R)))

def orderedCover : orderedScheme R ⟶ coefficientScheme R :=
  Spec.map (CommRingCat.ofHom (coefficients R).toRingHom)

theorem cover_faithfullyFlat : Module.FaithfullyFlat (CoefficientRing R) (CoverRing R) :=
  Module.FaithfullyFlat.of_linearEquiv _ _ (coverBasis R).repr

instance affineCover_isFinite : IsFinite (affineCover R) := by
  apply (IsFinite.SpecMap_iff _).mpr
  exact RingHom.finite_algebraMap.mpr (cover_moduleFinite R)

theorem affineCover_flat_and_surjective : Flat (affineCover R) ∧ Surjective (affineCover R) := by
  apply (flat_and_surjective_SpecMap_iff _).mpr
  exact RingHom.faithfullyFlat_algebraMap_iff.mpr (cover_faithfullyFlat R)

instance affineCover_flat : Flat (affineCover R) :=
  (affineCover_flat_and_surjective R).1

instance affineCover_surjective : Surjective (affineCover R) :=
  (affineCover_flat_and_surjective R).2

/-- The actual scheme coordinate isomorphism, induced by the proved algebra maps. -/
def chartSpecIso : coverScheme R ≅ orderedScheme R where
  hom := Spec.map (CommRingCat.ofHom (fromOrdered R).toRingHom)
  inv := Spec.map (CommRingCat.ofHom (toOrdered R).toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact fromOrdered_toOrdered R
  inv_hom_id := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact toOrdered_fromOrdered R

theorem chartSpecIso_over_base : (chartSpecIso R).hom ≫ orderedCover R = affineCover R := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact fromOrdered_coefficients R

/-- Quadratic conjugation as an actual affine scheme automorphism. -/
def coverSwap : coverScheme R ≅ coverScheme R where
  hom := Spec.map (CommRingCat.ofHom (starRingAut (R := CoverRing R)).toRingHom)
  inv := Spec.map (CommRingCat.ofHom (starRingAut (R := CoverRing R)).toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact star_star
  inv_hom_id := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact star_star

theorem coverSwap_over_base : (coverSwap R).hom ≫ affineCover R = affineCover R := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro b
  change star (algebraMap (CoefficientRing R) (CoverRing R) b) = _
  apply QuadraticAlgebra.ext <;> simp

lemma sum_mul_eq_zero {b : CoefficientRing R} (h : sumCoefficient R * b = 0) : b = 0 := by
  apply MvPolynomial.ext
  intro d
  have hc := congrArg (MvPolynomial.coeff (Finsupp.single 0 1 + d)) h
  simpa only [sumCoefficient, MvPolynomial.coeff_X_mul, MvPolynomial.coeff_zero] using hc

/-- This identifies the true fixed elements; it requires no invertibility of `2`. -/
theorem star_fixed_iff_coefficient (z : CoverRing R) :
    star z = z ↔ ∃ b : CoefficientRing R, algebraMap (CoefficientRing R) (CoverRing R) b = z := by
  constructor
  · intro hz
    have hr := congrArg QuadraticAlgebra.re hz
    have hm : sumCoefficient R * z.im = 0 := by
      simpa only [QuadraticAlgebra.re_star, add_eq_left] using hr
    have hi : z.im = 0 := sum_mul_eq_zero R hm
    refine ⟨z.re, ?_⟩
    apply QuadraticAlgebra.ext <;> simp [hi]
  · rintro ⟨b, rfl⟩
    apply QuadraticAlgebra.ext <;> simp

theorem swap_fixed_iff_coefficient (f : OrderedRing R) :
    swapVariables R f = f ↔ ∃ b : CoefficientRing R, coefficients R b = f := by
  constructor
  · intro hf
    have hz : star ((chartEquiv R).symm f) = (chartEquiv R).symm f := by
      apply (chartEquiv R).injective
      rw [chartEquiv_star, AlgEquiv.apply_symm_apply, hf]
    obtain ⟨b, hb⟩ := (star_fixed_iff_coefficient R _).mp hz
    refine ⟨b, ?_⟩
    have he := congrArg (chartEquiv R) hb
    simpa only [chartEquiv_apply, toOrdered_coefficient, AlgEquiv.apply_symm_apply] using he
  · rintro ⟨b, rfl⟩
    exact swapVariables_coefficients R b

/-- The concrete matrix calculates the intrinsic algebra norm. -/
theorem algebraNorm_eq_quadraticNorm (z : CoverRing R) :
    Algebra.norm (CoefficientRing R) z = QuadraticAlgebra.norm z := by
  rw [Algebra.norm_eq_matrix_det (coverBasis R), Matrix.det_fin_two]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, coverBasis_first, coverBasis_second,
    coverBasis_repr, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, theta,
    QuadraticAlgebra.omega_re, QuadraticAlgebra.omega_im,
    Matrix.cons_val_zero, Matrix.cons_val_one, QuadraticAlgebra.norm_def]
  ring

theorem algebraTrace (z : CoverRing R) :
    Algebra.trace (CoefficientRing R) (CoverRing R) z =
      2 * z.re + sumCoefficient R * z.im := by
  rw [Algebra.trace_eq_matrix_trace (coverBasis R), Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul,
    coverBasis_first, coverBasis_second,
    coverBasis_repr, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, theta,
    QuadraticAlgebra.omega_re, QuadraticAlgebra.omega_im,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The branch polynomial is the determinant of the actual trace pairing. -/
theorem tracePairing_determinant :
    Matrix.det (fun i j : Fin 2 =>
      Algebra.trace (CoefficientRing R) (CoverRing R) (coverBasis R i * coverBasis R j)) =
      branchDiscriminant R := by
  rw [Matrix.det_fin_two]
  simp only [coverBasis_first, coverBasis_second, algebraTrace, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
    theta, QuadraticAlgebra.omega_re, QuadraticAlgebra.omega_im, branchDiscriminant]
  ring

theorem antiGenerator_algebraNorm :
    Algebra.norm (CoefficientRing R) (antiGenerator R) = -branchDiscriminant R := by
  rw [algebraNorm_eq_quadraticNorm, antiGenerator_norm]

end ArithCoh.Mumford.SymmetricSquareAffineCover
