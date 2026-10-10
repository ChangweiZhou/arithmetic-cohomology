module

public import RequestProject.Mumford.SymmetricSquareIntegralQuotient
public import RequestProject.Mumford.AffineLineDiagonal

/-!
# Integral sign-twisted invariants of the actual diagonal ideal

The actual ordered affine-line coordinates identify `2θ-s` with the monic
diagonal equation. It is regular over every base ring. Conjugation on its
full principal ideal, multiplied by the sign character, has a genuine fixed
module with basis `2θ-s`. The proof cancels the regular generator and uses
the already proved identification of actual conjugation-fixed coefficients.
No inverse of `2`, global descent, or Mumford identity is assumed.
-/

@[expose] public section
noncomputable section
open MvPolynomial

namespace ArithCoh.Mumford.SymmetricSquareIntegralDiagonal

open SymmetricSquareChart SymmetricSquareAntiLine SymmetricSquareAffineCover
  SymmetricSquareIntegralQuotient

variable (R : Type*) [CommRing R]

def orderedVariableEquiv : Bool ≃ Option Unit where
  toFun i := if i then some () else none
  invFun i := i.elim false (fun _ => true)
  left_inv i := by cases i <;> rfl
  right_inv i := by cases i with
    | none => rfl
    | some i => cases i; rfl

def coverCoordinates : CoverRing R ≃ₐ[R] AffineLineDiagonal.ProductRing R :=
  (chartEquiv R).trans (MvPolynomial.renameEquiv R orderedVariableEquiv)

theorem coverCoordinates_generator :
    coverCoordinates R (antiGenerator R) = AffineLineDiagonal.equation R := by
  change MvPolynomial.renameEquiv R orderedVariableEquiv
    (chartEquiv R (antiGenerator R)) = _
  rw [chartEquiv_antiGenerator]
  simp [AffineLineDiagonal.equation, orderedVariableEquiv]

/-- The original coefficient-cover generator is regular, by the monic
equation in actual affine-line product coordinates. -/
theorem antiGenerator_regular : antiGenerator R ∈ nonZeroDivisors (CoverRing R) := by
  have h := AffineLineDiagonal.equation_regular R
  apply mem_nonZeroDivisors_iff.mpr
  constructor
  · intro z hz
    apply (coverCoordinates R).injective
    rw [map_zero]
    apply (mem_nonZeroDivisors_iff.mp h).1
    have he := congrArg (coverCoordinates R) hz
    simpa only [map_mul, map_zero, coverCoordinates_generator] using he
  · intro z hz
    apply (coverCoordinates R).injective
    rw [map_zero]
    apply (mem_nonZeroDivisors_iff.mp h).2
    have he := congrArg (coverCoordinates R) hz
    simpa only [map_mul, map_zero, coverCoordinates_generator] using he

def diagonalRestriction : CoverRing R →ₐ[R] AffineLineDiagonal.LineRing R :=
  (AffineLineDiagonal.restriction R).comp (coverCoordinates R).toAlgHom

def diagonalIdeal : Ideal (CoverRing R) := Ideal.span {antiGenerator R}

/-- This is the actual kernel of restriction to the affine-line diagonal. -/
theorem diagonalIdeal_eq_kernel :
    diagonalIdeal R = RingHom.ker (diagonalRestriction R).toRingHom := by
  ext z
  change z ∈ Ideal.span {antiGenerator R} ↔
    coverCoordinates R z ∈ RingHom.ker (AffineLineDiagonal.restriction R).toRingHom
  rw [AffineLineDiagonal.restriction_kernel, Ideal.mem_span_singleton,
    Ideal.mem_span_singleton, ← coverCoordinates_generator]
  exact (map_dvd_iff (coverCoordinates R)).symm

abbrev diagonalModule : Submodule (CoefficientRing R) (CoverRing R) :=
  (diagonalIdeal R).restrictScalars (CoefficientRing R)

theorem conjugation_preserves_diagonal (z : diagonalModule R) :
    star z.val ∈ diagonalModule R := by
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp z.property
  change star z.val ∈ Ideal.span {antiGenerator R}
  rw [Ideal.mem_span_singleton, ha, star_mul, antiGenerator_star]
  refine ⟨-star a, ?_⟩
  ring

/-- Actual conjugation restricts to the actual diagonal ideal. -/
def idealConjugation : diagonalModule R →ₗ[CoefficientRing R] diagonalModule R where
  toFun z := ⟨star z.val, conjugation_preserves_diagonal R z⟩
  map_add' z w := Subtype.ext (star_add z.val w.val)
  map_smul' b z := by
    apply Subtype.ext
    exact (conjugation R).map_smul b z.val

def twistedAction : diagonalModule R →ₗ[CoefficientRing R] diagonalModule R :=
  -idealConjugation R

def twistedFixed : Submodule (CoefficientRing R) (diagonalModule R) :=
  LinearMap.ker (twistedAction R - LinearMap.id)

theorem mem_twistedFixed (z : diagonalModule R) :
    z ∈ twistedFixed R ↔ star z.val = -z.val := by
  rw [twistedFixed, LinearMap.mem_ker, LinearMap.sub_apply, twistedAction,
    LinearMap.neg_apply, LinearMap.id_apply, sub_eq_zero]
  constructor
  · intro h
    have he := congrArg Subtype.val h
    change -(star z.val) = z.val at he
    exact neg_eq_iff_eq_neg.mp he
  · intro h
    apply Subtype.ext
    exact neg_eq_iff_eq_neg.mpr h

/-- Every anti-invariant diagonal section is an actual coefficient multiple
of the generator. Cancellation uses its proved regularity. -/
theorem anti_diagonal_iff (z : CoverRing R) :
    (z ∈ diagonalIdeal R ∧ star z = -z) ↔ z ∈ principalLine R := by
  rw [principalLine, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨hz, hs⟩
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hz
    rw [ha, star_mul, antiGenerator_star] at hs
    have he : antiGenerator R * star a = antiGenerator R * a := by
      apply neg_injective
      simpa only [neg_mul, mul_neg, mul_comm] using hs
    have hzero : antiGenerator R * (star a - a) = 0 := by
      rw [mul_sub, he, sub_self]
    have hfixed : star a = a := sub_eq_zero.mp
      ((mem_nonZeroDivisors_iff.mp (antiGenerator_regular R)).1 _ hzero)
    obtain ⟨b, hb⟩ := (star_fixed_iff_coefficient R a).mp hfixed
    refine ⟨b, ?_⟩
    rw [ha, ← hb, Algebra.smul_def, mul_comm]
  · rintro ⟨b, rfl⟩
    constructor
    · change b • antiGenerator R ∈ Ideal.span {antiGenerator R}
      rw [Ideal.mem_span_singleton]
      refine ⟨algebraMap (CoefficientRing R) (CoverRing R) b, ?_⟩
      rw [Algebra.smul_def, mul_comm]
    · change conjugation R (b • antiGenerator R) = -(b • antiGenerator R)
      rw [map_smul]
      change b • star (antiGenerator R) = -(b • antiGenerator R)
      rw [antiGenerator_star, smul_neg]

/-- The full diagonal ideal's sign-twisted fixed section is the specified
integral coefficient line. -/
theorem twistedFixed_iff_principal (z : diagonalModule R) :
    z ∈ twistedFixed R ↔ z.val ∈ principalLine R := by
  rw [mem_twistedFixed]
  exact ⟨fun hs => (anti_diagonal_iff R z.val).mp ⟨z.property, hs⟩,
    fun hz => ((anti_diagonal_iff R z.val).mpr hz).2⟩

def fixedMap : CoefficientRing R →ₗ[CoefficientRing R] twistedFixed R where
  toFun b :=
    let z := principalMap R b
    ⟨⟨z.val, ((anti_diagonal_iff R z.val).mpr z.property).1⟩,
      (mem_twistedFixed R _).mpr ((anti_diagonal_iff R z.val).mpr z.property).2⟩
  map_add' b c := Subtype.ext (Subtype.ext (add_smul b c (antiGenerator R)))
  map_smul' b c := Subtype.ext (Subtype.ext (mul_smul b c (antiGenerator R)))

theorem fixedMap_injective : Function.Injective (fixedMap R) := by
  intro b c h
  apply principalMap_injective R
  apply Subtype.ext
  exact congrArg (fun z : twistedFixed R => z.val.val) h

theorem fixedMap_surjective : Function.Surjective (fixedMap R) := by
  intro z
  have hz : z.val.val ∈ principalLine R := (twistedFixed_iff_principal R z.val).mp z.property
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hz
  exact ⟨b, Subtype.ext (Subtype.ext hb)⟩

def fixedEquiv : CoefficientRing R ≃ₗ[CoefficientRing R] twistedFixed R :=
  LinearEquiv.ofBijective (fixedMap R) ⟨fixedMap_injective R, fixedMap_surjective R⟩

def fixedBasis : Module.Basis PUnit (CoefficientRing R) (twistedFixed R) :=
  (Module.Basis.singleton PUnit (CoefficientRing R)).map (fixedEquiv R)

theorem fixedBasis_generator (i : PUnit) :
    (fixedBasis R i).val.val = antiGenerator R := by
  rw [fixedBasis, Module.Basis.map_apply, Module.Basis.singleton_apply]
  change 1 • antiGenerator R = antiGenerator R
  exact one_smul _ _

/-- The original integral quotient difference has the same actual
normalization as the full diagonal ideal's twisted invariant basis. -/
def quotientToFixed : IntegralQuotient R ≃ₗ[CoefficientRing R] twistedFixed R :=
  (quotientEquiv R).trans (fixedEquiv R)

theorem quotientToFixed_mk (z : CoverRing R) :
    (quotientToFixed R (Submodule.Quotient.mk z)).val.val = z - star z := by
  change (quotientEquiv R (Submodule.Quotient.mk z)) • antiGenerator R = z - star z
  rw [quotientEquiv_mk, difference_factor]

end ArithCoh.Mumford.SymmetricSquareIntegralDiagonal
