import Mathlib.RingTheory.Smooth.Basic

/-!
# A smooth quotient splits the actual conormal differential

The nilpotent lifting property of the quotient constructs a section of
the actual first infinitesimal neighborhood. The existing equivalence
between such sections and conormal retractions then supplies a left
inverse of the original extension's cotangent differential.
No smoothness of the ambient presentation is required.
-/

noncomputable section

namespace ArithCoh.Archimedean

universe u v w
variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
  (P : Algebra.Extension.{w} R A) [Algebra.FormallySmooth R A]

/-- The actual quotient's square-zero lifting property constructs a
retraction of the actual conormal arrow, without an ambient-smoothness input. -/
def quotientSmoothCotangentRetraction :
    { l : P.CotangentSpace →ₗ[A] P.Cotangent //
      l ∘ₗ P.cotangentComplex = LinearMap.id } := by
  let f := IsScalarTower.toAlgHom R P.Ring A
  have hs : Function.Surjective f.kerSquareLift := by
    intro a
    obtain ⟨p, hp⟩ := P.algebraMap_surjective a
    exact ⟨Ideal.Quotient.mk _ p, hp⟩
  have hn : IsNilpotent (RingHom.ker f.kerSquareLift.toRingHom) := by
    refine ⟨2, ?_⟩
    rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square, Ideal.zero_eq_bot]
  let g := Algebra.FormallySmooth.liftOfSurjective
    (AlgHom.id R A) f.kerSquareLift hs hn
  have hg : f.kerSquareLift.comp g = AlgHom.id R A :=
    Algebra.FormallySmooth.comp_liftOfSurjective (AlgHom.id R A)
      f.kerSquareLift hs hn
  obtain ⟨l, hl⟩ :=
    (retractionKerCotangentToTensorEquivSection (R := R)
      P.algebraMap_surjective).symm ⟨g, hg⟩
  let e : P.ker.Cotangent ≃ₗ[P.Ring] P.Cotangent :=
    { __ := AddEquiv.refl _, map_smul' r m := by ext1; simp; rfl }
  exact ⟨(e.comp l).extendScalarsOfSurjective P.algebraMap_surjective,
    LinearMap.ext (DFunLike.congr_fun hl : _)⟩

theorem quotientSmoothCotangentRetraction_leftInverse (x : P.Cotangent) :
    (quotientSmoothCotangentRetraction P).val (P.cotangentComplex x) = x :=
  LinearMap.congr_fun (quotientSmoothCotangentRetraction P).property x

/-- Formal smoothness of the actual quotient alone makes the actual
extension differential injective. -/
theorem extensionCotangentComplex_injective_of_quotientSmooth :
    Function.Injective P.cotangentComplex :=
  Function.LeftInverse.injective (quotientSmoothCotangentRetraction_leftInverse P)

end ArithCoh.Archimedean
