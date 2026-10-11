import Mathlib.RingTheory.Extension.Cotangent.Basic

/-! A genuine coordinate equivalence of two surjective presentations induces
the corresponding linear equivalence of their actual cotangent modules. -/

noncomputable section
open Algebra
namespace ArithCoh.Archimedean

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
  (P Q : Algebra.Extension.{0} R A) (e : P.Ring ≃ₐ[R] Q.Ring)
  (h : ∀ x, algebraMap Q.Ring A (e x) = algebraMap P.Ring A x)

def extensionCoordinateHom : P.Hom Q where
  toRingHom := e.toAlgHom.toRingHom
  toRingHom_algebraMap x := by simpa using e.commutes x
  algebraMap_toRingHom x := by simpa using h x

def extensionCoordinateInvHom : Q.Hom P where
  toRingHom := e.symm.toAlgHom.toRingHom
  toRingHom_algebraMap x := by simpa using e.symm.commutes x
  algebraMap_toRingHom x := by simpa using (h (e.symm x)).symm

def extensionCotangentCoordinateEquiv : P.Cotangent ≃ₗ[A] Q.Cotangent :=
  { Algebra.Extension.Cotangent.map (extensionCoordinateHom P Q e h) with
    invFun := Algebra.Extension.Cotangent.map (extensionCoordinateInvHom P Q e h)
    left_inv := by
      intro x
      obtain ⟨x, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective x
      change Algebra.Extension.Cotangent.mk (P := P) ⟨e.symm (e x), _⟩ =
        Algebra.Extension.Cotangent.mk x
      exact congrArg (fun z : P.ker => Algebra.Extension.Cotangent.mk z)
        (Subtype.ext (e.symm_apply_apply x))
    right_inv := by
      intro x
      obtain ⟨x, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective x
      change Algebra.Extension.Cotangent.mk (P := Q) ⟨e (e.symm x), _⟩ =
        Algebra.Extension.Cotangent.mk x
      exact congrArg (fun z : Q.ker => Algebra.Extension.Cotangent.mk z)
        (Subtype.ext (e.apply_symm_apply x)) }

theorem extensionCotangentCoordinateEquiv_mk (x : P.ker) :
    extensionCotangentCoordinateEquiv P Q e h (Algebra.Extension.Cotangent.mk x) =
      Algebra.Extension.Cotangent.mk (P := Q)
        ⟨e x, by change algebraMap Q.Ring A (e x) = 0; rw [h]; exact x.2⟩ := rfl

end ArithCoh.Archimedean
