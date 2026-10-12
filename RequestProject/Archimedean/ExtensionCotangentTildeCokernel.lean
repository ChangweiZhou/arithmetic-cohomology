import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.RingTheory.Extension.Cotangent.Basic
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! The algebraic cotangent projection is a cokernel, and the actual tilde
functor carries that cokernel to the corresponding sheaf cokernel. -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ArithCoh.Archimedean
variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
  (P : Algebra.Extension.{0} k A)

def extensionCotangentCofork :
    CokernelCofork (ModuleCat.ofHom P.cotangentComplex) :=
  CokernelCofork.ofπ (ModuleCat.ofHom P.toKaehler) (by
    ext x
    exact P.exact_cotangentComplex_toKaehler.apply_apply_eq_zero x)

def extensionCotangentIsCokernel : IsColimit (extensionCotangentCofork P) :=
  ModuleCat.isColimitCokernelCofork (ModuleCat.ofHom P.cotangentComplex)
    (ModuleCat.ofHom P.toKaehler) P.exact_cotangentComplex_toKaehler
    P.toKaehler_surjective

local instance : (tilde.functor (CommRingCat.of A)).PreservesZeroMorphisms where
  map_zero _ _ := tilde.map_zero

def extensionCotangentTildeIsCokernel :
    IsColimit ((extensionCotangentCofork P).map
      (tilde.functor (CommRingCat.of A))) := by
  letI : PreservesColimitsOfSize.{0, 0} (tilde.functor (CommRingCat.of A)) :=
    (tilde.adjunction (R := CommRingCat.of A)).leftAdjoint_preservesColimits
  exact (extensionCotangentCofork P).mapIsColimit (extensionCotangentIsCokernel P)
    (tilde.functor (CommRingCat.of A))

end ArithCoh.Archimedean
