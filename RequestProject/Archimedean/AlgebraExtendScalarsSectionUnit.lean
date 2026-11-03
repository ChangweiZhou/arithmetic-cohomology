import RequestProject.Archimedean.AlgebraExtendScalarsUnit
import Mathlib.AlgebraicGeometry.Modules.Tilde

/-! The algebra-dictionary comparison preserves the actual tilde unit
section of every pure tensor generator. -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct ChangeOfRings
namespace ArithCoh.Archimedean
theorem affineTilde_map_unit_section {B : CommRingCat} {M N : ModuleCat B}
    (f : M ⟶ N) (x : M) :
    ((tilde.functor B).map f).app ⊤ ((tilde.isoTop (R := B) M).hom x) =
      (tilde.isoTop (R := B) N).hom (f x) := by
  exact (ConcreteCategory.congr_hom
    ((tilde.toTildeΓNatIso (R := B)).hom.naturality f) x).symm

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

theorem algebraExtendScalarsTensorIso_unit_section (N : ModuleCat R) (m : N) :
    ((tilde.functor (CommRingCat.of A)).map
        (algebraExtendScalarsTensorIso (A := A) N).hom).app ⊤
      ((tilde.isoTop (R := CommRingCat.of A) ((ModuleCat.extendScalars (algebraMap R A)).obj N)).hom
        ((1 : A) ⊗ₜ[R,algebraMap R A] m)) =
      (tilde.isoTop (R := CommRingCat.of A) (ModuleCat.of A (A ⊗[R] N))).hom ((1 : A) ⊗ₜ[R] m) := by
  have hn := (ConcreteCategory.congr_hom
    ((tilde.toTildeΓNatIso (R := CommRingCat.of A)).hom.naturality
      (algebraExtendScalarsTensorIso (A := A) N).hom)
      ((1 : A) ⊗ₜ[R,algebraMap R A] m)).symm
  exact hn.trans (congrArg (tilde.isoTop (R := CommRingCat.of A) (ModuleCat.of A (A ⊗[R] N))).hom
    (algebraExtendScalarsTensorIso_unit (R := R) (A := A) N m))

end ArithCoh.Archimedean
