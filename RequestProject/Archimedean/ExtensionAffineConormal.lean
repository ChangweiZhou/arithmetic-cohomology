module

public import RequestProject.RelativeCanonical.AffinePullback
public import Mathlib.RingTheory.Extension.Cotangent.Basic

/-! A surjective algebra presentation identifies the actual pulled-back tilde
kernel ideal with the tilde of its genuine cotangent module, linearly over the
original quotient algebra. The maps come from the existing affine pullback
comparison and the universal conormal tensor quotient. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

open scoped TensorProduct

/-- Compare the categorical scalar extension with the tensor product for the
original algebra action, normalizing the whole algebra dictionary at once. -/
def algebraExtendScalarsTensorIso (M : ModuleCat R) :
    (ModuleCat.extendScalars (algebraMap R A)).obj M ≅
      ModuleCat.of A (A ⊗[R] M) := by
  change (letI : Algebra R A := (algebraMap R A).toAlgebra
    ModuleCat.of A (A ⊗[R] M)) ≅ ModuleCat.of A (A ⊗[R] M)
  rw [toAlgebra_algebraMap]

def extensionScalarsCotangentIso (P : Algebra.Extension.{0} R A) :
    (ModuleCat.extendScalars (algebraMap P.Ring A)).obj
        (ModuleCat.of P.Ring P.ker) ≅ ModuleCat.of A P.Cotangent :=
  algebraExtendScalarsTensorIso (A := A) (ModuleCat.of P.Ring P.ker) ≪≫
    P.cotangentEquiv.toModuleIso

def extensionIdealPullbackCotangentIso (P : Algebra.Extension.{0} R A) :
    (Scheme.Modules.pullback (Spec.map
      (CommRingCat.ofHom (algebraMap P.Ring A)))).obj
        (tilde (ModuleCat.of P.Ring P.ker)) ≅
      tilde (ModuleCat.of A P.Cotangent) :=
  (ArithCoh.RelativeCanonical.affineTildePullbackIso
    (CommRingCat.ofHom (algebraMap P.Ring A))).app (ModuleCat.of P.Ring P.ker) ≪≫
      (tilde.functor (CommRingCat.of A)).mapIso (extensionScalarsCotangentIso P)

end ArithCoh.Archimedean
