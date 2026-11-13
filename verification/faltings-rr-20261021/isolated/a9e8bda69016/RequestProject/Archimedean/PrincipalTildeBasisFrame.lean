module

/- Private bounded import/prefix compatibility cut of exact revision 868295142f2171d99ca747acc42b32e15d655e9b. Existing declaration bodies are unchanged. SOURCE ONLY until a source-bound receipt records acceptance. -/

public import RequestProject.Archimedean.ExtensionAffineConormal
public import Mathlib.RingTheory.Localization.BaseChange

/-! A basis of an actual principal localization gives an isomorphism of the
actual pulled-back tilde sheaf with the free module sheaf. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
namespace ArithCoh.Archimedean

 def principalTildeBasisFrame (R : CommRingCat.{0}) (M : ModuleCat R)
    (r : R) {n : ℕ}
    (b : Module.Basis (Fin n) (Localization (Submonoid.powers r))
      (LocalizedModule (Submonoid.powers r) M)) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom
      (algebraMap R (Localization (Submonoid.powers r)))))).obj (tilde M) ≅
      SheafOfModules.free (R := (Spec (CommRingCat.of
        (Localization (Submonoid.powers r)))).ringCatSheaf) (Fin n) := by
  let A := Localization (Submonoid.powers r)
  let e : A ⊗[R] M ≃ₗ[A] LocalizedModule (Submonoid.powers r) M :=
    (IsLocalizedModule.isBaseChange (Submonoid.powers r) A
      (LocalizedModule.mkLinearMap (Submonoid.powers r) M)).equiv
  exact (ArithCoh.RelativeCanonical.affineTildePullbackIso
    (CommRingCat.ofHom (algebraMap R A))).app M ≪≫
    (tilde.functor (CommRingCat.of A)).mapIso
      (algebraExtendScalarsTensorIso (A := A) M ≪≫ e.toModuleIso ≪≫ b.repr.toModuleIso) ≪≫
    tildeFinsupp (R := CommRingCat.of A) (Fin n)

end ArithCoh.Archimedean
