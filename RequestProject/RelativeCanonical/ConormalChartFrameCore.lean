module

public import RequestProject.RelativeCanonical.RegularImmersionConormalChartsCore
public import RequestProject.RelativeCanonical.PullbackUnit

/-! The original regular-equation frame of the actual chart conormal sheaf. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.RelativeCanonical.RegularImmersionAtlas
variable {X Y : Scheme.{0}} {i : X ⟶ Y} [IsClosedImmersion i] {c : ℕ}
  (A : RegularImmersionAtlas i c)

abbrev quotientRing (j : A.ι) : CommRingCat.{0} :=
  CommRingCat.of (Γ(Y, A.U j) ⧸ A.ideal j)

def sourceChartMap (j : A.ι) :
    (i ⁻¹ᵁ A.U j).toScheme ⟶ Spec (A.quotientRing j) :=
  ((A.affine j).preimage i).isoSpec.hom ≫
    Spec.map (CommRingCat.ofHom (A.quotientRingEquiv j).toRingHom)

/-- The actual chart conormal sheaf is free on precisely the regular equations. -/
def conormalSheafFreeIso (j : A.ι) :
    A.conormalSheaf j ≅ SheafOfModules.free (R := (i ⁻¹ᵁ A.U j).toScheme.ringCatSheaf) (Fin c) :=
  (Scheme.Modules.pullback (A.sourceChartMap j)).mapIso
    ((tilde.functor (A.quotientRing j)).mapIso (A.conormalBasis j).repr.toModuleIso ≪≫
      tildeFinsupp (R := A.quotientRing j) (Fin c)) ≪≫
    SheafOfModules.pullbackObjFreeIso (A.sourceChartMap j).toRingCatSheafHom (Fin c)


end ArithCoh.RelativeCanonical.RegularImmersionAtlas
