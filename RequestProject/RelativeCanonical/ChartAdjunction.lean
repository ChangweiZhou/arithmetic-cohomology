module
public import RequestProject.RelativeCanonical.LCIAtlas
public import RequestProject.RelativeCanonical.ConormalChartFrameCore
public import RequestProject.RelativeCanonical.DeterminantLocalFrame
public import RequestProject.RelativeCanonical.SheafTensor
public import RequestProject.RelativeCanonical.PullbackUnit

/-!
# Actual affine-chart adjunction sheaves

These are actual module sheaves on the source affine opens, not abstract rank
records. Their global gluing and comparison with i*I remain separate obligations.
The equation frames normalize the local determinant and its dual.
-/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.RelativeCanonical.RegularImmersionAtlas
variable {X Y : Scheme.{0}} {i : X ⟶ Y} [IsClosedImmersion i] {c : ℕ}
  (A : RegularImmersionAtlas i c)

/-! Original chart frame declarations re-exported from the narrow core. -/

/-- The actual normal determinant module is the dual of the top conormal exterior power. -/
def normalDetModule (j : A.ι) : ModuleCat.{0} (A.quotientRing j) :=
  ModuleCat.of _ (Module.Dual (A.quotientRing j) (⋀[A.quotientRing j]^c (A.conormal j)))

def normalDetSheaf (j : A.ι) : (i ⁻¹ᵁ A.U j).toScheme.Modules :=
  (Scheme.Modules.pullback (A.sourceChartMap j)).obj (tilde (A.normalDetModule j))

/-- A genuine local frame of the normal determinant sheaf. -/
def normalDetSheafFrame (j : A.ι) :
    A.normalDetSheaf j ≅ SheafOfModules.unit (i ⁻¹ᵁ A.U j).toScheme.ringCatSheaf :=
  (Scheme.Modules.pullback (A.sourceChartMap j)).mapIso
    ((tilde.functor (A.quotientRing j)).mapIso
      (dualDeterminantFrame (A.conormalBasis j)).toModuleIso ≪≫
      tildeSelf (R := A.quotientRing j)) ≪≫
    pullbackUnitIso (A.sourceChartMap j)

/-- The actual local adjunction expression, with the correct dual determinant. -/
def adjunctionSheaf (W : Y.Modules) (j : A.ι) : (i ⁻¹ᵁ A.U j).toScheme.Modules :=
  sheafTensor (A.normalDetSheaf j)
    ((Scheme.Modules.pullback ((i ⁻¹ᵁ A.U j).ι ≫ i)).obj W)

/-- In equation-normalized local frames, adjunction has the expected ambient-line form. -/
def adjunctionSheafFrame (W : Y.Modules) (j : A.ι) :
    A.adjunctionSheaf W j ≅
      (Scheme.Modules.pullback ((i ⁻¹ᵁ A.U j).ι ≫ i)).obj W :=
  sheafTensorIso (A.normalDetSheafFrame j) (Iso.refl _) ≪≫ sheafTensorLeftUnitIso _

end ArithCoh.RelativeCanonical.RegularImmersionAtlas
