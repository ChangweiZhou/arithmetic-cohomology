module
public import RequestProject.DRR.Divisor.InsertionKernel
public import RequestProject.DRR.Divisor.ClosedUnitEpi

/-! Original unit-kernel and ideal comparison, with exact declaration bodies. -/
@[expose] public section
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ArithCoh.RelativeCanonical ArithCoh.ProjectiveFiniteness
namespace ArithCoh.DRR.Divisor

/-- `ι^* 𝒪_X ≅ 𝒪_D`, the canonical comparison of the actual pullback of the structure module. -/
def pullbackUnitIso' {X D : Scheme.{0}} (ι : D ⟶ X) :
    (Scheme.Modules.pullback ι).obj (SheafOfModules.unit X.ringCatSheaf) ≅
      SheafOfModules.unit D.ringCatSheaf :=
  asIso (C := D.Modules) (SheafOfModules.pullbackObjUnitToUnit ι.toRingCatSheafHom)

/-- **`𝒪(-D)` is the ideal sheaf of `D`.** The kernel of `𝒪_X ⟶ ι_* ι^* 𝒪_X` is the kernel of
`𝒪_X ⟶ ι_* 𝒪_D`. -/
def twistDownUnitIso {X D : Scheme.{0}} (ι : D ⟶ X) :
    twistDown ι (SheafOfModules.unit X.ringCatSheaf) ≅ immersionIdealSheaf ι :=
  (kernelCompMono ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app
      (SheafOfModules.unit X.ringCatSheaf))
    ((Scheme.Modules.pushforward ι).map (pullbackUnitIso' ι).hom)).symm ≪≫
    kernelIsoOfEq (unit_app_unit_comp ι)

end ArithCoh.DRR.Divisor
