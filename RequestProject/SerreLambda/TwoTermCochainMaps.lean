module

public import RequestProject.SerreLambda.TwoTermCochainMapsCore

public import RequestProject.SerreLambda.FullCechTruncation

/-! Packaging the existing two-term maps as actual maps of cochain complexes. -/
@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex ZeroObject

namespace ArithCoh.SerreLambda

section CechComparison

open TopologicalSpace ArithCoh.PNSerre ArithCoh.SheafCoh ArithCoh.SheafCech

variable {X : TopCat.{0}} {ι : Type} [LinearOrder ι]
  {R : Type} [CommRing R]
  {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
  (ρ : SheafRAction R F) (O : OpenSys X ι)

/-- The kernel identification used by the existing degree-zero sheaf comparison. -/
def fullCechTruncationKernelEquiv :
    TwoTermH0 (baseCechBoundary ρ O 1) ≃ₗ[R] baseCechCycles ρ O 1 :=
  LinearEquiv.ofEq _ _ (LinearMap.ker_codRestrict _ _ _)

def fullCechH0Data : ((sheafCechComplex ρ O).sc' 0 0 1).LeftHomologyData :=
  ShortComplex.LeftHomologyData.ofIsLimitKernelFork _
    (by simp [HomologicalComplex.sc', sheafCechComplex, systemCechComplex, CochainComplex.of])
    (ModuleCat.kernelCone (ModuleCat.ofHom (concentratedDifferential (baseCechSystem ρ O) 1)))
    (ModuleCat.kernelIsLimit _)

/-- The actual inclusion induces exactly the kernel identification already used in H⁰. -/
def fullCechTruncationH0MapData :
    ShortComplex.LeftHomologyMapData
      ((shortComplexFunctor' (ModuleCat R) (ComplexShape.up ℕ) 0 0 1).map
        (fullCechTruncationInclusion ρ O))
      (twoTermCochainH0Data (baseCechBoundary ρ O 1)) (fullCechH0Data ρ O) where
  φK := (fullCechTruncationKernelEquiv ρ O).toModuleIso.hom
  φH := (fullCechTruncationKernelEquiv ρ O).toModuleIso.hom
  commi := by rfl
  commf' := by simp [twoTermCochainH0Data, fullCechH0Data]
  commπ := by simp [twoTermCochainH0Data, fullCechH0Data]

@[simp] theorem fullCechTruncationH0MapData_hom :
    (fullCechTruncationH0MapData ρ O).φH.hom =
      (fullCechTruncationKernelEquiv ρ O).toLinearMap := rfl

@[simp] theorem fullCechTruncationH1MapData_hom :
    (fullCechTruncationH1MapData ρ O).φH.hom = LinearMap.id := rfl

end CechComparison

end ArithCoh.SerreLambda

