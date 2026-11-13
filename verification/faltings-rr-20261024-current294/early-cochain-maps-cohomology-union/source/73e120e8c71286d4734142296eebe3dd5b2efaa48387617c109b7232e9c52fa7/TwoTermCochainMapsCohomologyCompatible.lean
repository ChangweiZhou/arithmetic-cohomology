module

public import RequestProject.SerreLambda.FullCechTruncationCohomologyCompatible
public import RequestProject.Arith.TwoTermQuasiIsoCore

/-! Packaging the existing two-term maps as actual maps of cochain complexes. -/
@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex ZeroObject

namespace ArithCoh.SerreLambda

universe u
variable {R : Type u} [CommRing R]
  {P0 P1 Q0 Q1 : Type u} [AddCommGroup P0] [Module R P0]
  [AddCommGroup P1] [Module R P1] [AddCommGroup Q0] [Module R Q0]
  [AddCommGroup Q1] [Module R Q1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1}

def twoTermCochainMap (u : TwoTermHom dP dQ) : twoTermCochain dP ⟶ twoTermCochain dQ where
  f
    | 0 => ModuleCat.ofHom u.f0
    | 1 => ModuleCat.ofHom u.f1
    | _ + 2 => 0
  comm' i j hij := by
    obtain rfl : j = i + 1 := hij.symm
    cases i with
    | zero =>
      apply ModuleCat.hom_ext
      exact u.comm
    | succ i => simp [twoTermCochain, CochainComplex.of, twoTermCochainD]

def twoTermCochainH0Data (d : P0 →ₗ[R] P1) :
    ((twoTermCochain d).sc' 0 0 1).LeftHomologyData :=
  ShortComplex.LeftHomologyData.ofIsLimitKernelFork _
    (by simp [HomologicalComplex.sc', twoTermCochain, CochainComplex.of])
    (ModuleCat.kernelCone (ModuleCat.ofHom d)) (ModuleCat.kernelIsLimit _)

def twoTermCochainH1Data (d : P0 →ₗ[R] P1) :
    ((twoTermCochain d).sc' 0 1 2).LeftHomologyData :=
  ShortComplex.LeftHomologyData.ofIsColimitCokernelCofork _
    (by simp [HomologicalComplex.sc'])
    (ModuleCat.cokernelCocone (ModuleCat.ofHom d)) (ModuleCat.cokernelIsColimit _)

def twoTermCochainH0MapData (u : TwoTermHom dP dQ) :
    ShortComplex.LeftHomologyMapData
      ((shortComplexFunctor' (ModuleCat R) (ComplexShape.up ℕ) 0 0 1).map (twoTermCochainMap u))
      (twoTermCochainH0Data dP) (twoTermCochainH0Data dQ) where
  φK := ModuleCat.ofHom u.H0map
  φH := ModuleCat.ofHom u.H0map
  commi := by rfl
  commf' := by simp [twoTermCochainH0Data]
  commπ := by simp [twoTermCochainH0Data]

def twoTermCochainH1MapData (u : TwoTermHom dP dQ) :
    ShortComplex.LeftHomologyMapData
      ((shortComplexFunctor' (ModuleCat R) (ComplexShape.up ℕ) 0 1 2).map (twoTermCochainMap u))
      (twoTermCochainH1Data dP) (twoTermCochainH1Data dQ) where
  φK := ModuleCat.ofHom u.f1
  φH := ModuleCat.ofHom u.H1map
  commi := by simp [twoTermCochainH1Data, twoTermCochainMap]
  commf' := by
    apply ModuleCat.hom_ext
    exact u.comm.symm
  commπ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

/-- The existing kernel/cokernel condition is the categorical all-degree condition
on the same actual map after extension by zero. -/
theorem twoTermCochainMap_quasiIso (u : TwoTermHom dP dQ) (hu : IsQuasiIso u) :
    QuasiIso (twoTermCochainMap u) := by
  constructor
  intro q
  rcases q with _ | _ | q
  · rw [CochainComplex.quasiIsoAt₀_iff, (twoTermCochainH0MapData u).quasiIso_iff]
    exact (ConcreteCategory.isIso_iff_bijective _).mpr hu.1
  · rw [quasiIsoAt_iff' _ 0 1 2 (by simp) (by simp),
      (twoTermCochainH1MapData u).quasiIso_iff]
    exact (ConcreteCategory.isIso_iff_bijective _).mpr hu.2
  · apply (quasiIsoAt_iff_exactAt _ _ ?_).mpr
    · exact ShortComplex.exact_of_isZero_X₂ _ (isZero_zero (ModuleCat R))
    · exact ShortComplex.exact_of_isZero_X₂ _ (isZero_zero (ModuleCat R))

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
