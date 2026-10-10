module

public import RequestProject.Mumford.SurfaceFiniteCochain
public import RequestProject.Mumford.SurfaceDeterminantInsertion
public import RequestProject.SerreLambda.ArithmeticSerreDeterminant

/-! Actual finite surface models supply their genuine integral determinant
lattices internally. No determinant frames or comparison maps are input. -/

@[expose] public section
noncomputable section
open CategoryTheory
open ArithCoh.SerreLambda

namespace ArithCoh.Mumford.SurfaceFiniteDeterminantModel
open SurfaceFiniteModel SurfaceFiniteCochain SurfaceDeterminantInsertion

universe u
variable {R K C0 C1 C2 : Type u} [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  [AddCommGroup C2] [Module R C2]
  (d0 : C0 →ₗ[R] C1) (d1 : C1 →ₗ[R] C2) (hd : d1 ∘ₗ d0 = 0)

/-- Every actual finite model produces its actual image determinant lattice
in all three degrees, retaining its original maps and final term. -/
def integralSurfaceModel (M : FiniteThreeTermModel d0 d1 hd) :
    IntegralSurfaceModel.{u,u,u} R K where
  term0 := ModuleCat.of R M.P0
  term1 := ModuleCat.of R M.P1
  term2 := ModuleCat.of R M.P2
  differential := M.differential01
  differential12 := M.differential12
  square_zero := M.square_zero
  frame0 := integralDeterminantData R K M.P0
  frame1 := integralDeterminantData R K M.P1
  frame2 := integralDeterminantData R K M.P2
  finite0 := inferInstance
  finite1 := inferInstance
  finite2 := inferInstance
  projective0 := inferInstance
  projective1 := inferInstance
  projective2 := inferInstance

def integralSurfaceCochain (M : IntegralSurfaceModel.{u,u,u} R K) :
    CochainComplex (ModuleCat.{u} R) ℕ :=
  threeTermCochain M.differential M.differential12 M.square_zero

/-- The determinant model retains the actual categorical comparison. -/
def integralSurfaceModelMap (M : FiniteThreeTermModel d0 d1 hd) :
    integralSurfaceCochain (integralSurfaceModel (K := K) d0 d1 hd M) ⟶
      threeTermCochain d0 d1 hd :=
  finiteModelCochainMap d0 d1 hd M

theorem integralSurfaceModelMap_quasiIso (M : FiniteThreeTermModel d0 d1 hd) :
    QuasiIso (integralSurfaceModelMap (K := K) d0 d1 hd M) :=
  finiteModelCochainMap_quasiIso d0 d1 hd M

/-- Only actual finite cohomology and torsion-free H0 remain as inputs. -/
theorem exists_integralSurfaceModel
    (h0fin : Module.Finite R (LinearMap.ker (cyclesBoundary d0 d1 hd)))
    (h0tf : Module.IsTorsionFree R (LinearMap.ker (cyclesBoundary d0 d1 hd)))
    (h1fin : Module.Finite R
      (LinearMap.ker d1 ⧸ LinearMap.range (cyclesBoundary d0 d1 hd)))
    (h2fin : Module.Finite R (C2 ⧸ LinearMap.range d1)) :
    ∃ M : IntegralSurfaceModel.{u,u,u} R K,
      ∃ f : integralSurfaceCochain M ⟶ threeTermCochain d0 d1 hd, QuasiIso f := by
  obtain ⟨M⟩ := exists_finiteThreeTermModel d0 d1 hd h0fin h0tf h1fin h2fin
  exact ⟨integralSurfaceModel d0 d1 hd M, integralSurfaceModelMap d0 d1 hd M,
    integralSurfaceModelMap_quasiIso d0 d1 hd M⟩

end ArithCoh.Mumford.SurfaceFiniteDeterminantModel
