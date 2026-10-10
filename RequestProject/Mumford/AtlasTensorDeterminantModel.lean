module

public import RequestProject.Mumford.AtlasTensorRectangle
public import RequestProject.Mumford.SurfaceFiniteDeterminantModel

/-! The actual finite arithmetic product tensor model supplies integral determinant frames. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda

namespace ArithCoh.Mumford.AtlasTensorDeterminantModel
open SurfaceDeterminantInsertion SurfaceFiniteDeterminantModel CurveTensorComplex AtlasFiniteModel

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules)
  (U : FiniteAffineCover C.X) [LinearOrder U.ι] [Fintype U.ι]
  (M : FiniteProjectiveModel (𝓞 K) (atlasTruncation C L U))

/-- All three actual projective terms and determinant image lattices are retained. -/
def tensorIntegralModel : IntegralSurfaceModel.{0,0,0} (𝓞 K) K where
  term0 := ModuleCat.of (𝓞 K) (DegreeZero (R := 𝓞 K) (V := M.P0))
  term1 := ModuleCat.of (𝓞 K) (DegreeOne (R := 𝓞 K) (V := M.P0) (W := M.P1))
  term2 := ModuleCat.of (𝓞 K) (DegreeTwo (R := 𝓞 K) (W := M.P1))
  differential := differentialZero M.d
  differential12 := differentialOne M.d
  square_zero := differential_squared M.d
  frame0 := integralDeterminantData (𝓞 K) K (DegreeZero (R := 𝓞 K) (V := M.P0))
  frame1 := integralDeterminantData (𝓞 K) K (DegreeOne (R := 𝓞 K) (V := M.P0) (W := M.P1))
  frame2 := integralDeterminantData (𝓞 K) K (DegreeTwo (R := 𝓞 K) (W := M.P1))
  finite0 := inferInstance
  finite1 := inferInstance
  finite2 := inferInstance
  projective0 := inferInstance
  projective1 := inferInstance
  projective2 := inferInstance

/-- The framed model is the original signed finite tensor complex. -/
def tensorIntegralCochainIso :
    integralSurfaceCochain (tensorIntegralModel C L U M) ≅ tensorSquareCochain M.d :=
  eqToIso (by rfl)

variable {P : Scheme.{0}} (a b : P ⟶ C.X) (h : IsPullback a b C.f C.f)

def tensorIntegralToRectangle :
    integralSurfaceCochain (tensorIntegralModel C L U M) ⟶
      ProductCechComparison.rectangleTotal C.f a b L L U U :=
  (tensorIntegralCochainIso C L U M).hom ≫ AtlasTensorRectangle.finiteTensorToRectangle C L U M a b h

include h in
theorem tensorIntegralToRectangle_quasiIso (hL : LocallyRankOne L) (A : LineBundleAtlas L U) :
    QuasiIso (tensorIntegralToRectangle C L U M a b h) := by
  letI := AtlasTensorRectangle.finiteTensorToRectangle_quasiIso C L U M a b h hL A
  exact quasiIso_comp _ _

include h in
/-- The actual curve cohomology produces the finite determinant model and the
comparison with the original geometric rectangle internally. -/
theorem exists_integralProductModel (hL : LocallyRankOne L) (A : LineBundleAtlas L U) :
    ∃ D : IntegralSurfaceModel.{0,0,0} (𝓞 K) K,
      ∃ u : integralSurfaceCochain D ⟶ ProductCechComparison.rectangleTotal C.f a b L L U U,
        QuasiIso u := by
  let M := atlasFiniteModel C L U hL A
  exact ⟨tensorIntegralModel C L U M, tensorIntegralToRectangle C L U M a b h,
    tensorIntegralToRectangle_quasiIso C L U M a b h hL A⟩

end ArithCoh.Mumford.AtlasTensorDeterminantModel
