module

public import RequestProject.Mumford.AtlasFiniteTensor
public import RequestProject.Mumford.NatZTensorComparison
public import RequestProject.Mumford.CurveTensorTotalIso
public import RequestProject.Mumford.ProductCechTermIso

/-! Actual finite three-term tensor models compare to the original geometric
rectangle total. All comparison maps are constructed, and degree two is retained. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda

namespace ArithCoh.Mumford.AtlasTensorRectangle
open AtlasFiniteModel

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules)
  (U : FiniteAffineCover C.X) [LinearOrder U.ι] [Fintype U.ι]
  (M : FiniteProjectiveModel (𝓞 K) (atlasTruncation C L U))

/-- The actual natural-degree tensor of both model maps is a quasi-isomorphism. -/
theorem atlasModelTensorToFull_quasiIso (hL : LocallyRankOne L)
    (A : LineBundleAtlas L U) : QuasiIso (atlasModelTensorToFull C L U M) := by
  exact (NatZTensorComparison.tensorHom_quasiIso_iff
    (atlasModelToFull C L U M) (atlasModelToFull C L U M)).mp
      (AtlasFiniteTensor.atlasModelTensorToFullZ_quasiIso C L U M hL A)

variable {P : Scheme.{0}} (a b : P ⟶ C.X) (h : IsPullback a b C.f C.f)

/-- The original native signed finite tensor complex maps to the same actual
product rectangle total. Its degree-two differential is the original one. -/
def finiteTensorToRectangle : CurveTensorComplex.tensorSquareCochain M.d ⟶
    ProductCechComparison.rectangleTotal C.f a b L L U U :=
  (CurveTensorTotalIso.tensorTotalIso M.d).inv ≫ atlasModelTensorToFull C L U M ≫
    ProductCechComparison.productCechComparison C.f C.f a b h.w L L U U

include h in
theorem finiteTensorToRectangle_quasiIso (hL : LocallyRankOne L)
    (A : LineBundleAtlas L U) : QuasiIso (finiteTensorToRectangle C L U M a b h) := by
  letI := ArithCoh.ClosedImmersion.arithmeticCurve_isSeparated C
  letI := atlasModelTensorToFull_quasiIso C L U M hL A
  letI := ProductCechTermIso.productCechComparison_isIso C.f C.f a b h L L U U A A
  exact quasiIso_comp _ _

/-- The finite model itself is produced from actual arithmetic curve cohomology. -/
theorem exists_finiteTensorToRectangle (hL : LocallyRankOne L)
    (A : LineBundleAtlas L U) :
    ∃ M : FiniteProjectiveModel (𝓞 K) (atlasTruncation C L U),
      QuasiIso (finiteTensorToRectangle C L U M a b h) :=
  ⟨atlasFiniteModel C L U hL A,
    finiteTensorToRectangle_quasiIso C L U (atlasFiniteModel C L U hL A) a b h hL A⟩

end ArithCoh.Mumford.AtlasTensorRectangle
