module

public import RequestProject.Mumford.OriginalCartierLineH0Presentation
public import RequestProject.RelativeCanonical.TensorLocalFramesCore

/-! UNCOMPILED. The actual tensor square uses the very same original line atlas.
No tensor chart isomorphism, transition square or H0 comparison is supplied. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Geom ArithCoh.DRR.Divisor
namespace ArithCoh.Mumford.OriginalS6Divisor
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)

/-- The tensor square cocycle is pulled back from the same actual line frame twice. -/
def originalCartierLineSquaredCocycle (N : C.X.Modules) (hN : LocallyRankOne N) :=
  pullbackCocycle E.ι
    (productChartCocycle
      (lineFrameCocycle (originalLineAffineFrames C N hN).U
        (originalLineAffineFrames C N hN).A)
      (lineFrameCocycle (originalLineAffineFrames C N hN).U
        (originalLineAffineFrames C N hN).A))

/-- The actual squared sheaf chart, built using native tensor and pullback functors. -/
def originalCartierLineSquaredChartIso (N : C.X.Modules) (hN : LocallyRankOne N) :
    (Scheme.Modules.pullback E.ι).obj (sheafTensor N N) ≅
      chartModule (fun i => E.ι ⁻¹ᵁ (originalLineAffineFrames C N hN).U i)
        (originalCartierLineSquaredCocycle C E N hN) := by
  let a := originalLineAffineFrames C N hN
  let g := lineFrameCocycle a.U a.A
  let f := lineFrameIso a.U a.A a.cover
  exact (Scheme.Modules.pullback E.ι).mapIso
    (sheafTensorIso f.symm f.symm ≪≫ chartTensorIso (fun _ _ => rfl) a.cover) ≪≫
    pullbackChartIso E.ι (productChartCocycle g g) a.cover

/-- The original and squared chart transitions obey the literal square equation. -/
theorem originalCartierLineSquaredCocycle_transition
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (i j : (originalLineAffineFrames C N hN).ι) :
    (originalCartierLineSquaredCocycle C E N hN).transition i j =
      (originalCartierLineCocycle C E N hN).transition i j *
        (originalCartierLineCocycle C E N hN).transition i j :=
  pullbackCocycle_product_transition E.ι
    (lineFrameCocycle (originalLineAffineFrames C N hN).U
      (originalLineAffineFrames C N hN).A)
    (lineFrameCocycle (originalLineAffineFrames C N hN).U
      (originalLineAffineFrames C N hN).A) i j

local instance : Algebra (𝓞 K) Γ(E.D, ⊤) :=
  (baseHom (E.ι ≫ C.f)).toAlgebra
attribute [local instance] RestrictScalars.moduleOrig

/-- Native H0 coordinates of the actual squared sheaf in the same atlas. -/
def originalConstructedCartierSquareH0Coordinates (N : C.X.Modules) (hN : LocallyRankOne N) :
    HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj (sheafTensor N N)) 0 ≃ₗ[𝓞 K]
      RestrictScalars (𝓞 K) Γ(E.D, ⊤)
        Γ(chartModule (fun i => E.ι ⁻¹ᵁ (originalLineAffineFrames C N hN).U i)
          (originalCartierLineSquaredCocycle C E N hN), ⊤) :=
  quotientH0ToChartSections C E (sheafTensor N N)
    (originalCartierLineSquaredCocycle C E N hN)
    (originalCartierLineSquaredChartIso C E N hN)

/-- Its intrinsic square is proved for the constructed native H0 map. -/
theorem originalConstructedCartierSquareH0Coordinates_eq_intrinsic
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    originalConstructedCartierSquareH0Coordinates C E N hN =
      (quotientH0ToSections C E (sheafTensor N N)).trans
        ((originalRestrictedIntrinsicChartEquiv (R := 𝓞 K)
          (originalCartierLineSquaredChartIso C E N hN)).restrictScalars (𝓞 K)) :=
  quotientH0ToChartSections_eq_intrinsic C E (sheafTensor N N)
    (originalCartierLineSquaredCocycle C E N hN)
    (originalCartierLineSquaredChartIso C E N hN)

end ArithCoh.Mumford.OriginalS6Divisor
