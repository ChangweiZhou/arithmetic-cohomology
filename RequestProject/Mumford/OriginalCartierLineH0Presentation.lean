module

public import RequestProject.Mumford.OriginalS6DivisorH0ChartCore
public import RequestProject.DRR.Divisor.AffineCommonFramesCore
public import RequestProject.RelativeCanonical.LineRepresentationCore
public import RequestProject.DRR.Divisor.PullbackChartCore

/-! UNCOMPILED candidate. The original line and its given local rank-one property
produce a finite affine chart and its native Cartier H0 coordinates. No chart
comparison or coordinate square is supplied. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Geom ArithCoh.DRR.Divisor
namespace ArithCoh.Mumford.OriginalS6Divisor
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)

/-- Actual finite affine frames, chosen from the original rank-one sheaf. -/
def originalLineAffineFrames (N : C.X.Modules) (hN : LocallyRankOne N) :
    AffineCommonFrames N N := by
  haveI := C.toProjectiveFlatRelativeCurve.proper
  letI : CompactSpace C.X := QuasiCompact.compactSpace_of_compactSpace C.f
  exact affineCommonFrames N N hN hN

/-- The pulled-back cocycle of the actual original line frames. -/
def originalCartierLineCocycle (N : C.X.Modules) (hN : LocallyRankOne N) :=
  pullbackCocycle E.ι
    (lineFrameCocycle (originalLineAffineFrames C N hN).U
      (originalLineAffineFrames C N hN).A)

/-- The genuine Cartier sheaf chart is produced from the line, rather than given. -/
def originalCartierLineChartIso (N : C.X.Modules) (hN : LocallyRankOne N) :
    (Scheme.Modules.pullback E.ι).obj N ≅
      chartModule (fun i => E.ι ⁻¹ᵁ (originalLineAffineFrames C N hN).U i)
        (originalCartierLineCocycle C E N hN) :=
  (Scheme.Modules.pullback E.ι).mapIso
    (lineFrameIso (originalLineAffineFrames C N hN).U
      (originalLineAffineFrames C N hN).A
      (originalLineAffineFrames C N hN).cover).symm ≪≫
    pullbackChartIso E.ι
      (lineFrameCocycle (originalLineAffineFrames C N hN).U
        (originalLineAffineFrames C N hN).A)
      (originalLineAffineFrames C N hN).cover

local instance : Algebra (𝓞 K) Γ(E.D, ⊤) :=
  (baseHom (E.ι ≫ C.f)).toAlgebra
attribute [local instance] RestrictScalars.moduleOrig

/-- Original native H0 coordinates in the produced geometric Cartier chart. -/
def originalConstructedCartierH0Coordinates (N : C.X.Modules) (hN : LocallyRankOne N) :
    HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0 ≃ₗ[𝓞 K]
      RestrictScalars (𝓞 K) Γ(E.D, ⊤)
        Γ(chartModule (fun i => E.ι ⁻¹ᵁ (originalLineAffineFrames C N hN).U i)
          (originalCartierLineCocycle C E N hN), ⊤) :=
  quotientH0ToChartSections C E N (originalCartierLineCocycle C E N hN)
    (originalCartierLineChartIso C E N hN)

/-- The constructed native cohomology map has the literal intrinsic section square. -/
theorem originalConstructedCartierH0Coordinates_eq_intrinsic
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    originalConstructedCartierH0Coordinates C E N hN =
      (quotientH0ToSections C E N).trans
        ((originalRestrictedIntrinsicChartEquiv (R := 𝓞 K)
          (originalCartierLineChartIso C E N hN)).restrictScalars (𝓞 K)) :=
  quotientH0ToChartSections_eq_intrinsic C E N
    (originalCartierLineCocycle C E N hN) (originalCartierLineChartIso C E N hN)

end ArithCoh.Mumford.OriginalS6Divisor
