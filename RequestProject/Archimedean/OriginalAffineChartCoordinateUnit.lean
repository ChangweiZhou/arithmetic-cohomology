import RequestProject.Archimedean.OriginalAffineChartPullbackUnit
import RequestProject.Archimedean.OriginalLocalCoordinateSquareUnit

/-! The original pullback, restricted to its actual affine source chart,
with the literal unit formula in canonical scalar-extension coordinates. -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean
universe u
variable {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
  (U : Y.Opens) (hU : IsAffineOpen U)
  (M : Y.Modules) (N : ModuleCat Γ(Y, U))
  (e : M.restrict hU.fromSpec ≅ tilde N)

def originalAffineChartPullbackIso :
    ((Scheme.Modules.pullback i).obj M).restrict (hU.preimage i).fromSpec ≅
      tilde ((ModuleCat.extendScalars (i.app U).hom).obj N) :=
  originalLocalPullbackSquareIso i (hU.preimage i).fromSpec
    (Spec.map (i.app U)) hU.fromSpec (originalClosedAffineChartSquare i U hU)
    M (tilde N) (tilde ((ModuleCat.extendScalars (i.app U).hom).obj N)) e
    ((affineTildePullbackIso (i.app U)).app N)

theorem originalAffineChartCoordinate_unit :
    let g := (hU.preimage i).fromSpec
    let j := hU.fromSpec
    let f := Spec.map (i.app U)
    let Q := tilde ((ModuleCat.extendScalars (i.app U).hom).obj N)
    (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M ≫
      (Scheme.Modules.pushforward i).map
        ((Scheme.Modules.restrictAdjunction g).unit.app
            ((Scheme.Modules.pullback i).obj M) ≫
          (Scheme.Modules.pushforward g).map
            (originalAffineChartPullbackIso i U hU M N e).hom) ≫
      (Scheme.Modules.pushforwardComp g i).hom.app Q ≫
      (Scheme.Modules.pushforwardCongr (originalClosedAffineChartSquare i U hU)).hom.app Q =
    (Scheme.Modules.restrictAdjunction j).unit.app M ≫
      (Scheme.Modules.pushforward j).map
        (e.hom ≫ (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
          ((affineTildePullbackIso (i.app U)).hom.app N)) ≫
      (Scheme.Modules.pushforwardComp f j).hom.app Q := by
  exact originalLocalCoordinateSquare_unit i (hU.preimage i).fromSpec
    (Spec.map (i.app U)) hU.fromSpec (originalClosedAffineChartSquare i U hU)
    M (tilde N) (tilde ((ModuleCat.extendScalars (i.app U).hom).obj N)) e
    ((affineTildePullbackIso (i.app U)).app N)

end ArithCoh.Archimedean
