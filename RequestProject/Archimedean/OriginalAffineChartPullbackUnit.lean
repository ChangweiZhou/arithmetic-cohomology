import RequestProject.Archimedean.OriginalLocalPullbackSquareUnit
import RequestProject.RelativeCanonical.AffinePullback
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! The unit square for the original affine closed-immersion chart. The
commuting geometric square is derived from its original structure map, and
the scalar-extension comparison is the canonical affine pullback comparison. -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean
universe u
variable {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
  (U : Y.Opens) (hU : IsAffineOpen U)

theorem originalClosedAffineChartSquare :
    (hU.preimage i).fromSpec ≫ i = Spec.map (i.app U) ≫ hU.fromSpec := by
  simpa only [Scheme.Hom.appLE_eq_app] using
    (IsAffineOpen.SpecMap_appLE_fromSpec i hU (hU.preimage i) le_rfl).symm

variable (M : Y.Modules) (N : ModuleCat Γ(Y, U))
  (e : M.restrict hU.fromSpec ≅ tilde N)

theorem originalAffineChartPullback_unit :
    let g := (hU.preimage i).fromSpec
    let j := hU.fromSpec
    let f := Spec.map (i.app U)
    let h := originalClosedAffineChartSquare i U hU
    let Q := tilde ((ModuleCat.extendScalars (i.app U).hom).obj N)
    (Scheme.Modules.pullbackPushforwardAdjunction (g ≫ i)).unit.app M ≫
      (Scheme.Modules.pushforward (g ≫ i)).map
        ((Scheme.Modules.pullbackCongr h).hom.app M ≫
          (Scheme.Modules.pullbackComp f j).inv.app M ≫
          (Scheme.Modules.pullback f).map
            ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app M ≫ e.hom) ≫
          (affineTildePullbackIso (i.app U)).hom.app N) ≫
      (Scheme.Modules.pushforwardCongr h).hom.app Q =
    (Scheme.Modules.restrictAdjunction j).unit.app M ≫
      (Scheme.Modules.pushforward j).map
        (e.hom ≫ (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
          ((affineTildePullbackIso (i.app U)).hom.app N)) ≫
      (Scheme.Modules.pushforwardComp f j).hom.app Q := by
  exact originalLocalPullbackSquare_unit
    ((hU.preimage i).fromSpec ≫ i) (Spec.map (i.app U)) hU.fromSpec
    (originalClosedAffineChartSquare i U hU) M (tilde N)
    (tilde ((ModuleCat.extendScalars (i.app U).hom).obj N)) e.hom
    ((affineTildePullbackIso (i.app U)).hom.app N)

end ArithCoh.Archimedean
