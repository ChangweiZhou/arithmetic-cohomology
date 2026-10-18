import RequestProject.Archimedean.OriginalAffineChartOverBase
import RequestProject.Archimedean.OriginalClosedImmersionAffineExtension
import RequestProject.Archimedean.AffineOpenKaehlerTilde
import RequestProject.Archimedean.ExtensionAffineConormal

/-! The actual pulled-back ambient Kähler sheaf on the original source
chart is the cotangent-space module of the actual affine structural
surjection. Both chart/base compatibility and scalar extension are canonical. -/

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean
variable {k : Type} [CommRing k] {X Y : Scheme}
  (gY : Y ⟶ Spec (CommRingCat.of k))
  (gX : X ⟶ Spec (CommRingCat.of k)) (i : X ⟶ Y)
  (hi : i ≫ gY = gX) [IsClosedImmersion i]

def originalClosedAffineCotangentSpaceIso (U : Y.Opens) (hU : IsAffineOpen U) :
    letI := gY.sectionsAlgebra U
    letI := gX.sectionsAlgebra (i ⁻¹ᵁ U)
    ((Scheme.Modules.pullback i).obj gY.kaehler).restrict (hU.preimage i).fromSpec ≅
      tilde (ModuleCat.of Γ(X, i ⁻¹ᵁ U)
        (originalClosedImmersionAffineExtension gY gX i hi U hU).CotangentSpace) := by
  letI := gY.sectionsAlgebra U
  letI := gX.sectionsAlgebra (i ⁻¹ᵁ U)
  let P := originalClosedImmersionAffineExtension gY gX i hi U hU
  let g := (hU.preimage i).fromSpec
  have hsquare : g ≫ i = Spec.map (i.app U) ≫ hU.fromSpec := by
    simpa only [Scheme.Hom.appLE_eq_app] using
      (IsAffineOpen.SpecMap_appLE_fromSpec i hU (hU.preimage i) le_rfl).symm
  let e := affineOpenKaehlerTildeIso gY hU.fromSpec (originalAffineChart_over gY U hU)
  exact (Scheme.Modules.restrictFunctorIsoPullback g).app
      ((Scheme.Modules.pullback i).obj gY.kaehler) ≪≫
    (Scheme.Modules.pullbackComp g i).app gY.kaehler ≪≫
    (Scheme.Modules.pullbackCongr hsquare).app gY.kaehler ≪≫
    (Scheme.Modules.pullbackComp (Spec.map (i.app U)) hU.fromSpec).symm.app gY.kaehler ≪≫
    (Scheme.Modules.pullback (Spec.map (i.app U))).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).symm.app gY.kaehler ≪≫ e.symm) ≪≫
    (ArithCoh.RelativeCanonical.affineTildePullbackIso (i.app U)).app
      (ModuleCat.of Γ(Y, U) (KaehlerDifferential k Γ(Y, U))) ≪≫
    (tilde.functor Γ(X, i ⁻¹ᵁ U)).mapIso
      (algebraExtendScalarsTensorIso (R := P.Ring) (A := Γ(X, i ⁻¹ᵁ U))
        (ModuleCat.of P.Ring (KaehlerDifferential k P.Ring)))

end ArithCoh.Archimedean
