import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackComposite

/-! The actual affine-open realization of pullback on coefficient modules.
The chart square is proved from SpecMap_appLE_fromSpec. Its pullback and
restriction comparisons are the canonical ones. Quasicoherence is required
only for the actual restricted sheaf on the original affine chart.
The geometric restriction construction generalizes the checked
complexLineChartRestrictionIso, without any complex-fibre-specific imports. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean.H1BaseChange
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (N : Y.Modules)
  (U : Y.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U))

/-- The original section module of an affine open is the global-section
module of its canonical Spec restriction, with its original ring action. -/
def affineOpenSectionsIso :
    (moduleSpecΓFunctor (R := Γ(Y, U))).obj (N.restrict hU.fromSpec) ≅
      ModuleCat.of Γ(Y, U) Γ(N, U) :=
  (moduleSpecΓFunctor (R := Γ(Y, U))).mapIso
      ((Scheme.Modules.restrictFunctorComp hU.isoSpec.inv U.ι).app N) ≪≫
    originalAffineSectionsLinearIso N U hU

/-- The canonical affine chart square retains the actual section-ring map. -/
theorem affineOpenPullback_square :
    hV.fromSpec ≫ f = Spec.map (f.app U) ≫ hU.fromSpec := by
  simpa only [Scheme.Hom.appLE_eq_app] using
    (IsAffineOpen.SpecMap_appLE_fromSpec f hU hV le_rfl).symm

/-- Restricting the original pullback is pullback along the original affine
section map. The five canonical components have separately fixed endpoints. -/
def affineOpenPullbackRestrictionIso :
    AffineOpenPullbackStages.source f N U hU hV ≅
      AffineOpenPullbackStages.target f N U hU hV :=
  AffineOpenPullbackStages.composite f N U hU hV
    (affineOpenPullback_square f U hU hV)

/-- Actual affine pullback sections, before identifying the base-changed
chart ring with a tensor product. The extension map is literally f.app U. -/
def affineOpenPullbackSectionsIso [(N.restrict hU.fromSpec).IsQuasicoherent] :
    (ModuleCat.extendScalars (f.app U).hom).obj (ModuleCat.of Γ(Y, U) Γ(N, U)) ≅
      ModuleCat.of Γ(X, f ⁻¹ᵁ U) Γ((Scheme.Modules.pullback f).obj N, f ⁻¹ᵁ U) :=
  (ModuleCat.extendScalars (f.app U).hom).mapIso (affineOpenSectionsIso N U hU).symm ≪≫
    affinePullbackSectionsIso (f.app U) (N.restrict hU.fromSpec) ≪≫
    (moduleSpecΓFunctor (R := Γ(X, f ⁻¹ᵁ U))).mapIso
      (affineOpenPullbackRestrictionIso f N U hU hV).symm ≪≫
    affineOpenSectionsIso ((Scheme.Modules.pullback f).obj N) (f ⁻¹ᵁ U) hV

end ArithCoh.Archimedean.H1BaseChange
