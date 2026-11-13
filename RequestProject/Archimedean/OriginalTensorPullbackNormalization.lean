import RequestProject.DRR.Divisor.PullbackChartCore
import RequestProject.SerreLambda.SheafTensorFrameCoordinatesCore

/-!
# Tensor pullback in the original rank-one frames

The comparison is constructed from the actual pullback adjunction, the
original frame cocycles, and the actual sheafified tensor multiplication.
Its pure-tensor formula is proved for the adjunction-unit sections. The
cover and both original coordinate systems remain explicit throughout.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Curves ArithCoh.Geom ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open scoped TensorProduct

namespace ArithCoh.Archimedean.OriginalTensorPullbackNormalization

variable {X Y : Scheme.{0}} (f : Y ⟶ X)

/-- Sectionwise naturality of the actual pullback adjunction unit. -/
theorem pullbackUnit_naturality {F G : X.Modules} (q : F ⟶ G)
    (W : X.Opens) (x : Γ(F, W)) :
    ((Scheme.Modules.pullback f).map q).app (f ⁻¹ᵁ W)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).app W x) =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app G).app W
        (q.app W x) := by
  exact congrArg
    (fun p : F ⟶ (Scheme.Modules.pushforward f).obj
      ((Scheme.Modules.pullback f).obj G) => p.app W x)
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality q).symm

variable {ι : Type} {U : ι → X.Opens}

/-- The adjunction-defined chart comparison applies the actual scalar map
to every original chart coordinate, also on smaller opens. -/
theorem pullbackChartIso_unit_coordinate (g : ChartCocycle U)
    (hU : (⨆ i, U i) = ⊤) (i : ι) (W : X.Opens) (hW : W ≤ U i)
    (s : ChartSec U g W) :
    chartSections (pullbackCocycle f g) i (f.preimage_mono hW)
      ((pullbackChartIso f g hU).hom.app (f ⁻¹ᵁ W)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
          (chartModule U g)).app W s)) =
      f.app W (chartSections g i hW s) := by
  have h := congrArg
    (fun q : chartModule U g ⟶ (Scheme.Modules.pushforward f).obj
      (chartModule (fun j => f ⁻¹ᵁ U j) (pullbackCocycle f g)) => q.app W s)
    (unit_comp_pullbackChartHom f g hU)
  change (pullbackChartIso f g hU).hom.app (f ⁻¹ᵁ W)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        (chartModule U g)).app W s) = (pullbackChartAdj f g hU).app W s at h
  rw [h, pullbackChartAdj, chartMap_app_on_chart U g
    ((Scheme.Modules.pushforward f).obj
      (chartModule (fun j => f ⁻¹ᵁ U j) (pullbackCocycle f g))) hU
    (fun j => chartUnitFrame (pullbackCocycle f g) j)
    (pushforwardFrame_compat f g) i hW s]
  change chartSections (pullbackCocycle f g) i (f.preimage_mono hW)
    (f.app W (chartSections g i hW s) •
      chartRes (f.preimage_mono hW) (chartUnitFrame (pullbackCocycle f g) i)) = _
  rw [map_smul, chartSections_chartUnitFrame, smul_eq_mul, mul_one]

variable (U : ι → X.Opens) {F G : X.Modules}
    (A : ∀ i, ModuleTrivialOn F (U i))
    (B : ∀ i, ModuleTrivialOn G (U i)) (hU : (⨆ i, U i) = ⊤)

/-- Pullback of the original line, represented in its pulled-back original
frame cocycle. -/
def originalLinePullbackFrameIso :
    (Scheme.Modules.pullback f).obj F ≅
      chartModule (fun i => f ⁻¹ᵁ U i) (pullbackCocycle f (lineFrameCocycle U A)) :=
  (Scheme.Modules.pullback f).mapIso (lineFrameIso U A hU).symm ≪≫
    pullbackChartIso f (lineFrameCocycle U A) hU

/-- The pulled-back frame records the scalar extension of the original
coordinate, with its normalization fixed by the adjunction unit. -/
theorem originalLinePullbackFrameIso_unit_coordinate
    (i : ι) (W : X.Opens) (hW : W ≤ U i) (x : Γ(F, W)) :
    chartSections (pullbackCocycle f (lineFrameCocycle U A)) i
      (f.preimage_mono hW)
      ((originalLinePullbackFrameIso f U A hU).hom.app (f ⁻¹ᵁ W)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).app W x)) =
      f.app W ((A i).e W hW x) := by
  change chartSections (pullbackCocycle f (lineFrameCocycle U A)) i
    (f.preimage_mono hW)
    ((pullbackChartIso f (lineFrameCocycle U A) hU).hom.app (f ⁻¹ᵁ W)
      (((Scheme.Modules.pullback f).map (lineFrameIso U A hU).inv).app (f ⁻¹ᵁ W)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).app W x))) = _
  rw [pullbackUnit_naturality,
    pullbackChartIso_unit_coordinate f (lineFrameCocycle U A) hU i W hW,
    lineFrameIso_inv_coordinates]

/-- Tensor the two pulled-back original frames and multiply their actual
chart sections. -/
def originalPulledTensorFrameIso :
    sheafTensor ((Scheme.Modules.pullback f).obj F) ((Scheme.Modules.pullback f).obj G) ≅
      chartModule (fun i => f ⁻¹ᵁ U i)
        (pullbackCocycle f (productChartCocycle (lineFrameCocycle U A)
          (lineFrameCocycle U B))) :=
  sheafTensorIso (originalLinePullbackFrameIso f U A hU)
      (originalLinePullbackFrameIso f U B hU) ≪≫
    chartTensorIso
      (pullbackCocycle_product_transition f (lineFrameCocycle U A) (lineFrameCocycle U B))
      (ArithCoh.DRR.Divisor.preimage_iSup_eq_top f hU)

/-- The actual tensor-pullback comparison, constructed without a supplied
tensor compatibility isomorphism or normalization premise. -/
def originalTensorPullbackIso :
    (Scheme.Modules.pullback f).obj (sheafTensor F G) ≅
      sheafTensor ((Scheme.Modules.pullback f).obj F) ((Scheme.Modules.pullback f).obj G) :=
  (Scheme.Modules.pullback f).mapIso (tensorLineFrameIso U A B hU) ≪≫
    pullbackChartIso f
      (productChartCocycle (lineFrameCocycle U A) (lineFrameCocycle U B)) hU ≪≫
    (originalPulledTensorFrameIso f U A B hU).symm

/-- Pure tensors of original sections are carried to pure tensors of their
actual adjunction-unit pullbacks. The equality is derived from the original
coordinates and the ring-homomorphism multiplication law. -/
theorem originalTensorPullbackIso_unit_tmul
    (i : ι) (W : X.Opens) (hW : W ≤ U i) (x : Γ(F, W)) (y : Γ(G, W)) :
    (originalTensorPullbackIso f U A B hU).hom.app (f ⁻¹ᵁ W)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        (sheafTensor F G)).app W
        (sheafTensorSection F G W (x ⊗ₜ[Γ(X, W)] y))) =
      sheafTensorSection ((Scheme.Modules.pullback f).obj F)
        ((Scheme.Modules.pullback f).obj G) (f ⁻¹ᵁ W)
        ((((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).app W x)
          ⊗ₜ[Γ(Y, f ⁻¹ᵁ W)]
         (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app G).app W y)) := by
  let E := originalPulledTensorFrameIso f U A B hU
  let P := (Scheme.Modules.pullback f).mapIso (tensorLineFrameIso U A B hU) ≪≫
    pullbackChartIso f
      (productChartCocycle (lineFrameCocycle U A) (lineFrameCocycle U B)) hU
  apply (ConcreteCategory.bijective_of_isIso (E.hom.app (f ⁻¹ᵁ W))).1
  change E.hom.app (f ⁻¹ᵁ W)
      (E.inv.app (f ⁻¹ᵁ W) (P.hom.app (f ⁻¹ᵁ W)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
          (sheafTensor F G)).app W
          (sheafTensorSection F G W (x ⊗ₜ[Γ(X, W)] y))))) = _
  have hE (z : Γ(chartModule (fun j => f ⁻¹ᵁ U j)
      (pullbackCocycle f (productChartCocycle (lineFrameCocycle U A)
        (lineFrameCocycle U B))), f ⁻¹ᵁ W)) :
      E.hom.app (f ⁻¹ᵁ W) (E.inv.app (f ⁻¹ᵁ W) z) = z := by
    exact congrArg (fun q => q.app (f ⁻¹ᵁ W) z) E.inv_hom_id
  rw [hE]
  apply (chartSections
    (pullbackCocycle f (productChartCocycle (lineFrameCocycle U A)
      (lineFrameCocycle U B))) i (f.preimage_mono hW)).injective
  change chartSections
    (pullbackCocycle f (productChartCocycle (lineFrameCocycle U A)
      (lineFrameCocycle U B))) i (f.preimage_mono hW)
    ((pullbackChartIso f
      (productChartCocycle (lineFrameCocycle U A) (lineFrameCocycle U B)) hU).hom.app
      (f ⁻¹ᵁ W)
      (((Scheme.Modules.pullback f).map (tensorLineFrameIso U A B hU).hom).app
        (f ⁻¹ᵁ W)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
          (sheafTensor F G)).app W
          (sheafTensorSection F G W (x ⊗ₜ[Γ(X, W)] y))))) = _
  rw [pullbackUnit_naturality,
    pullbackChartIso_unit_coordinate f
      (productChartCocycle (lineFrameCocycle U A) (lineFrameCocycle U B)) hU i W hW]
  change f.app W (tensorLineCoordinate U A B hU i W hW
      (sheafTensorSection F G W (x ⊗ₜ[Γ(X, W)] y))) =
    chartSections
      (pullbackCocycle f (productChartCocycle (lineFrameCocycle U A)
        (lineFrameCocycle U B))) i (f.preimage_mono hW)
      ((chartTensorIso
        (pullbackCocycle_product_transition f (lineFrameCocycle U A)
          (lineFrameCocycle U B))
        (ArithCoh.DRR.Divisor.preimage_iSup_eq_top f hU)).hom.app (f ⁻¹ᵁ W)
        ((sheafTensorMap (originalLinePullbackFrameIso f U A hU).hom
          (originalLinePullbackFrameIso f U B hU).hom).app (f ⁻¹ᵁ W)
          (sheafTensorSection ((Scheme.Modules.pullback f).obj F)
            ((Scheme.Modules.pullback f).obj G) (f ⁻¹ᵁ W)
            ((((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).app W x)
              ⊗ₜ[Γ(Y, f ⁻¹ᵁ W)]
             (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app G).app W y)))))
  rw [tensorLineCoordinate_tmul U A B hU i W hW x y, map_mul,
    sheafTensorSection_map, chartTensorIso_section]
  simp only [chartSections_apply, chartSecMul_apply, map_mul]
  change f.app W ((A i).e W hW x) * f.app W ((B i).e W hW y) =
    chartSections (pullbackCocycle f (lineFrameCocycle U A)) i (f.preimage_mono hW)
      ((originalLinePullbackFrameIso f U A hU).hom.app (f ⁻¹ᵁ W)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).app W x)) *
    chartSections (pullbackCocycle f (lineFrameCocycle U B)) i (f.preimage_mono hW)
      ((originalLinePullbackFrameIso f U B hU).hom.app (f ⁻¹ᵁ W)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app G).app W y))
  rw [originalLinePullbackFrameIso_unit_coordinate f U A hU i W hW x,
    originalLinePullbackFrameIso_unit_coordinate f U B hU i W hW y]

end ArithCoh.Archimedean.OriginalTensorPullbackNormalization
