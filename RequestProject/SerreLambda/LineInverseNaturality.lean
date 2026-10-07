module

public import RequestProject.SerreLambda.LineInversePairing

/-! Source morphisms act contravariantly on the independently constructed
inverse lines. The evaluation pairing is the original positive/inverse chart
multiplication, and the resulting map has its exact original-frame scalar. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.RelativeCanonical ArithCoh.Geom ArithCoh.Curves

namespace ArithCoh.SerreLambda

variable {X : Scheme.{0}}

/-- Naturality of the original module-sheaf section map, with no chosen frames. -/
theorem inverseLineHom_restrict {F G : X.Modules} (f : F ⟶ G)
    {W W' : X.Opens} (h : W' ≤ W) (s : Γ(F, W)) :
    moduleRes G h (f.app W s) = f.app W' (moduleRes F h s) :=
  (ConcreteCategory.congr_hom (f.mapPresheaf.naturality (homOfLE h).op) s).symm

section ChartPairing
variable {L : X.Modules} {ι : Type} (U : ι → X.Opens)
  (A : ∀ i, ModuleTrivialOn L (U i)) (hU : (⨆ i, U i) = ⊤)

/-- The actual trivial-cocycle isomorphism returns the original local scalar. -/
theorem chartOneIso_hom_coordinates (i : ι) (W : X.Opens) (hW : W ≤ U i)
    (z : ChartSec U (chartCocycleOne U) W) :
    (chartOneIso U (chartCocycleOne U) (fun _ _ => rfl) hU).hom.app W z =
      chartSections (chartCocycleOne U) i hW z := by
  let e := chartOneIso U (chartCocycleOne U) (fun _ _ => rfl) hU
  have hz := congrArg
    (fun f : chartModule U (chartCocycleOne U) ⟶ chartModule U (chartCocycleOne U) =>
      f.app W z) e.hom_inv_id
  change chartOfFun U (chartCocycleOne U) (fun _ _ => rfl) W (e.hom.app W z) = z at hz
  have hc := congrArg (chartSections (chartCocycleOne U) i hW) hz
  simpa only [chartSections_apply, chartOfFun_apply, resO_resO, resO_refl] using hc

/-- The original positive-line representation retains its original scalar
coordinate when inverted. -/
theorem lineFrameIso_inv_coordinates (i : ι) (W : X.Opens) (hW : W ≤ U i)
    (x : Γ(L, W)) :
    chartSections (lineFrameCocycle U A) i hW ((lineFrameIso U A hU).inv.app W x) =
      (A i).e W hW x := by
  have h := lineFrameMap_coordinates U A hU i W hW
    ((lineFrameIso U A hU).inv.app W x)
  have hx := congrArg (fun f : L ⟶ L => f.app W x)
    (lineFrameIso U A hU).inv_hom_id
  change (lineFrameMap U A hU).app W ((lineFrameIso U A hU).inv.app W x) = x at hx
  rw [hx] at h
  exact h.symm

/-- Actual chart evaluation of the original line with its original inverse.
This uses the same positive representation, chart multiplication, and
trivial-cocycle isomorphism as `lineInverseEvaluationIso`. -/
def inverseLineSectionPairing : LineSectionPairing L (lineInverseOfFrames U A) where
  app W := by
    let toChart : Γ(L, W) →ₗ[Γ(X, W)] ChartSec U (lineFrameCocycle U A) W :=
      ((lineFrameIso U A hU).inv.val.app (op W)).hom
    let fromChart : ChartSec U (chartCocycleOne U) W →ₗ[Γ(X, W)] Γ(X, W) :=
      ((chartOneIso U (chartCocycleOne U) (fun _ _ => rfl) hU).hom.val.app (op W)).hom
    exact ((chartSecMulLinear (g := lineFrameCocycle U A)
      (g' := inverseLineFrameCocycle U A) (g'' := chartCocycleOne U)
      (fun i j => (lineFrameCocycle_inverse_transition U A i j).symm) W).comp
        toChart).compr₂ fromChart
  res W W' h x y := by
    have hres (g : ChartCocycle U) (z : ChartSec U g W) :
        moduleRes (chartModule U g) h z = chartRes h z := rfl
    change moduleRes (SheafOfModules.unit X.ringCatSheaf) h
      ((chartOneIso U (chartCocycleOne U) (fun _ _ => rfl) hU).hom.app W
        (chartSecMul (g := lineFrameCocycle U A)
          (g' := inverseLineFrameCocycle U A) (g'' := chartCocycleOne U)
          (fun i j => (lineFrameCocycle_inverse_transition U A i j).symm)
          ((lineFrameIso U A hU).inv.app W x) y)) = _
    rw [inverseLineHom_restrict, hres, chartSecMul_res]
    rw [← hres (lineFrameCocycle U A), inverseLineHom_restrict]
    rfl

/-- Original local evaluation is literal coordinate multiplication, with no
unit ambiguity. -/
theorem inverseLineSectionPairing_coordinates (i : ι) (W : X.Opens) (hW : W ≤ U i)
    (x : Γ(L, W)) (y : Γ(lineInverseOfFrames U A, W)) :
    (inverseLineSectionPairing U A hU).app W x y =
      (A i).e W hW x * chartSections (inverseLineFrameCocycle U A) i hW y := by
  change (chartOneIso U (chartCocycleOne U) (fun _ _ => rfl) hU).hom.app W
    (chartSecMul (g := lineFrameCocycle U A)
      (g' := inverseLineFrameCocycle U A) (g'' := chartCocycleOne U)
      (fun i j => (lineFrameCocycle_inverse_transition U A i j).symm)
      ((lineFrameIso U A hU).inv.app W x) y) = _
  rw [chartOneIso_hom_coordinates U hU i W hW]
  change resO (le_inf le_rfl hW)
      (((lineFrameIso U A hU).inv.app W x).1 i * y.1 i) = _
  rw [map_mul]
  change chartSections (lineFrameCocycle U A) i hW
      ((lineFrameIso U A hU).inv.app W x) *
        chartSections (inverseLineFrameCocycle U A) i hW y = _
  rw [lineFrameIso_inv_coordinates]

end ChartPairing

section OriginalInverse
variable (L : X.Modules) (hL : LocallyRankOne L)

/-- The normalized original section pairing for the independently defined
inverse line. It is fixed before Ext or Serre trace are introduced. -/
def lineInverseSectionPairing : LineSectionPairing L (lineInverse L hL) :=
  inverseLineSectionPairing (lineInverseCover L hL) (lineInverseOriginalCoordinates L hL)
    (lineInverseCover_covers L hL)

theorem lineInverseSectionPairing_coordinates (i : X) (W : X.Opens)
    (hW : W ≤ lineInverseCover L hL i) (x : Γ(L, W)) (y : Γ(lineInverse L hL, W)) :
    (lineInverseSectionPairing L hL).app W x y =
      (lineInverseOriginalCoordinates L hL i).e W hW x *
        chartSections (inverseLineFrameCocycle (lineInverseCover L hL)
          (lineInverseOriginalCoordinates L hL)) i hW y :=
  inverseLineSectionPairing_coordinates _ _ _ i W hW x y

end OriginalInverse

section Morphisms
variable {L L' : X.Modules} (hL : LocallyRankOne L) (hL' : LocallyRankOne L')
  (f : L ⟶ L')

/-- Precompose the original inverse evaluation by the original source map. -/
def sourceInverseSectionPairing : LineSectionPairing L (lineInverse L' hL') where
  app W := ((lineInverseSectionPairing L' hL').app W).comp (f.val.app (op W)).hom
  res W W' h x y := by
    change resO h ((lineInverseSectionPairing L' hL').app W (f.app W x) y) = _
    rw [(lineInverseSectionPairing L' hL').res, inverseLineHom_restrict]
    rfl

/-- The actual contravariant inverse-line map, constructed from original
evaluation and chart gluing rather than from the Serre comparison. -/
def lineInverseMap : lineInverse L' hL' ⟶ lineInverse L hL :=
  pairingToLineInverseHom L hL (sourceInverseSectionPairing hL' f)

/-- On simultaneous original line frames, the inverse-line morphism has
exactly the scalar of the original source morphism, with no unspecified unit. -/
theorem lineInverseMap_coordinates (i j : X) (W : X.Opens)
    (hi : W ≤ lineInverseCover L hL i) (hj : W ≤ lineInverseCover L' hL' j)
    (y : Γ(lineInverse L' hL', W)) :
    chartSections (inverseLineFrameCocycle (lineInverseCover L hL)
        (lineInverseOriginalCoordinates L hL)) i hi
      ((lineInverseMap hL hL' f).app W y) =
      (lineInverseOriginalCoordinates L' hL' j).e W hj
        (f.app W (((lineInverseOriginalCoordinates L hL i).e W hi).symm 1)) *
      chartSections (inverseLineFrameCocycle (lineInverseCover L' hL')
        (lineInverseOriginalCoordinates L' hL')) j hj y := by
  calc
    _ = (sourceInverseSectionPairing hL' f).app W
        (inversePairingGenerator (lineInverseCover L hL)
          (lineInverseOriginalCoordinates L hL) i W hi) y :=
      pairingToInverseHom_coordinates (sourceInverseSectionPairing hL' f)
        (lineInverseCover L hL) (lineInverseOriginalCoordinates L hL) i W hi y
    _ = _ := lineInverseSectionPairing_coordinates L' hL' j W hj _ y

end Morphisms
end ArithCoh.SerreLambda
