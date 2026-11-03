module

public import RequestProject.Mumford.OriginalFrameGaugeSheafCore
public import RequestProject.Mumford.OriginalFrameSquaredSheafNaturalityCore

/-! Actual intrinsic tensor-square sheaf comparison for the forced original frame gauge. -/
@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Geom ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor
open ArithCoh.Mumford.OriginalFrameSquare
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {X : Scheme.{0}} {F : X.Modules} {ι : Type}
  (U : ι → X.Opens)
  (A B : ∀ i, ModuleTrivialOn F (U i))
  (hU : (⨆ i, U i) = ⊤)

/-- Genuine SAME ORIGINAL sheaf product-chart gauge induced
by SQUARING the true omega gauge u_i.
The squared map is NOT a freely selected tensor comparison. -/
noncomputable def originalFrameSquareGaugeSheafHom :
    chartModule U
      (productChartCocycle (lineFrameCocycle U B)
        (lineFrameCocycle U B)) ⟶
    chartModule U
      (productChartCocycle (lineFrameCocycle U A)
        (lineFrameCocycle U A)) :=
  chartGaugeSheafHom
    (productChartCocycle (lineFrameCocycle U B)
      (lineFrameCocycle U B))
    (productChartCocycle (lineFrameCocycle U A)
      (lineFrameCocycle U A))
    (fun i => (frameGauge U A B i)^2)
    (by
      intro i j
      simpa only [map_pow] using frameGauge_square_cocycle U A B i j)

/-- Elementwise true original multiplication square on
each open W, with the literal original gauge squared.
Every term is an ACTUAL compatible chart section. -/
theorem originalFrameSquareGauge_chartMul
    (W : X.Opens)
    (s t : ChartSec U (lineFrameCocycle U B) W) :
    chartGaugeLinearMap
        (productChartCocycle (lineFrameCocycle U B)
          (lineFrameCocycle U B))
        (productChartCocycle (lineFrameCocycle U A)
          (lineFrameCocycle U A))
        (fun i => (frameGauge U A B i)^2)
        (by
      intro i j
      simpa only [map_pow] using frameGauge_square_cocycle U A B i j)
        W (chartSecMul (fun _ _ => rfl) s t) =
      chartSecMul (fun _ _ => rfl)
        (chartGaugeLinearMap
          (lineFrameCocycle U B) (lineFrameCocycle U A)
          (frameGauge U A B)
          (frameGauge_cocycle U A B) W s)
        (chartGaugeLinearMap
          (lineFrameCocycle U B) (lineFrameCocycle U A)
          (frameGauge U A B)
          (frameGauge_cocycle U A B) W t) := by
  apply ChartSec.ext'
  intro i
  change
    resO inf_le_right ((frameGauge U A B i)^2) *
      (s.1 i * t.1 i) =
    (resO inf_le_right (frameGauge U A B i) * s.1 i) *
      (resO inf_le_right (frameGauge U A B i) * t.1 i)
  rw [map_pow]
  ring

/-- Complete PRESHEAF multiplication naturality under the
original actual omega/squared-omega geometric frame gauge,
not merely an identity of squared transition functions. -/
theorem originalFrameSquareGauge_presheafNatural :
    PresheafOfModules.Monoidal.tensorHom
        (originalFrameChartGaugeSheafHom U A B).val
        (originalFrameChartGaugeSheafHom U A B).val ≫
      chartTensorPresheafMap
        (g := lineFrameCocycle U A)
        (g' := lineFrameCocycle U A)
        (fun _ _ => rfl) =
      chartTensorPresheafMap
        (g := lineFrameCocycle U B)
        (g' := lineFrameCocycle U B)
        (fun _ _ => rfl) ≫
      (originalFrameSquareGaugeSheafHom U A B).val := by
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro s t
  change
    chartSecMul (fun _ _ => rfl)
      (chartGaugeLinearMap
        (lineFrameCocycle U B) (lineFrameCocycle U A)
        (frameGauge U A B)
        (frameGauge_cocycle U A B) W.unop s)
      (chartGaugeLinearMap
        (lineFrameCocycle U B) (lineFrameCocycle U A)
        (frameGauge U A B)
        (frameGauge_cocycle U A B) W.unop t) =
    chartGaugeLinearMap
      (productChartCocycle (lineFrameCocycle U B)
        (lineFrameCocycle U B))
      (productChartCocycle (lineFrameCocycle U A)
        (lineFrameCocycle U A))
      (fun i => (frameGauge U A B i)^2)
      (by
      intro i j
      simpa only [map_pow] using frameGauge_square_cocycle U A B i j)
      W.unop (chartSecMul (fun _ _ => rfl) s t)
  exact (originalFrameSquareGauge_chartMul U A B W.unop s t).symm

/-- SAME ORIGINAL SQUARED SHEAF multiplication naturality
in the actual sheafified tensor category. The comparison
uses the native original sheafification counit, not a
generic rank-one line isomorphism. -/
theorem originalFrameSquareGauge_chartTensorNatural :
    sheafTensorMap
        (originalFrameChartGaugeSheafHom U A B)
        (originalFrameChartGaugeSheafHom U A B) ≫
      (chartTensorIso
        (g := lineFrameCocycle U A)
        (g' := lineFrameCocycle U A)
        (fun _ _ => rfl) hU).hom =
    (chartTensorIso
      (g := lineFrameCocycle U B)
      (g' := lineFrameCocycle U B)
      (fun _ _ => rfl) hU).hom ≫
      originalFrameSquareGaugeSheafHom U A B := by
  exact chartTensorIso_natural_of_presheaf
    (fun _ _ => rfl) (fun _ _ => rfl)
    (originalFrameChartGaugeSheafHom U A B)
    (originalFrameChartGaugeSheafHom U A B)
    (originalFrameSquareGaugeSheafHom U A B)
    hU hU
    (originalFrameSquareGauge_presheafNatural U A B)

/-- **Original omega² intrinsic sheaf-middle comparison**.
The original genuine tensor-square chart presentation of
the B frames, followed by the actual squared gauge u²,
is EXACTLY the original tensor-square presentation in
the A frames. In particular no hidden scalar can be
introduced at the level of sheafified multiplication. -/
theorem originalFrameSquareGauge_eq_intrinsic :
    (originalLineFrameSquareChartIso U B hU).hom ≫
      originalFrameSquareGaugeSheafHom U A B =
    (originalLineFrameSquareChartIso U A hU).hom := by
  let fB := lineFrameIso U B hU
  let fA := lineFrameIso U A hU
  let rho := originalFrameChartGaugeSheafHom U A B
  have hRho : rho = fB.hom ≫ fA.inv :=
    originalFrameChartGaugeSheafHom_eq_intrinsic U A B hU
  have hR : fB.inv ≫ rho = fA.inv := by
    rw [hRho]
    simp [Category.assoc]
  have hTensor :
      sheafTensorMap fB.inv fB.inv ≫
        sheafTensorMap rho rho =
      sheafTensorMap fA.inv fA.inv := by
    rw [← sheafTensorMap_comp, hR]
  have hChart := originalFrameSquareGauge_chartTensorNatural U A B hU
  change
    (sheafTensorMap fB.inv fB.inv ≫
      (chartTensorIso
        (g := lineFrameCocycle U B)
        (g' := lineFrameCocycle U B)
        (fun _ _ => rfl) hU).hom) ≫
      originalFrameSquareGaugeSheafHom U A B =
    sheafTensorMap fA.inv fA.inv ≫
      (chartTensorIso
        (g := lineFrameCocycle U A)
        (g' := lineFrameCocycle U A)
        (fun _ _ => rfl) hU).hom
  rw [Category.assoc, ← hChart, ← Category.assoc, hTensor]

end ArithCoh.Mumford.OriginalS6Divisor
