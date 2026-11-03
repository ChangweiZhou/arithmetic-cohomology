module

public import RequestProject.Mumford.OriginalOmegaDivisorChartMultiplicationSquare

/-!
# True invertibility of the original finite-divisor chart-gauge map

The previous module constructed an actual linear map between whole
compatible chart SECTION modules and proved its multiplication
square. For use as `u` and `w` in the existing determinant-norm
naturality theorem, these maps must be actual LINEAR EQUIVALENCES,
not merely injective maps or arbitrary presentations.

Their inverses are the gauge maps induced by REVERSING the original
sheaf frames. The previously proved geometric identity
`pullbackFrameGauge_mul_reverse` is sufficient to show the two
compositions are identities on each true section coordinate.

The same construction is applied to the *squared* gauge, and the
inverse is the squared reverse gauge. This retains the original
normalizing unit, original multiplication square and integral
base-ring actions; no generic Mumford isomorphism is an input.

The remaining global norm work concerns compatibility with the
native original S6 determinant/exterior lines across localizations,
and with unrelated frame covers. Nothing here constructs Mumford-13.

Uncompiled source candidate. No Lean/Lake/Actions or axiom audit.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory
open ArithCoh.Geom ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor

namespace ArithCoh.Mumford.OriginalFrameSquare

variable {X Y : Scheme.{0}} (f : Y ⟶ X)
  {F : X.Modules} {ι : Type}
  (U : ι → X.Opens)
  (A B : ∀ i, ModuleTrivialOn F (U i))

/-- The two true frame-induced maps on whole chart section modules
are inverse, by the ORIGINAL unit identity on the target scheme. -/
theorem pullbackFrameChartGauge_leftInverse (W : Y.Opens)
    (s : ChartSec (fun i => f ⁻¹ᵁ U i)
      (pullbackCocycle f (lineFrameCocycle U B)) W) :
    pullbackFrameChartGaugeMap f U B A W
      (pullbackFrameChartGaugeMap f U A B W s) = s := by
  apply ChartSec.ext'
  intro i
  change
    resO inf_le_right (pullbackFrameGauge f U B A i) *
      (resO inf_le_right (pullbackFrameGauge f U A B i) * s.1 i) =
        s.1 i
  have hu := congrArg (resO
      (inf_le_right : W ⊓ (f ⁻¹ᵁ U i) ≤ f ⁻¹ᵁ U i))
    (pullbackFrameGauge_mul_reverse f U A B i)
  rw [map_mul, map_one] at hu
  calc
    _ = (resO inf_le_right (pullbackFrameGauge f U A B i) *
        resO inf_le_right (pullbackFrameGauge f U B A i)) * s.1 i := by ring
    _ = 1 * s.1 i := by rw [hu]
    _ = s.1 i := one_mul _

/-- The actual original pullback chart-frame map is a B-linear
equivalence (B=Gamma(Y,W)), with inverse supplied by the reverse
geometric frame. No freely chosen inverse determinant is used. -/
noncomputable def pullbackFrameChartGaugeEquiv (W : Y.Opens) :
    ChartSec (fun i => f ⁻¹ᵁ U i)
      (pullbackCocycle f (lineFrameCocycle U B)) W
        ≃ₗ[Γ(Y, W)]
    ChartSec (fun i => f ⁻¹ᵁ U i)
      (pullbackCocycle f (lineFrameCocycle U A)) W where
  toFun := pullbackFrameChartGaugeMap f U A B W
  invFun := pullbackFrameChartGaugeMap f U B A W
  left_inv := pullbackFrameChartGauge_leftInverse f U A B W
  right_inv := pullbackFrameChartGauge_leftInverse f U B A W
  map_add' := (pullbackFrameChartGaugeMap f U A B W).map_add
  map_smul' := (pullbackFrameChartGaugeMap f U A B W).map_smul

/-- The squared original frame-gauge maps are ALSO inverse on whole
product-cocycle chart sections. No 2-primary restriction or a chosen
square root of a unit is needed. -/
theorem pullbackFrameSquareChartGauge_leftInverse (W : Y.Opens)
    (s : ChartSec (fun i => f ⁻¹ᵁ U i)
      (productChartCocycle
        (pullbackCocycle f (lineFrameCocycle U B))
        (pullbackCocycle f (lineFrameCocycle U B))) W) :
    pullbackFrameSquareChartGaugeMap f U B A W
      (pullbackFrameSquareChartGaugeMap f U A B W s) = s := by
  apply ChartSec.ext'
  intro i
  change
    resO inf_le_right ((pullbackFrameGauge f U B A i) ^ 2) *
      (resO inf_le_right ((pullbackFrameGauge f U A B i) ^ 2) *
        s.1 i) = s.1 i
  have hu := congrArg (resO
      (inf_le_right : W ⊓ (f ⁻¹ᵁ U i) ≤ f ⁻¹ᵁ U i))
    (pullbackFrameGauge_mul_reverse f U A B i)
  rw [map_mul, map_one] at hu
  have hu2 :
      (resO inf_le_right (pullbackFrameGauge f U A B i)) ^ 2 *
        (resO inf_le_right (pullbackFrameGauge f U B A i)) ^ 2 = 1 := by
    rw [← mul_pow, hu, one_pow]
  simp only [map_pow]
  calc
    _ = ((resO inf_le_right (pullbackFrameGauge f U A B i)) ^ 2 *
        (resO inf_le_right (pullbackFrameGauge f U B A i)) ^ 2) *
          s.1 i := by ring
    _ = 1 * s.1 i := by rw [hu2]
    _ = s.1 i := one_mul _

/-- The output of the actual chart-section multiplication square
is transported by a true linear equivalence with the FORCED
squared frame gauge. -/
noncomputable def pullbackFrameSquareChartGaugeEquiv (W : Y.Opens) :
    ChartSec (fun i => f ⁻¹ᵁ U i)
      (productChartCocycle
        (pullbackCocycle f (lineFrameCocycle U B))
        (pullbackCocycle f (lineFrameCocycle U B))) W
      ≃ₗ[Γ(Y, W)]
    ChartSec (fun i => f ⁻¹ᵁ U i)
      (productChartCocycle
        (pullbackCocycle f (lineFrameCocycle U A))
        (pullbackCocycle f (lineFrameCocycle U A))) W where
  toFun := pullbackFrameSquareChartGaugeMap f U A B W
  invFun := pullbackFrameSquareChartGaugeMap f U B A W
  left_inv := pullbackFrameSquareChartGauge_leftInverse f U A B W
  right_inv := pullbackFrameSquareChartGauge_leftInverse f U B A W
  map_add' := (pullbackFrameSquareChartGaugeMap f U A B W).map_add
  map_smul' := (pullbackFrameSquareChartGaugeMap f U A B W).map_smul

/-- The original full-section multiplication square as an equality
of actual linear EQUIVALENCES on both input and output modules.
The equation is inherited from the previous proved elementwise
`pullbackFrameChartGauge_mul`, with no new normalization premise. -/
theorem pullbackFrameChartGaugeEquiv_mul
    (W : Y.Opens)
    (s t : ChartSec (fun i => f ⁻¹ᵁ U i)
      (pullbackCocycle f (lineFrameCocycle U B)) W) :
    pullbackFrameSquareChartGaugeEquiv f U A B W
      (chartSecMul (fun _ _ => rfl) s t) =
    chartSecMul (fun _ _ => rfl)
      (pullbackFrameChartGaugeEquiv f U A B W s)
      (pullbackFrameChartGaugeEquiv f U A B W t) :=
  pullbackFrameChartGauge_mul f U A B W s t

end ArithCoh.Mumford.OriginalFrameSquare
