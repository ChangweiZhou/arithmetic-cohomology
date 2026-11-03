module

public import RequestProject.Mumford.OriginalFrameGaugeCore
public import RequestProject.DRR.Divisor.PullbackChartCore

/-! Original geometric pullback coefficient and cocycle equations. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory
open ArithCoh.Curves ArithCoh.Geom ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor
namespace ArithCoh.Mumford.OriginalFrameSquare
variable {X Y : Scheme.{0}} (f : Y ⟶ X)
  {F : X.Modules} {ι : Type} (U : ι → X.Opens)
  (A B : ∀ i, ModuleTrivialOn F (U i))

/-- The actual original change-of-frame scalar, restricted by the
true geometric structure sheaf morphism f^# to the target scheme. -/
noncomputable def pullbackFrameGauge (i : ι) :
    Γ(Y, f ⁻¹ᵁ U i) :=
  f.app (U i) (frameGauge U A B i)

/-- This exact identity is on the ACTUAL pulled-back cocycles on
Y. It follows from the original geometric frame identity, not
from an independently chosen target chart gauge. -/
theorem pullbackFrameGauge_cocycle (i j : ι) :
    (pullbackCocycle f (lineFrameCocycle U A)).transition i j *
      resO inf_le_right (pullbackFrameGauge f U A B j) =
    resO inf_le_left (pullbackFrameGauge f U A B i) *
      (pullbackCocycle f (lineFrameCocycle U B)).transition i j := by
  have h := congrArg (f.app (U i ⊓ U j))
    (frameGauge_cocycle U A B i j)
  simp only [map_mul, app_resO] at h
  exact h

/-- The actual tensor-SQUARE gluing identity after restriction to Y.
All factors are images of the original geometric cocycles/gauges;
in particular residue characteristics 2 and 3 are not excluded. -/
theorem pullbackFrameGauge_squared_cocycle (i j : ι) :
    (productChartCocycle
      (pullbackCocycle f (lineFrameCocycle U A))
      (pullbackCocycle f (lineFrameCocycle U A))).transition i j *
        (resO inf_le_right (pullbackFrameGauge f U A B j)) ^ 2 =
    (resO inf_le_left (pullbackFrameGauge f U A B i)) ^ 2 *
      (productChartCocycle
        (pullbackCocycle f (lineFrameCocycle U B))
        (pullbackCocycle f (lineFrameCocycle U B))).transition i j := by
  have h := congrArg (f.app (U i ⊓ U j))
    (frameGauge_square_cocycle U A B i j)
  simp only [productChartCocycle, map_mul, map_pow, app_resO] at h
  exact h

end ArithCoh.Mumford.OriginalFrameSquare
