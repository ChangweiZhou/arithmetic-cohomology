module

public import RequestProject.Mumford.OriginalOmegaFrameGaugeGroupoid
public import RequestProject.Mumford.OriginalFrameGaugePullbackCore
public import RequestProject.DRR.Divisor.PullbackChart

/-!
# Pullback of ORIGINAL frame-gauge norm coherence to a finite divisor

The preceding modules proved from actual invertible-sheaf frames
  g^A_ij * u_j = u_i * g^B_ij,
and its square, on the original curve X. The norm on a finite
Cartier divisor must use the PULLED-BACK sections on E, not the
original curve's rings. This module proves that the genuine map
of structure-sheaf sections f^# transports all three properties:

* original gauge multiplication law on the actual pullback cocycles;
* its precise tensor-square law, with no new unit or scalar;
* inverse gauges and triple-frame composition on the target scheme.

The proof uses the PREVIOUSLY CONSTRUCTED geometric ring maps
`Scheme.Hom.app`, their existing `app_resO` compatibility with
restrictions, and the genuine `pullbackCocycle`. Neither a norm-line
comparison nor a Mumford section is postulated.

This is the local unit/multiplication descent compatibility needed
for the original Cartier-divisor H0 quotient to finite-norm
comparison. Complete cross-cover determinant descent and the
global Mumford-13 / DRR metric remain open.

Uncompiled source candidate: NO Lean/Lake/CI/axiom audit executed.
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

/-! Original pullback gauge coefficients re-exported from the narrow core. -/

/-- The opposite original sheaf frame supplies an INVERSE after
base change, including at singular points of the Cartier divisor:
nothing is localized by a Jacobian or discriminant coefficient. -/
theorem pullbackFrameGauge_mul_reverse (i : ι) :
    pullbackFrameGauge f U A B i *
      pullbackFrameGauge f U B A i = 1 := by
  have h := congrArg (f.app (U i))
    (frameGauge_mul_reverse U A B i)
  simpa only [map_mul, map_one, pullbackFrameGauge] using h

/-- The true pullback gauge is a unit section on the target
geometric scheme; its inverse is explicitly the reversed original
frame-gauge coefficient. -/
theorem pullbackFrameGauge_isUnit (i : ι) :
    IsUnit (pullbackFrameGauge f U A B i) := by
  let u := pullbackFrameGauge f U A B i
  let v := pullbackFrameGauge f U B A i
  have huv : u * v = 1 := pullbackFrameGauge_mul_reverse f U A B i
  have hvu : v * u = 1 := by
    rw [mul_comm]
    exact huv
  exact ⟨Units.mk u v huv hvu, rfl⟩

/-- The original triple-frame cocycle remains exact after pullback.
This is a genuine map-of-sheaves scalar relation, not a new
transition function supplied on Y. -/
theorem pullbackFrameGauge_trans
    (D : ∀ i, ModuleTrivialOn F (U i)) (i : ι) :
    pullbackFrameGauge f U A D i =
      pullbackFrameGauge f U A B i *
        pullbackFrameGauge f U B D i := by
  have h := congrArg (f.app (U i))
    (frameGauge_trans U A B D i)
  simpa only [map_mul, pullbackFrameGauge] using h

/-- Concrete product of two true chart-section coordinates of the
pulled-back omega line transforms by the SQUARE of that SAME original
geometric unit. This is the elementwise multiplicative diagram on
the target divisor's sheaf-section rings, before taking determinants. -/
theorem pullbackFrameGauge_section_product (i : ι)
    (W : Y.Opens)
    (hi : W ≤ f ⁻¹ᵁ U i)
    (s t : Γ(Y, W)) :
    (resO hi (pullbackFrameGauge f U A B i) * s) *
      (resO hi (pullbackFrameGauge f U A B i) * t) =
      (resO hi (pullbackFrameGauge f U A B i)) ^ 2 * (s * t) := by
  ring

end ArithCoh.Mumford.OriginalFrameSquare
