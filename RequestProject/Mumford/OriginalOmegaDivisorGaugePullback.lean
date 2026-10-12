module

public import RequestProject.Mumford.OriginalOmegaFrameGaugeGroupoid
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
  simp only [map_mul, map_pow, app_resO] at h
  exact h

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
