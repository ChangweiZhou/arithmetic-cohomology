module

public import RequestProject.Archimedean.WentworthPlumbingBalancedAngularCore
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Haar.Unique

set_option autoImplicit false

/-!
# The ACTUAL plumbing angular reversal preserves complex Haar L² norm

The seam phase phi acts on the ORIGINAL angular AddCircle by
  theta -> phi - theta.
This map is not just a formal flip of integer Fourier indices:
it is a concrete involution of the physical boundary circle.
Its probability-Haar measure preservation follows from Haar
negation invariance and translation invariance.

Consequently its pullback is an ACTUAL complex-linear isometry on
the existing WentworthCircle.H = L²(AddCircle,dtheta/(2pi)).
No arbitrarily stipulated seam operator, change in measure, or
positive-frequency-only Hilbert space enters this construction.

The explicit geometric Fourier-character identity is proved on
ALL of AddCircle, not just on real lifts. A later step transports
this identity through continuous-to-L² and the dense Fourier span
to obtain the full Hilbert mode law and unbounded |D| covariance.

This does not attach the resulting boundary isometry to a
GLOBAL separating plumbing family or the physical metric.

SOURCE ONLY. No Lean/lake compilation or recursive axiom audit.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

open ArithCoh.Archimedean.WentworthCircle
open MeasureTheory

/-- Preservation of the ORIGINAL probability Haar measure by
the exact angular sewing map theta -> phi-theta.  This is
the analytic boundary parametrization induced by zw=t. -/
theorem angleExchange_measurePreserving (phi : Angle) :
    MeasurePreserving (angleExchange phi)
      AddCircle.haarAddCircle AddCircle.haarAddCircle := by
  change MeasurePreserving
    (fun theta : Angle => phi - theta)
      AddCircle.haarAddCircle AddCircle.haarAddCircle
  exact (AddCircle.haarAddCircle).measurePreserving_sub_left phi

/-- The actual bounded COMPLEX-LINEAR Haar-space sewing
operator induced by the physical plumbing angular involution.
It is an isometry on the ORIGINAL two-sided probability-Haar
L² circle, not a detached `lp` relabeling. -/
noncomputable def angleExchangeHaarIsometry
    (phi : Angle) : H →ₗᵢ[ℂ] H :=
  MeasureTheory.Lp.compMeasurePreservingₗᵢ ℂ
    (angleExchange phi) (angleExchange_measurePreserving phi)

/-- The genuine sewing pullback has exact norm one on EVERY
original complex Haar L² boundary datum. -/
theorem angleExchangeHaarIsometry_norm
    (phi : Angle) (f : H) :
    ‖angleExchangeHaarIsometry phi f‖ = ‖f‖ :=
  (angleExchangeHaarIsometry phi).norm_map f

/-- Fourier-character covariance on the ACTUAL quotient circle,
including positive, negative and zero modes:
 e_n(phi-theta) = e_n(phi) * e_{-n}(theta).
No analytic branch of arg is selected in this quotient formula. -/
theorem fourier_angleExchange
    (phi theta : Angle) (n : ℤ) :
    fourier n (angleExchange phi theta) =
      fourier n phi * fourier (-n) theta := by
  have h : n • (phi - theta) =
      (n • phi) + ((-n) • theta) := by
    rw [smul_sub, neg_smul]
    abel
  change ((n • (phi - theta) : Angle).toCircle : ℂ) =
    ((n • phi : Angle).toCircle : ℂ) *
      (((-n) • theta : Angle).toCircle : ℂ)
  rw [h, AddCircle.toCircle_add]
  rfl

/-- Composition of the physical angular sewing map with itself is
literally the identity, independently of the phase representative. -/
theorem angleExchange_comp_self (phi : Angle) :
    angleExchange phi ∘ angleExchange phi = id := by
  funext theta
  exact angleExchange_involutive phi theta

/-- Physical sewing is a norm-preserving COMPLEX Hilbert-space
identification; the second cap can therefore be transported
onto the same original Haar boundary without reweighting the
probability measure.  The EUCLIDEAN arclength 2*pi*r is a
separate scalar and must not be silently absorbed into Haar. -/
theorem angleExchangeHaarIsometry_isometric
    (phi : Angle) :
    Isometry (angleExchangeHaarIsometry phi) :=
  (angleExchangeHaarIsometry phi).isometry

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
