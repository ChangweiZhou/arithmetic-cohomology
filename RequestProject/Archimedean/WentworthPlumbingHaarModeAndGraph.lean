module

public import RequestProject.Archimedean.WentworthPlumbingSignedHaarGraphCovariance
public import RequestProject.Archimedean.WentworthPlumbingHaarSewingIsometry
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

set_option autoImplicit false

/-!
# REALIZATION of original physical angular sewing on signed Haar modes

The actual geometric sewing map is theta -> phi-theta on the
ORIGINAL quotient AddCircle(2*pi), and its complex Haar pullback
S_phi was already constructed from measure preservation.

The exact Fourier CHARACTER identity on AddCircle is
  e_n(phi-theta)=e_n(phi)*e_{-n}(theta).
This file lifts that continuous-function identity to the
Genuine L² Fourier Hilbert basis vectors:
  S_phi(mode n) = fourier n phi • mode(-n).

We then use the previously proved TWO-SIDED weighted Fourier
graph-core theorem (not L² density alone) to deduce:
- S_phi preserves the entire maximal signed Fourier H¹ domain;
- |D|S_phi=S_phi|D| on that full domain;
- S_phi²=id on all of the ORIGINAL H;
- the physical Fourier constant is fixed pointwise.

This is the missing operator-domain transport needed to add
the second original compact exterior DtN graph to the first
on a balanced sewing circle. This does not itself establish
the global plumbing family or spectral determinant.

Source-only proof candidates. No Lean/lake compilation, CI
or axiom audit as instructed.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

open ArithCoh.Archimedean.WentworthCircle
open MeasureTheory
open scoped Topology

/-- ACTUAL original complex Haar-L² Fourier mode n pulls back
to the negative-index mode with the phase of the original
holomorphic plumbing parameter. The value function itself is
NOT conjugated; only its angular argument is reversed.

The proof first transports the A.E. Fourier-basis representative
through the measure-preserving map and then applies the genuine
pointwise quotient-circle character identity. -/
theorem angleExchangeHaarIsometry_mode
    (phi : Angle) (n : ℤ) :
    angleExchangeHaarIsometry phi (mode n) =
      (fourier n phi) • mode (-n) := by
  let S : Angle → Angle := angleExchange phi
  have hS : MeasurePreserving S
      AddCircle.haarAddCircle AddCircle.haarAddCircle :=
    angleExchange_measurePreserving phi
  apply Lp.ext
  have hPull := Lp.coeFn_compMeasurePreserving (mode n) hS
  have hMode : (fun theta : Angle =>
      (mode n : Angle → ℂ) (S theta)) =ᵐ[AddCircle.haarAddCircle]
      (fun theta : Angle => fourier n (S theta)) :=
    hS.ae_comp (mode_ae n)
  have hOther := mode_ae (-n)
  have hScalar := Lp.coeFn_smul (fourier n phi) (mode (-n))
  filter_upwards [hPull, hMode, hOther, hScalar]
    with theta hpull hmode hother hscalar
  rw [hpull, hmode, hscalar, hother]
  exact fourier_angleExchange phi theta n

/-- The same formula on the actual bounded COMPLEX-linear
sewing operator used in the two-cap geometric correction. -/
theorem sewingHaarCLM_mode
    (phi : Angle) (n : ℤ) :
    sewingHaarCLM phi (mode n) =
      (fourier n phi) • mode (-n) :=
  angleExchangeHaarIsometry_mode phi n

/-- The genuine original geometric sewing isometry preserves
the complete signed Fourier H¹ maximal operator domain. -/
theorem sewingHaarCLM_mem_absDDomain
    (phi : Angle) (f : absDDomain) :
    sewingHaarCLM phi f.val ∈ absDDomain :=
  signedModeReversal_mem_absDDomain
    (sewingHaarCLM phi) (fun n : ℤ => fourier n phi)
    (sewingHaarCLM_mode phi) f

/-- EXACT unbounded signed Fourier derivative covariance:
the physical plumbing angular reversal commutes with |D|
on ALL maximal H¹ inputs, including negative Fourier modes. -/
theorem sewingHaarCLM_absD_commute
    (phi : Angle) (f : absDDomain) :
    absD ⟨sewingHaarCLM phi f.val,
      sewingHaarCLM_mem_absDDomain phi f⟩ =
      sewingHaarCLM phi (absD f) :=
  signedModeReversal_absD_commute
    (sewingHaarCLM phi) (fun n : ℤ => fourier n phi)
    (sewingHaarCLM_mode phi) f

/-- On every REAL physical signed Fourier mode, the second
application of the SAME sewing involution returns the original
mode with no spurious phase or complex conjugation. -/
theorem sewingHaarCLM_twice_mode
    (phi : Angle) (n : ℤ) :
    sewingHaarCLM phi (sewingHaarCLM phi (mode n)) =
      mode n := by
  rw [sewingHaarCLM_mode phi n, map_smul,
      sewingHaarCLM_mode phi (-n), neg_neg, smul_smul]
  have hPhase : fourier n phi * fourier (-n) phi = 1 := by
    rw [← fourier_add]
    simp
  rw [hPhase, one_smul]

/-- S_phi²=id on EVERY original Haar L² boundary datum,
proved by the complete genuine signed Fourier expansion and
bounded-operator continuity. No independent abstract
self-inverse unitary is postulated. -/
theorem sewingHaarCLM_involutive (phi : Angle) (f : H) :
    sewingHaarCLM phi (sewingHaarCLM phi f) = f := by
  let U := sewingHaarCLM phi
  have hSeries : HasSum
      (fun n : ℤ => coeff f n • mode n) f :=
    hasSum_boundary_modes f
  have hDouble : HasSum
      (fun n : ℤ => U (U (coeff f n • mode n)))
      (U (U f)) :=
    U.hasSum (U.hasSum hSeries)
  have hTerm (n : ℤ) :
      U (U (coeff f n • mode n)) = coeff f n • mode n := by
    rw [map_smul, map_smul, sewingHaarCLM_twice_mode phi n]
  have hDouble' :
      HasSum (fun n : ℤ => coeff f n • mode n) (U (U f)) := by
    convert hDouble using 1
    funext n
    exact (hTerm n).symm
  exact hDouble'.unique hSeries

/-- The one-dimensional physical constant Fourier mode is
fixed POINTWISE by the exact sewing angular involution. -/
theorem sewingHaarCLM_mode_zero (phi : Angle) :
    sewingHaarCLM phi (mode 0) = mode 0 := by
  rw [sewingHaarCLM_mode]
  simp

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
