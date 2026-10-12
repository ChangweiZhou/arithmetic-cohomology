module

public import RequestProject.Archimedean.WentworthLemma33SharpFormCore
public import RequestProject.Archimedean.WentworthLemma33FormDomainBridge

set_option autoImplicit false

/-!
# Wentworth 3.3: sharp Green-positive harmonic inverse on the mean-zero sector

Unlike the previously checked bound ‖E_t⁻¹‖≤1+2‖Q‖, the actual
Green flux gives the sharp constant 1, but only when the model's
hardwired constant-mode evolution is compatible with the Green form.

This bridge produces the missing maximal-domain -> form-domain
regularity at positive collar time, applies the infinite Fourier
tangent inequality, and identifies the output with the literal
harmonic-graph inverse.

Two natural applications:
* an output with zero constant Fourier coefficient (the part of
  Wentworth Prop. 3.5 acting on L²_0(S¹));
* a Q whose image has zero constant coefficient (DtN Green/Stokes
  compatibility; no smallness or diagonal assumption on Q).

The geometric exterior DtN operator and full ± complex circle are
still NOT constructed here. No bosonization or BFK gluing is claimed.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthLemma33

open ArithCoh.Archimedean.WentworthHilbert
open ArithCoh.Archimedean.WentworthFourierDomain
open ArithCoh.Archimedean.WentworthFourierGreen
open ArithCoh.Archimedean.WentworthHarmonicQ

/-- The exact constructed harmonic inverse is contractive if its
initial zero-mode flux vanishes. This is now derived for the ENTIRE
maximal Fourier graph, not only form-summable test inputs. -/
theorem green_inverse_sharp_of_zero_flux
    (t : ℝ) (ht : 0 < t) (Q : H →L[ℝ] H)
    (hGreen : GreenPositive Q) (g : H)
    (hzero :
      (greenHarmonicInverse t ht.le Q hGreen g) 0 *
        (Q (greenHarmonicInverse t ht.le Q hGreen g)) 0 = 0) :
    ‖greenHarmonicInverse t ht.le Q hGreen g‖ ≤ ‖g‖ := by
  let f : H := greenHarmonicInverse t ht.le Q hGreen g
  have hfDom : HarmonicDomain t Q f :=
    greenHarmonicInverse_mem_domain t ht.le Q hGreen g
  have hfForm : FormDomain f :=
    green_inverse_formDomain t ht Q hGreen g
  have hh :=
    harmonic_squared_energy_ge_of_formDomain
      Q hGreen f hfForm hzero t ht.le hfDom
  have htrace :
      (fun n : ℕ => harmonicPosition Q f n t) =
        (fun n : ℕ => g n) :=
    greenHarmonicPosition_inverse t ht.le Q hGreen g
  have hsum :
      (∑' n : ℕ, (harmonicPosition Q f n t)^2) =
        ∑' n : ℕ, (g n)^2 := by
    have hfun :
        (fun n : ℕ => (harmonicPosition Q f n t)^2) =
          fun n : ℕ => (g n)^2 := by
      funext n
      rw [congrFun htrace n]
    rw [hfun]
  have hnorm : ‖f‖^2 ≤ ‖g‖^2 := by
    rw [← norm_sq_eq_energy f] at hh
    rw [hsum, ← norm_sq_eq_energy g] at hh
    exact hh
  nlinarith [norm_nonneg f, norm_nonneg g]

/-- Mean-zero output automatically gives a mean-zero initial harmonic
input: the literal ODE keeps frequency zero fixed, even for mixed Q. -/
theorem green_inverse_zero_mode
    (t : ℝ) (ht : 0 ≤ t) (Q : H →L[ℝ] H)
    (hGreen : GreenPositive Q) (g : H) :
    (greenHarmonicInverse t ht Q hGreen g) 0 = g 0 := by
  have hh := congrFun
    (greenHarmonicPosition_inverse t ht Q hGreen g) 0
  simpa only [harmonicPosition_zero_mode] using hh

/-- SHARP bound 1 on the actual infinite mean-zero Fourier sector,
without a smallness or diagonality assumption on Q. -/
theorem green_inverse_sharp_meanzero
    (t : ℝ) (ht : 0 < t) (Q : H →L[ℝ] H)
    (hGreen : GreenPositive Q) (g : H) (hg0 : g 0 = 0) :
    ‖greenHarmonicInverse t ht.le Q hGreen g‖ ≤ ‖g‖ := by
  have hz : (greenHarmonicInverse t ht.le Q hGreen g) 0 = 0 := by
    rw [green_inverse_zero_mode t ht.le Q hGreen g, hg0]
  apply green_inverse_sharp_of_zero_flux t ht Q hGreen g
  rw [hz]
  ring

/-- Under the geometrically natural condition that Q has NO constant
output, the sharp norm-one bound holds for ALL ℓ² outputs. This
hypothesis is stronger than the mean-zero conclusion above and is
NOT inferred from bare Green positivity. -/
theorem green_inverse_sharp_of_zero_range
    (t : ℝ) (ht : 0 < t) (Q : H →L[ℝ] H)
    (hGreen : GreenPositive Q)
    (hQzero : ∀ f : H, (Q f) 0 = 0) (g : H) :
    ‖greenHarmonicInverse t ht.le Q hGreen g‖ ≤ ‖g‖ := by
  apply green_inverse_sharp_of_zero_flux t ht Q hGreen g
  rw [hQzero]
  ring

end ArithCoh.Archimedean.WentworthLemma33

end
