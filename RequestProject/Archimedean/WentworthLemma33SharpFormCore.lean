module

public import RequestProject.Archimedean.WentworthLemma33EnergyTangent
public import RequestProject.Archimedean.WentworthLemma33FluxSummability
public import RequestProject.Archimedean.WentworthHarmonicQGraph

set_option autoImplicit false

/-!
# Wentworth Lemma 3.3: sharp ℓ² expansion from the actual Green form

For an ℓ² boundary input f in the FREQUENCY FORM domain, assume the
literal radial harmonic trace at t≥0 is still ℓ². We derive sharp
squared-energy expansion from the source's exact harmonic ODE and
the initial Green quadratic form.

The constant mode is fixed by the producer, so the correct compatibility
hypothesis at the initial input is f₀ (Qf)₀=0. This holds either when
f₀=0 (the mean-zero subspace used in Proposition 3.5) or when
Q has zero constant Fourier output, as expected for geometric DtN.

This does NOT assume the lower bound. Extending this theorem to EVERY
element of the harmonic graph requires the separate producer
HarmonicDomain -> FormDomain at positive collar time.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthLemma33

open ArithCoh.Archimedean.WentworthHarmonic
open ArithCoh.Archimedean.WentworthHarmonicQ
open ArithCoh.Archimedean.WentworthHilbert
open ArithCoh.Archimedean.WentworthFourierDomain
open ArithCoh.Archimedean.WentworthFourierGreen
open InnerProductSpace

/-- Every genuine radial harmonic coordinate lies above its first-order
initial Green-flux tangent line. At the constant frequency the same
inequality requires exactly the stated compatibility, because its
modewise derivative is hardwired to zero. -/
theorem harmonic_position_sq_ge_flux_tangent
    (Q : H →L[ℝ] H) (f : H)
    (hzero : f 0 * (Q f) 0 = 0)
    (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    (f n)^2 + 2 * t *
        ((n : ℝ) * (f n)^2 + ((Q f) n) * (f n)) ≤
      (harmonicPosition Q f n t)^2 := by
  by_cases hn : n = 0
  · subst n
    have h0 : (Q f 0) * (f 0) = 0 := by
      rw [mul_comm]
      exact hzero
    simp [harmonicPosition_zero_mode, h0]
  · have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have htangent := harmonicMode_sq_ge_tangent
      (n : ℝ) (f n) ((n : ℝ) * f n + (Q f) n) t hnr ht
    have heq : harmonicPosition Q f n t =
        harmonicModePosition (n : ℝ) (f n)
          ((n : ℝ) * f n + (Q f) n) t := by
      simp [harmonicPosition, hn]
    calc
      (f n)^2 + 2 * t *
          ((n : ℝ) * (f n)^2 + ((Q f) n) * (f n)) =
        (f n)^2 + 2 * t *
          (f n * ((n : ℝ) * f n + (Q f) n)) := by ring
      _ ≤ (harmonicModePosition (n : ℝ) (f n)
          ((n : ℝ) * f n + (Q f) n) t)^2 := htangent
      _ = (harmonicPosition Q f n t)^2 := by rw [heq]

/-- Infinite Fourier version of the Green flux argument; this is an
actual convergent weighted-form theorem (not a finite Galerkin
approximation). The standard Green positivity is the ONLY energy
assumption, together with the necessary zero-mode consistency. -/
theorem harmonic_squared_energy_ge_of_formDomain
    (Q : H →L[ℝ] H) (hGreen : GreenPositive Q)
    (f : H) (hf : FormDomain f)
    (hzero : f 0 * (Q f) 0 = 0)
    (t : ℝ) (ht : 0 ≤ t)
    (hDomain : HarmonicDomain t Q f) :
    (∑' n : ℕ, (f n)^2) ≤
      ∑' n : ℕ, (harmonicPosition Q f n t)^2 := by
  let initial : ℕ → ℝ := fun n =>
    (n : ℝ) * (f n)^2 + ((Q f) n) * (f n)
  have hflux : Summable initial :=
    hf.add (lp_pairing_summable (Q f) f)
  have hleft : Summable
      (fun n : ℕ => (f n)^2 + 2 * t * initial n) :=
    (hilbert_squareSummable f).add (hflux.mul_left (2 * t))
  have hright :
      Summable (fun n : ℕ => (harmonicPosition Q f n t)^2) :=
    hDomain
  have hineq :
      (∑' n : ℕ, ((f n)^2 + 2 * t * initial n)) ≤
        ∑' n : ℕ, (harmonicPosition Q f n t)^2 :=
    hleft.tsum_le_tsum
      (fun n => harmonic_position_sq_ge_flux_tangent
        Q f hzero t ht n) hright
  have hsum :
      (∑' n : ℕ, ((f n)^2 + 2 * t * initial n)) =
        (∑' n : ℕ, (f n)^2) +
          2 * t * (formEnergy f + ⟪Q f, f⟫_ℝ) := by
    rw [(hilbert_squareSummable f).tsum_add (hflux.mul_left (2 * t))]
    rw [tsum_mul_left]
    rw [show (∑' n : ℕ, initial n) =
        formEnergy f + ⟪Q f,f⟫_ℝ
        from green_initial_flux_tsum_eq Q f hf]
  have hflux0 : 0 ≤ formEnergy f + ⟪Q f,f⟫_ℝ := hGreen f hf
  have hprod : 0 ≤ 2 * t * (formEnergy f + ⟪Q f,f⟫_ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) ht) hflux0
  rw [hsum] at hineq
  linarith

end ArithCoh.Archimedean.WentworthLemma33

end
