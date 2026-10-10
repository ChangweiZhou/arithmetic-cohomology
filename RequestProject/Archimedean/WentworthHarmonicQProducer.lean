module

public import RequestProject.Archimedean.WentworthHarmonicQDiagonal
public import RequestProject.Archimedean.WentworthHarmonicFiniteGalerkin

set_option autoImplicit false

/-!
# Infinite Fourier harmonic ODE from an exterior normal perturbation Q

Assume the positive-frequency exterior boundary normal derivative is

     P_Q f(n) = n*f(n) + (Q f)(n), n>0,

for an independently specified continuous linear Q on actual ℓ².
No a priori inverse, diagonal P, commutation with Fourier frequencies,
or harmonic-extension norm bound is supplied. The n=0 constant mode
is explicitly separated and has zero radial velocity.

For EVERY Fourier mode n>0, the solution is the existing exact
harmonicModePosition with omega=n and the supplied *initial velocity*
n*f(n)+(Q f)(n). Both harmonic first-order ODE equations are proved
by reusing the checked cosh/sinh derivative theorems.

The new substantive identification is

   u_n(t)=exp(n*t)*(f_n+k_t(n)*(Q f)_n),

with k_t DERIVED in WentworthHarmonicQScalar. This establishes an exact
identity with the genuine infinite normalized operator D_t(I+K_t)
on the previous theorem's graph domain. It is not merely an assumed
operator identity or a coefficient-space relabeling.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthHarmonicQ

open ArithCoh.Archimedean.WentworthHilbert
open ArithCoh.Archimedean.WentworthHarmonic
open ArithCoh.Archimedean.WentworthFourierDomain

/-- Literal harmonic radial trace at coefficient n. n=0 stays constant. -/
def harmonicPosition (Q : H →L[ℝ] H) (f : H)
    (n : ℕ) (t : ℝ) : ℝ :=
  if n = 0 then f 0
  else harmonicModePosition (n : ℝ) (f n)
    ((n : ℝ) * f n + (Q f) n) t

/-- Literal radial derivative at coefficient n, with zero constant mode. -/
def harmonicVelocity (Q : H →L[ℝ] H) (f : H)
    (n : ℕ) (t : ℝ) : ℝ :=
  if n = 0 then 0
  else harmonicModeVelocity (n : ℝ) (f n)
    ((n : ℝ) * f n + (Q f) n) t

/-- Initial Fourier boundary data really is the original f. -/
theorem harmonicPosition_initial (Q : H →L[ℝ] H)
    (f : H) (n : ℕ) :
    harmonicPosition Q f n 0 = f n := by
  by_cases hn : n = 0
  · subst n
    simp [harmonicPosition]
  · simp [harmonicPosition, hn, harmonicModePosition_zero]

/-- Initial normal data equals n*f_n + Qf_n at every positive frequency. -/
theorem harmonicVelocity_initial_positive (Q : H →L[ℝ] H)
    (f : H) (n : ℕ) (hn : n ≠ 0) :
    harmonicVelocity Q f n 0 =
      (n : ℝ) * f n + (Q f) n := by
  simp [harmonicVelocity, hn, harmonicModeVelocity_zero]

/-- First first-order harmonic radial ODE: u'_n=v_n. -/
theorem harmonicPosition_hasDerivAt (Q : H →L[ℝ] H)
    (f : H) (n : ℕ) (t : ℝ) :
    HasDerivAt (harmonicPosition Q f n)
      (harmonicVelocity Q f n t) t := by
  by_cases hn : n = 0
  · subst n
    simpa [harmonicPosition, harmonicVelocity] using
      (hasDerivAt_const t (f 0))
  · have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hfun : harmonicPosition Q f n =
        harmonicModePosition (n : ℝ) (f n)
          ((n : ℝ) * f n + (Q f) n) := by
      funext s
      simp [harmonicPosition, hn]
    rw [hfun]
    simpa [harmonicVelocity, hn] using
      harmonicModePosition_hasDerivAt
        (n : ℝ) (f n) ((n : ℝ) * f n + (Q f) n) t hnr

/-- Second first-order harmonic radial ODE: v'_n=n²u_n. -/
theorem harmonicVelocity_hasDerivAt (Q : H →L[ℝ] H)
    (f : H) (n : ℕ) (t : ℝ) :
    HasDerivAt (harmonicVelocity Q f n)
      ((n : ℝ)^2 * harmonicPosition Q f n t) t := by
  by_cases hn : n = 0
  · subst n
    simpa [harmonicPosition, harmonicVelocity] using
      (hasDerivAt_const t (0 : ℝ))
  · have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hfun : harmonicVelocity Q f n =
        harmonicModeVelocity (n : ℝ) (f n)
          ((n : ℝ) * f n + (Q f) n) := by
      funext s
      simp [harmonicVelocity, hn]
    rw [hfun]
    simpa [harmonicPosition, hn] using
      harmonicModeVelocity_hasDerivAt
        (n : ℝ) (f n) ((n : ℝ) * f n + (Q f) n) t hnr

/-- Exact algebraic simplification of a real harmonic mode with initial
boundary velocity n*f_n + Qf_n into the *normalized* Fourier trace. -/
theorem harmonicPosition_exp_normalized (Q : H →L[ℝ] H)
    (f : H) (n : ℕ) (t : ℝ) :
    harmonicPosition Q f n t =
      Real.exp ((n : ℝ) * t) *
        (f n + normalizedWeight t n * (Q f n)) := by
  by_cases hn : n = 0
  · subst n
    simp [harmonicPosition, normalizedWeight]
  · have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hquot :
        ((n : ℝ) * f n + (Q f) n) / (n : ℝ) =
          f n + ((Q f) n) / (n : ℝ) := by
      field_simp [hnR]
    rw [harmonicPosition, if_neg hn]
    unfold harmonicModePosition
    rw [hquot]
    calc
      Real.cosh ((n : ℝ) * t) * f n +
          Real.sinh ((n : ℝ) * t) *
            (f n + ((Q f) n) / (n : ℝ)) =
          (Real.cosh ((n : ℝ) * t) +
             Real.sinh ((n : ℝ) * t)) * f n +
          (Real.sinh ((n : ℝ) * t) / (n : ℝ)) * (Q f) n := by ring
      _ = Real.exp ((n : ℝ) * t) * f n +
          (Real.exp ((n : ℝ) * t) * normalizedWeight t n) *
            (Q f) n := by
        rw [Real.cosh_add_sinh, exp_mul_normalizedWeight t n hn]
      _ = Real.exp ((n : ℝ) * t) *
          (f n + normalizedWeight t n * (Q f n)) := by ring

/-- This is the crucial **operator identification**: the original
harmonic ODE trace, with an arbitrary bounded off-diagonal initial normal
perturbation, equals the previously proved unbounded graph continuation
for the *derived* time-dependent K_t=diag(k_t)∘Q. -/
theorem harmonicPosition_eq_graphForward (Q : H →L[ℝ] H)
    (f : H) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    harmonicPosition Q f n t =
      ArithCoh.Archimedean.WentworthPerturbedGraph.mixedForward
        t (harmonicK t ht Q) f n := by
  rw [harmonicPosition_exp_normalized]
  change Real.exp ((n : ℝ) * t) *
      (f n + normalizedWeight t n * (Q f n)) =
    Real.exp ((n : ℝ) * t) * ((1 + harmonicK t ht Q) f) n
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply,
    lp.coeFn_add, Pi.add_apply, harmonicK_apply]

/-- The zero/constant Fourier coefficient is conserved at all times. -/
theorem harmonicPosition_zero_mode (Q : H →L[ℝ] H)
    (f : H) (t : ℝ) :
    harmonicPosition Q f 0 t = f 0 := by
  simp [harmonicPosition]

end ArithCoh.Archimedean.WentworthHarmonicQ

end
