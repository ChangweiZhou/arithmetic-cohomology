module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic

@[expose] public section

/-!
# Faltings 1984, Z07, p.421: exact Epstein pole from theta/Mellin decomposition

The previous diagonal theta inversion yields the t^(-N/2) singular
term. Let Q be a positive-definite quadratic form on a REAL
N-dimensional lattice, with covolume c>0, and let

 Z_Q(s) = sum_(v≠0) Q(v)^(-s/2).

For Re(s)>N the standard Mellin calculation (WITH pi in the
Gaussian) produces

 Z_Q(s) = [pi^(s/2)/Gamma(s/2)] *
   [2/(c*(s-N)) + R_Q(s)]

where R_Q(s) is the combination of the two exponentially decaying
theta tails and the subtraction -2/s. These tails are regular at
s=N. The normalization is CRITICAL:

  Res_(s=N) Z_Q(s)
    = 2*pi^(N/2) / (c*Gamma(N/2)) > 0.

For Faltings's actual exponent -s*r*[K:Q], the residue in
the original s-coordinate is divided by r*[K:Q], BEFORE
any unit-orbit or metric factor.

This module derives the residue algebraically from the SOURCE
Mellin decomposition plus the analytically distinct assumption
that the regularized tail has a finite limit. It does NOT assume
the Epstein pole, residue sign, or any Green zeta conclusion.
The gamma prefactor's continuity is deliberately a separate
direct Mathlib analytic premise, not a residue premise; a
focused continuation can discharge it by Gamma differentiability.

Remaining primary analytic producers:
  - actual n-dimensional theta sum / Fubini (rank two done);
  - Mellin integral exchange and explicit splitting at t=1;
  - normal/holomorphic theta-tail control near s=N;
  - non-diagonal covolume and K-unit orbit quotient;
  - Green/Epstein summable-error or equivalent transfer.

No complete meromorphic continuation is claimed. WIP until Lean check.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped Topology

namespace ArithCoh.Faltings.Calculus

/-- Exact Mellin normalization for the Gaussian with `pi` in
the exponential. -/
noncomputable def epsteinMellinFactor (s : ℝ) : ℝ :=
  Real.pi^(s/2) / Real.Gamma (s/2)

/-- Positivity of the exact Epstein residual coefficient. Gamma
positivity and real-power positivity are ALREADY proved in Mathlib.
No residue positivity is postulated. -/
theorem epsteinMellin_residue_coefficient_pos
    (N c : ℝ) (hN : 0 < N) (hc : 0 < c) :
    0 < 2 * epsteinMellinFactor N / c := by
  have hGamma : 0 < Real.Gamma (N/2) :=
    Real.Gamma_pos_of_pos (by linarith)
  have hPi : 0 < Real.pi^(N/2) :=
    Real.rpow_pos_of_pos Real.pi_pos _
  unfold epsteinMellinFactor
  positivity

/-- At a positive critical exponent the explicit Gamma/pi Mellin
prefactor is continuous. This is DERIVED from Mathlib's real
Gamma differentiability, not an independent assumption about
a completed zeta function or its pole. -/
theorem epsteinMellinFactor_tendsto_of_pos
    (N : ℝ) (hN : 0 < N) :
    Tendsto epsteinMellinFactor
      (𝓝[>] N) (𝓝 (epsteinMellinFactor N)) := by
  have hDiv : ContinuousAt (fun s : ℝ => s / 2) N :=
    (continuous_id.div_const (2 : ℝ)).continuousAt
  have hNhalf : 0 < N/2 := by linarith
  have hNoPole : ∀ m : ℕ, N/2 ≠ -(m:ℝ) := by
    intro m h
    have hm : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg _
    linarith
  have hGamma :
      ContinuousAt (fun s : ℝ => Real.Gamma (s/2)) N :=
    (Real.differentiableAt_Gamma hNoPole).continuousAt.comp (f := fun s : ℝ => s / 2) hDiv
  have hPi :
      ContinuousAt (fun s : ℝ => Real.pi^(s/2)) N :=
    (Real.continuous_const_rpow (ne_of_gt Real.pi_pos)).continuousAt.comp (f := fun s : ℝ => s / 2) hDiv
  have hFactor : ContinuousAt epsteinMellinFactor N := by
    unfold epsteinMellinFactor
    exact hPi.div hGamma
      (ne_of_gt (Real.Gamma_pos_of_pos hNhalf))
  exact hFactor.tendsto.mono_left nhdsWithin_le_nhds

/-- The SOURCE Mellin singular term isolates a positive simple
right-hand Epstein pole.

The hypotheses state the EXPLICIT Mellin regular-tail decomposition
and its finite limit, rather than assuming the pole or residue. The
theta tail is required to be regular in the analytic sense of
a finite right-hand limit; a future producer should identify
the actual theta-integral formula and prove this regularity
from Gaussian exponential decay.

The continuity of the known Gamma/pi prefactor is PROVED above,
using the pinned Gamma differentiability theorem; it is no longer
a hypothesis of the Epstein-pole endpoint.
-/
theorem epstein_positive_pole_of_theta_Mellin_expansion
    (N c delta : ℝ) (Z regularTail : ℝ → ℝ)
    (R : ℝ) (hN : 0 < N) (hc : 0 < c)
    (hdelta : 0 < delta)
    (hMellin : ∀ s, N < s → s < N+delta →
      Z s = epsteinMellinFactor s *
        (2/(c*(s-N)) + regularTail s))
    (hRegular : Tendsto regularTail
      (𝓝[>] N) (𝓝 R)) :
    Tendsto (fun s => (s-N)*Z s)
      (𝓝[>] N)
      (𝓝 (2*epsteinMellinFactor N/c)) ∧
    0 < 2*epsteinMellinFactor N/c := by
  have hShift : Tendsto (fun s : ℝ => s-N)
      (𝓝[>] N) (𝓝 (0:ℝ)) := by
    have h : Tendsto (fun s : ℝ => s-N) (𝓝[>] N) (𝓝 (N-N)) := ((tendsto_id :
      Tendsto (fun s : ℝ => s) (𝓝 N) (𝓝 N)).sub
        tendsto_const_nhds).mono_left nhdsWithin_le_nhds
    simpa using h
  have hRegZero : Tendsto (fun s => (s-N)*regularTail s)
      (𝓝[>] N) (𝓝 (0:ℝ)) := by
    simpa only [zero_mul] using hShift.mul hRegular
  have hLimit : Tendsto (fun s : ℝ =>
      epsteinMellinFactor s *
        (2/c + (s-N)*regularTail s))
      (𝓝[>] N) (𝓝 (2*epsteinMellinFactor N/c)) := by
    have hFactor := epsteinMellinFactor_tendsto_of_pos N hN
    have hh := hFactor.mul ((tendsto_const_nhds : Tendsto (fun _ : ℝ => 2/c) (𝓝[>] N) (𝓝 (2/c))).add hRegZero)
    convert hh using 1 <;> ring
  have hLocal :
      (fun s : ℝ => (s-N)*Z s) =ᶠ[𝓝[>] N]
        (fun s : ℝ => epsteinMellinFactor s *
          (2/c + (s-N)*regularTail s)) := by
    filter_upwards [Ioo_mem_nhdsGT (by linarith : N < N+delta)]
      with s hs
    rw [hMellin s hs.1 hs.2]
    have hne : s-N ≠ 0 := ne_of_gt (sub_pos.mpr hs.1)
    field_simp [ne_of_gt hc, hne] <;> ring
  exact ⟨hLimit.congr' hLocal.symm,
    epsteinMellin_residue_coefficient_pos N c hN hc⟩

end ArithCoh.Faltings.Calculus
