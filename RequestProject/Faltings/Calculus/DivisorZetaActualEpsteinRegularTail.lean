module

public import RequestProject.Faltings.Calculus.DivisorZetaThetaTailContinuity
public import RequestProject.Faltings.Calculus.DivisorZetaMellinPoleCoefficient
public import Mathlib.Tactic

@[expose] public section

/-!
# Faltings 1984 p.421, Z07: construct the actual Epstein Mellin regular part

The previous conditional Epstein pole theorem required `hTail`:
a finite right-hand limit of an abstract function regularTail
at the real critical exponent N>0. We now CONSTRUCT the canonical
regular part from actual nonzero lattice Gaussian theta tails
and prove its complex-analytic regularity from Mathlib's
Mellin differentiability theorem and genuine lattice Gaussian
continuity/normal convergence.

Let L and Ldual be two actual discrete real Z-lattices in a
finite-dimensional real normed space, with positive covolume c.
For a real Mellin parameter p define:

 R(p) = -2/p
      + Re Mellin[1_{t>=1}(Theta_L(t)-1)](p/2)
      + 1/c * Re Mellin[1_{t>=1}(Theta_Ldual(t)-1)]((N-p)/2).

The large-t tails are ENTIRE in the complex Mellin parameter,
by the preceding producer (not assumed here); therefore R is
continuous at any positive N, even though (N-p)/2 vanishes at
p=N. Its finite limit is the EXPLICIT value R(N).

Thus, if the true theta functional equation and splitting at t=1
establish the single structural Mellin identity

  Z(p) = pi^(p/2)/Gamma(p/2) *
     [2/(c*(p-N)) + R(p)]

for p>N near N, the correct positive Epstein residue now follows
WITHOUT separately assuming hTail or Gamma prefactor continuity.
Both analytic regularity hypotheses are DERIVED by Mathlib.

Still to prove the structural identity for the *original*
possibly NONDIAGONAL lattice, identify Ldual with its actual
Fourier dual and c with true covolume, and construct the
K-unit quotient with sharp Green matching. The result is
right-hand pole, NOT full meromorphic continuation.

No Lean typecheck/kernel audit has run. Source WIP.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped Topology

namespace ArithCoh.Faltings.Calculus

variable {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    (L Ldual : Submodule ℤ V)
    [DiscreteTopology L] [DiscreteTopology Ldual]

/-- The ACTUAL two-theta regular part, with no abstract
hRegular/hTail input. Its complex Mellin ingredients
are the integral transforms of genuine Gaussian theta tails. -/
noncomputable def actualEpsteinMellinRegularPart
    (N c p : ℝ) : ℝ :=
  -2/p +
    (mellin (nonzeroLatticeThetaLargeTail L)
      ((p:ℂ)/2)).re +
    (1/c) *
      (mellin (nonzeroLatticeThetaLargeTail Ldual)
        (((N-p:ℝ):ℂ)/2)).re

/-- Every positive critical exponent is a regular point of the
actual theta/Mellin regular part. This eliminates the earlier
UNPROVED `hTail` parameter; no zeta pole or continuation
is a premise. -/
theorem actualEpsteinMellinRegularPart_continuousAt
    (N c : ℝ) (hN : 0 < N) (hc : 0 < c) :
    ContinuousAt
      (actualEpsteinMellinRegularPart L Ldual N c) N := by
  have hTheta := nonzeroLatticeThetaLargeTail_Mellin_entire_actual L
  have hDual := nonzeroLatticeThetaLargeTail_Mellin_entire_actual Ldual
  have hContTheta :
      Continuous (mellin (nonzeroLatticeThetaLargeTail L)) :=
    hTheta.continuous
  have hContDual :
      Continuous (mellin (nonzeroLatticeThetaLargeTail Ldual)) :=
    hDual.continuous
  have hnonzero : N ≠ 0 := ne_of_gt hN
  have hFirst : Continuous
      (fun p : ℝ =>
        (mellin (nonzeroLatticeThetaLargeTail L)
          ((p:ℂ)/2)).re) :=
    Complex.continuous_re.comp
      (hContTheta.comp (by fun_prop))
  have hSecond : Continuous
      (fun p : ℝ =>
        (mellin (nonzeroLatticeThetaLargeTail Ldual)
          (((N-p:ℝ):ℂ)/2)).re) :=
    Complex.continuous_re.comp
      (hContDual.comp (by fun_prop))
  have hRational : ContinuousAt (fun p : ℝ => -2/p) N :=
    continuousAt_const.div continuousAt_id hnonzero
  have hTail :
      ContinuousAt (fun p : ℝ =>
        -2/p +
        (mellin (nonzeroLatticeThetaLargeTail L)
          ((p:ℂ)/2)).re +
        (1/c) *
          (mellin (nonzeroLatticeThetaLargeTail Ldual)
            (((N-p:ℝ):ℂ)/2)).re) N :=
    (hRational.add hFirst.continuousAt).add
      (continuousAt_const.mul hSecond.continuousAt)
  exact hTail

/-- The actual regular tail has a FINITE right-hand limit,
DERIVED from continuous theta Mellin transforms. -/
theorem actualEpsteinMellinRegularPart_tendsto
    (N c : ℝ) (hN : 0 < N) (hc : 0 < c) :
    Tendsto (actualEpsteinMellinRegularPart L Ldual N c)
      (𝓝[>] N)
      (𝓝 (actualEpsteinMellinRegularPart L Ldual N c N)) :=
  (actualEpsteinMellinRegularPart_continuousAt L Ldual N c
    hN hc).tendsto.mono_left nhdsWithin_le_nhds

/-- Replace TWO previously open analytic regularity assumptions
in the Epstein right-hand pole proof by the actual positive
lattice theta tail and Mathlib Gamma differentiability.

The only predecessor left as a hypothesis is the SOURCE
theta-transformation/Mellin splitting identity itself;
it is NOT the desired pole or residue. -/
theorem epstein_positive_pole_of_actual_Mellin_regular_part
    (N c delta : ℝ) (Z : ℝ → ℝ)
    (hN : 0 < N) (hc : 0 < c) (hdelta : 0 < delta)
    (hMellin : ∀ p, N < p → p < N+delta →
      Z p = epsteinMellinFactor p *
        (2/(c*(p-N)) +
          actualEpsteinMellinRegularPart L Ldual N c p)) :
    Tendsto (fun p => (p-N)*Z p)
      (𝓝[>] N)
      (𝓝 (2*epsteinMellinFactor N/c)) ∧
    0 < 2*epsteinMellinFactor N/c := by
  exact epstein_positive_pole_of_theta_Mellin_expansion
    N c delta Z
    (actualEpsteinMellinRegularPart L Ldual N c)
    (actualEpsteinMellinRegularPart L Ldual N c N)
    hN hc hdelta hMellin
    (actualEpsteinMellinRegularPart_tendsto L Ldual N c hN hc)

end ArithCoh.Faltings.Calculus
