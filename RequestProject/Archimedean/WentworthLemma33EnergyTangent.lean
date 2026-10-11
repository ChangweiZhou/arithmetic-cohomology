module

public import RequestProject.Archimedean.WentworthHarmonicFiniteGalerkin

set_option autoImplicit false

/-!
# Wentworth Lemma 3.3: the tangent-form Green-energy inequality

The already-checked finite harmonic Green flux is monotone because
F'(t)=Σ(v_i²+ω_i²u_i²)≥0. We DO NOT assume F(0)≥0 yet.
For arbitrary initial flux, the correct stronger conclusion is

  H(t) ≥ H(0)+2t F(0),  t≥0,

where H(t)=Σu_i(t)². This is the central quantitative inequality
needed to pass to infinite Fourier coefficients: finite truncations
need not themselves have nonnegative initial flux. Their fluxes
converge to the genuine Green quadratic form as N→∞.

No Riemann-surface DtN or analytic determinant is assumed.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthLemma33

open ArithCoh.Archimedean.WentworthHarmonic

variable {ι : Type*} [Fintype ι]

/-- A finite harmonic evolution always has energy above the tangent
line determined by its *initial* flux. No positivity assumption. -/
theorem boundaryEnergy_ge_tangent
    (u v : ι → ℝ → ℝ) (omega : ι → ℝ)
    (hu : ∀ i s, HasDerivAt (u i) (v i s) s)
    (hv : ∀ i s, HasDerivAt (v i) ((omega i)^2 * u i s) s)
    (t : ℝ) (ht : 0 ≤ t) :
    boundaryEnergy u 0 + 2 * t * boundaryFlux u v 0 ≤
      boundaryEnergy u t := by
  let F0 : ℝ := boundaryFlux u v 0
  let G : ℝ → ℝ := fun s => boundaryEnergy u s - (2 * F0) * s
  have hG (s : ℝ) :
      HasDerivAt G (2 * boundaryFlux u v s - 2 * F0) s := by
    change HasDerivAt
      (fun r => boundaryEnergy u r - (2 * F0) * r)
      (2 * boundaryFlux u v s - 2 * F0) s
    convert (boundaryEnergy_hasDerivAt u v hu s).sub
      ((hasDerivAt_id s).const_mul (2 * F0)) using 1
    · funext r
      rfl
    · ring
  have hdiff : Differentiable ℝ G := fun s => (hG s).differentiableAt
  have hmono : MonotoneOn G (Set.Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      hdiff.continuous.continuousOn hdiff.differentiableOn
    intro s hs
    have hs0 : 0 ≤ s :=
      le_of_lt (by simpa only [interior_Ici, Set.mem_Ioi] using hs)
    rw [(hG s).deriv]
    have hflux :
        boundaryFlux u v 0 ≤ boundaryFlux u v s :=
      (boundaryFlux_monotone u v omega hu hv) hs0
    linarith
  have h := hmono (by simp) ht ht
  dsimp [G, F0] at h
  nlinarith

/-- Tangent inequality for one literal cosh/sinh harmonic mode. The
arbitrary initial derivative b may be negative: the tangent bound
continues to hold, unlike the monotonicity assertion for one mode. -/
theorem harmonicMode_sq_ge_tangent
    (omega a b t : ℝ) (hω : omega ≠ 0) (ht : 0 ≤ t) :
    a^2 + 2 * t * (a * b) ≤
      (harmonicModePosition omega a b t)^2 := by
  let u : Unit → ℝ → ℝ := fun _ s => harmonicModePosition omega a b s
  let v : Unit → ℝ → ℝ := fun _ s => harmonicModeVelocity omega a b s
  have hu : ∀ i s, HasDerivAt (u i) (v i s) s := by
    intro i s
    exact harmonicModePosition_hasDerivAt omega a b s hω
  have hv : ∀ i s, HasDerivAt (v i) (omega^2 * u i s) s := by
    intro i s
    exact harmonicModeVelocity_hasDerivAt omega a b s hω
  have h := boundaryEnergy_ge_tangent u v (fun _ => omega) hu hv t ht
  simpa [boundaryEnergy, boundaryFlux, u, v,
    harmonicModePosition_zero, harmonicModeVelocity_zero,
    mul_assoc, mul_left_comm, mul_comm] using h

end ArithCoh.Archimedean.WentworthLemma33

end
