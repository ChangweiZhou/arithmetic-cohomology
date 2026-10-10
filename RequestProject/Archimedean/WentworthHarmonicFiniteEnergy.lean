module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Tactic

set_option autoImplicit false

/-!
# Wentworth 2008 Lemma 3.3: a finite Fourier Green-energy lemma

For each Fourier mode i in a *finite* index set, consider an inward
harmonic evolution u_i(t) with velocity v_i(t) and positive wave frequency
omega_i. The radial ODE is
  u_i' = v_i,  v_i' = omega_i² * u_i.

The flux F(t) = sum_i u_i(t) v_i(t) has derivative
  F'(t) = sum_i (v_i(t)² + omega_i² u_i(t)²) >= 0.

If the original exterior Dirichlet-to-Neumann energy gives F(0) >= 0,
then the circle energy H(t) = sum_i u_i(t)² is nondecreasing for t >= 0.
Consequently H(t) >= H(0). This is the mathematical energy mechanism
in Wentworth Lemma 3.3, not a postulated norm-expansion property.

IMPORTANT: this file proves the *finite Fourier ODE* implication.
It does not construct the actual Riemann-surface harmonic extension,
its continuous L² boundary trace, or an infinite-dimensional inverse.
Those must be separately built, not inferred from finite mode algebra.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthHarmonic

variable {ι : Type*} [Fintype ι]

/-- Finite-mode squared boundary trace, using standard Fourier coefficient
normalization. -/
def boundaryEnergy (u : ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  Finset.univ.sum (fun i : ι => (u i t) ^ 2)

/-- Radial boundary flux (the continuum form is a Green boundary integral). -/
def boundaryFlux (u v : ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  Finset.univ.sum (fun i : ι => u i t * v i t)

/-- Differentiation of the finite Fourier Green flux; no analytic PDE
identity has been assumed, only the literal two first-order ODEs. -/
theorem boundaryFlux_hasDerivAt (u v : ι → ℝ → ℝ) (omega : ι → ℝ)
    (hu : ∀ i t, HasDerivAt (u i) (v i t) t)
    (hv : ∀ i t, HasDerivAt (v i) ((omega i)^2 * u i t) t)
    (t : ℝ) :
    HasDerivAt (boundaryFlux u v)
      (Finset.univ.sum (fun i : ι => (v i t)^2 + (omega i)^2 * (u i t)^2)) t := by
  have h : HasDerivAt
      (fun s => Finset.univ.sum (fun i : ι => u i s * v i s))
      (Finset.univ.sum (fun i : ι =>
          (v i t)^2 + (omega i)^2 * (u i t)^2)) t := by
    apply HasDerivAt.fun_sum
    intro j hj
    convert (hu j t).mul (hv j t) using 1 <;> ring
  simpa only [boundaryFlux] using h

/-- Because flux derivative is a sum of squares, the flux increases inward. -/
theorem boundaryFlux_monotone (u v : ι → ℝ → ℝ) (omega : ι → ℝ)
    (hu : ∀ i t, HasDerivAt (u i) (v i t) t)
    (hv : ∀ i t, HasDerivAt (v i) ((omega i)^2 * u i t) t) :
    Monotone (boundaryFlux u v) := by
  apply monotone_of_deriv_nonneg
  · intro t
    exact (boundaryFlux_hasDerivAt u v omega hu hv t).differentiableAt
  · intro t
    rw [(boundaryFlux_hasDerivAt u v omega hu hv t).deriv]
    exact Finset.sum_nonneg (by intro i hi; positivity)

/-- Derivative of the finite squared L² energy equals twice the flux. -/
theorem boundaryEnergy_hasDerivAt (u v : ι → ℝ → ℝ)
    (hu : ∀ i t, HasDerivAt (u i) (v i t) t) (t : ℝ) :
    HasDerivAt (boundaryEnergy u) (2 * boundaryFlux u v t) t := by
  have h : HasDerivAt
      (fun s => Finset.univ.sum (fun i : ι => (u i s)^2))
      (Finset.univ.sum (fun i : ι => 2 * u i t * v i t)) t := by
    apply HasDerivAt.fun_sum
    intro i hi
    convert (hu i t).pow 2 using 1 <;> ring
  have heq : Finset.univ.sum (fun i : ι => 2 * u i t * v i t) =
      2 * Finset.univ.sum (fun i : ι => u i t * v i t) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  simpa only [boundaryEnergy, boundaryFlux, heq] using h

/-- The finite Fourier circle norm can only grow when extending harmonically
inward from an exterior region with nonnegative outgoing Dirichlet energy.
The Green positivity hypothesis is a *single initial flux inequality*, not
the desired conclusion about all radii. -/
theorem boundaryEnergy_ge_initial (u v : ι → ℝ → ℝ) (omega : ι → ℝ)
    (hu : ∀ i t, HasDerivAt (u i) (v i t) t)
    (hv : ∀ i t, HasDerivAt (v i) ((omega i)^2 * u i t) t)
    (hGreen : 0 ≤ boundaryFlux u v 0)
    (t : ℝ) (ht : 0 ≤ t) :
    boundaryEnergy u 0 ≤ boundaryEnergy u t := by
  have hFlux : ∀ s : ℝ, 0 ≤ s → 0 ≤ boundaryFlux u v s := by
    intro s hs
    exact hGreen.trans ((boundaryFlux_monotone u v omega hu hv) hs)
  have hdiff : Differentiable ℝ (boundaryEnergy u) := by
    intro s
    exact (boundaryEnergy_hasDerivAt u v hu s).differentiableAt
  have hmono : MonotoneOn (boundaryEnergy u) (Set.Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      hdiff.continuous.continuousOn hdiff.differentiableOn
    intro s hs
    have hs0 : 0 ≤ s := le_of_lt (by simpa only [interior_Ici, Set.mem_Ioi] using hs)
    rw [(boundaryEnergy_hasDerivAt u v hu s).deriv]
    exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hFlux s hs0)
  exact hmono (by simp) ht ht

end ArithCoh.Archimedean.WentworthHarmonic

end
