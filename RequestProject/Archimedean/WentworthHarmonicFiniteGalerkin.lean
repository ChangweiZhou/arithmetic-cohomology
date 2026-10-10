module

public import RequestProject.Archimedean.WentworthHarmonicFiniteEnergy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

set_option autoImplicit false

/-!
# Wentworth 2008 Lemma 3.3: finite-frequency harmonic continuation

For a nonzero real Fourier frequency omega, solve exactly
    u'' = omega² u,  u(0)=a,  u'(0)=b
by
    u(t) = cosh(omega*t)*a + sinh(omega*t)*(b/omega).

For a *finite* set of frequencies the b-data may mix all modes,
via an arbitrary initial exterior Dirichlet-to-Neumann map P.
The nonnegative Green quadratic form sum_i f_i (P f)_i >= 0
is the only input needed for the forward boundary-energy inequality.

The construction includes actual analytic cosh/sinh solutions,
rather than making the ODE itself a supplied theorem. It does not
construct the geometric P on an arbitrary Riemann surface, the full
circle L² operator, or its uniform inverse.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthHarmonic

/-- Radial harmonic extension in logarithmic inward time. -/
def harmonicModePosition (omega a b t : ℝ) : ℝ :=
  Real.cosh (omega * t) * a + Real.sinh (omega * t) * (b / omega)

/-- The actual time derivative of the harmonic Fourier mode. -/
def harmonicModeVelocity (omega a b t : ℝ) : ℝ :=
  omega * Real.sinh (omega * t) * a + Real.cosh (omega * t) * b

theorem harmonicModePosition_zero (omega a b : ℝ) :
    harmonicModePosition omega a b 0 = a := by
  simp [harmonicModePosition]

theorem harmonicModeVelocity_zero (omega a b : ℝ) :
    harmonicModeVelocity omega a b 0 = b := by
  simp [harmonicModeVelocity]

private theorem harmonic_cosh_hasDerivAt (omega t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.cosh (omega * s))
      (omega * Real.sinh (omega * t)) t := by
  convert (Real.hasDerivAt_cosh (omega * t)).comp t
    ((hasDerivAt_id t).const_mul omega) using 1 <;> ring

private theorem harmonic_sinh_hasDerivAt (omega t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.sinh (omega * s))
      (omega * Real.cosh (omega * t)) t := by
  convert (Real.hasDerivAt_sinh (omega * t)).comp t
    ((hasDerivAt_id t).const_mul omega) using 1 <;> ring

/-- The explicit harmonic mode differentiates to its displayed velocity. -/
theorem harmonicModePosition_hasDerivAt
    (omega a b t : ℝ) (hω : omega ≠ 0) :
    HasDerivAt (harmonicModePosition omega a b)
      (harmonicModeVelocity omega a b t) t := by
  have h :=
    ((harmonic_cosh_hasDerivAt omega t).mul_const a).add
      ((harmonic_sinh_hasDerivAt omega t).mul_const (b / omega))
  convert h using 1
  · rfl
  · unfold harmonicModeVelocity
    field_simp [hω]
    <;> ring

/-- The displayed velocity differentiates to omega² times the position. -/
theorem harmonicModeVelocity_hasDerivAt
    (omega a b t : ℝ) (hω : omega ≠ 0) :
    HasDerivAt (harmonicModeVelocity omega a b)
      (omega ^ 2 * harmonicModePosition omega a b t) t := by
  have h :=
    (((harmonic_sinh_hasDerivAt omega t).const_mul omega).mul_const a).add
      ((harmonic_cosh_hasDerivAt omega t).mul_const b)
  convert h using 1
  · rfl
  · unfold harmonicModePosition
    field_simp [hω]
    <;> ring

variable {ι : Type*} [Fintype ι]

/-- A finite Fourier Galerkin approximation, allowing arbitrary mixing of
the positive-frequency modes in the initial derivative b. -/
def finiteHarmonicPosition (omega : ι → ℝ) (f b : ι → ℝ)
    (i : ι) (t : ℝ) : ℝ :=
  harmonicModePosition (omega i) (f i) (b i) t

def finiteHarmonicVelocity (omega : ι → ℝ) (f b : ι → ℝ)
    (i : ι) (t : ℝ) : ℝ :=
  harmonicModeVelocity (omega i) (f i) (b i) t

/-- Initial outgoing boundary map P, expressed at the coefficient level.
No diagonalization of P is assumed. -/
def finiteHarmonicExtension (omega : ι → ℝ)
    (P : (ι → ℝ) → (ι → ℝ)) (f : ι → ℝ) (i : ι) (t : ℝ) : ℝ :=
  finiteHarmonicPosition omega f (P f) i t

/-- The only geometric condition abstracted from the exterior Green formula:
nonnegativity of the genuine boundary quadratic form. This is an independently
meaningful input, not the target continuation inequality. -/
def GreenPositive (P : (ι → ℝ) → (ι → ℝ)) : Prop :=
  ∀ f : ι → ℝ, 0 ≤ Finset.univ.sum (fun i : ι => f i * (P f) i)

/-- The explicitly constructed Galerkin evolution has the asserted ODE,
without assuming any differentiability or harmonicity of its solution. -/
theorem finiteHarmonicPosition_hasDerivAt (omega : ι → ℝ) (f b : ι → ℝ)
    (hω : ∀ i, omega i ≠ 0) (i : ι) (t : ℝ) :
    HasDerivAt (finiteHarmonicPosition omega f b i)
      (finiteHarmonicVelocity omega f b i t) t :=
  harmonicModePosition_hasDerivAt (omega i) (f i) (b i) t (hω i)

theorem finiteHarmonicVelocity_hasDerivAt (omega : ι → ℝ) (f b : ι → ℝ)
    (hω : ∀ i, omega i ≠ 0) (i : ι) (t : ℝ) :
    HasDerivAt (finiteHarmonicVelocity omega f b i)
      ((omega i)^2 * finiteHarmonicPosition omega f b i t) t :=
  harmonicModeVelocity_hasDerivAt (omega i) (f i) (b i) t (hω i)

/-- Actual finite Fourier version of Lemma 3.3:
the harmonic extension from the exterior cannot decrease its
squared boundary L² norm, even when P couples distinct Fourier modes.
No desired energy inequality is included among the hypotheses. -/
theorem finiteHarmonicExtension_energy_ge
    (omega : ι → ℝ) (hω : ∀ i, omega i ≠ 0)
    (P : (ι → ℝ) → (ι → ℝ)) (hP : GreenPositive P)
    (f : ι → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    Finset.univ.sum (fun i : ι => (f i)^2) ≤
      Finset.univ.sum (fun i : ι => (finiteHarmonicExtension omega P f i t)^2) := by
  let u : ι → ℝ → ℝ := finiteHarmonicPosition omega f (P f)
  let v : ι → ℝ → ℝ := finiteHarmonicVelocity omega f (P f)
  have hu : ∀ i s, HasDerivAt (u i) (v i s) s :=
    finiteHarmonicPosition_hasDerivAt omega f (P f) hω
  have hv : ∀ i s, HasDerivAt (v i) ((omega i)^2 * u i s) s :=
    finiteHarmonicVelocity_hasDerivAt omega f (P f) hω
  have hGreen : 0 ≤ boundaryFlux u v 0 := by
    simpa [boundaryFlux, u, v, finiteHarmonicPosition,
      finiteHarmonicVelocity, harmonicModePosition,
      harmonicModeVelocity] using (hP f)
  have hh := boundaryEnergy_ge_initial u v omega hu hv hGreen t ht
  simpa [boundaryEnergy, u, finiteHarmonicPosition,
    finiteHarmonicExtension, harmonicModePosition] using hh

end ArithCoh.Archimedean.WentworthHarmonic

end
