module

public import RequestProject.Archimedean.WentworthHarmonicGalerkinInverse
public import RequestProject.Archimedean.WentworthFourierJump
public import Mathlib.Analysis.Complex.Trigonometric

set_option autoImplicit false

/-!
# Wentworth 2008 Proposition 3.5: finite Galerkin Neumann boundary producer

This is the *operator* layer missing from the previous scalar Fourier
elimination. No hypothesis postulates the desired Neumann jump equation.
The outward boundary map P at radius one may mix all nonzero Fourier
frequencies. The initial Green-positive quadratic form is the only exterior
input needed for the energy/inverse constructions already on main.

The radial solution and its derivative are the actual cosh/sinh functions
in WentworthHarmonicFiniteGalerkin. The new Neumann map is built from that
derivative. Its transfer identity is obtained from cosh²-sinh²=1, not from
an unverified PDE boundary equation or a commutation assumption on P.

This remains a finite-frequency Galerkin theorem; construction of the
geometric Riemann-surface P and its L² boundary trace is still open.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthHarmonic

variable {ι : Type*} [Fintype ι]

/-- Actual *derivative* of the finite-frequency harmonic continuation,
rather than an independently assumed inner Neumann operator. -/
def finiteHarmonicNeumannLinear (omega : ι → ℝ)
    (P : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (t : ℝ) :
    (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun := fun f i => finiteHarmonicVelocity omega f (P f) i t
  map_add' := by
    intro f g
    ext i
    simp only [finiteHarmonicVelocity, harmonicModeVelocity,
      Pi.add_apply, map_add]
    ring
  map_smul' := by
    intro c f
    ext i
    simp only [finiteHarmonicVelocity, harmonicModeVelocity,
      Pi.smul_apply, smul_eq_mul, map_smul, RingHom.id_apply]
    ring

/-- The hyperbolic Wronskian is one. This is the geometric annular
counterpart of WentworthFourier.uPlus_sq_sub_uMinus_sq, already on main. -/
theorem harmonicMode_wronskian (omega t : ℝ) :
    (Real.cosh (omega * t))^2 - (Real.sinh (omega * t))^2 = 1 :=
  Real.cosh_sq_sub_sinh_sq _

/-- Algebraic Green transfer equality in a single mode, *without*
the invalid assumption that the exterior P is Fourier diagonal.
Unlike the older scalar elimination, the output and input coordinates
are distinct: g=c*a+(s/w)*b, h=w*s*a+c*b. -/
private theorem harmonicMode_neumann_elimination
    (w c s a b : ℝ) (hw : w ≠ 0) (hc : c^2 - s^2 = 1) :
    s * (w * s * a + c * b) =
      w * c * (c * a + s * (b / w)) - w * a := by
  have hs : s^2 = c^2 - 1 := by linarith
  calc
    s * (w * s * a + c * b) = w * a * s^2 + c * s * b := by ring
    _ = w * a * (c^2 - 1) + c * s * b := by rw [hs]
    _ = w * c * (c * a + s * (b / w)) - w * a := by
      field_simp [hw]
      ring

/-- The *actual* radial derivative satisfies the second boundary equation
from Wentworth Proposition 3.5, mode by mode, even when P mixes modes.
No Neumann equation is introduced as an assumption. -/
theorem finiteHarmonic_neumann_transfer
    (omega : ι → ℝ) (hω : ∀ i, omega i ≠ 0)
    (P : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (t : ℝ)
    (f : ι → ℝ) (i : ι) :
    Real.sinh (omega i * t) * (finiteHarmonicNeumannLinear omega P t f i) =
      omega i * Real.cosh (omega i * t) *
        (finiteHarmonicExtensionLinear omega P t f i) - omega i * f i := by
  change
    Real.sinh (omega i * t) *
      (omega i * Real.sinh (omega i * t) * f i +
        Real.cosh (omega i * t) * (P f) i) =
    omega i * Real.cosh (omega i * t) *
      (Real.cosh (omega i * t) * f i +
        Real.sinh (omega i * t) * ((P f) i / omega i)) -
    omega i * f i
  exact harmonicMode_neumann_elimination
    (omega i) (Real.cosh (omega i * t)) (Real.sinh (omega i * t))
    (f i) ((P f) i) (hω i) (harmonicMode_wronskian (omega i) t)

/-- The inner Neumann map is constructed, not postulated: differentiate
the harmonic continuation at t, then evaluate the input by its *actual
finite Galerkin inverse*. -/
def finiteHarmonicInteriorNeumannLinear
    (omega : ι → ℝ) (hω : ∀ i, omega i ≠ 0)
    (P : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hGreen : GreenPositive (fun f => P f))
    (t : ℝ) (ht : 0 ≤ t) :
    (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  (finiteHarmonicNeumannLinear omega P t).comp
    (finiteHarmonicExtensionEquiv omega hω P hGreen t ht).symm.toLinearMap

/-- Full Green positivity holds also on the new inner boundary. We do
not assume this for the Neumann map; the positive exterior Green pairing
propagates by the derivative-of-flux theorem already proved on main. -/
theorem finiteHarmonic_neumann_green_pairing
    (omega : ι → ℝ) (hω : ∀ i, omega i ≠ 0)
    (P : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hGreen : GreenPositive (fun f => P f))
    (t : ℝ) (ht : 0 ≤ t) (f : ι → ℝ) :
    0 ≤ Finset.univ.sum (fun i : ι =>
      finiteHarmonicExtensionLinear omega P t f i *
        finiteHarmonicNeumannLinear omega P t f i) := by
  let u : ι → ℝ → ℝ := finiteHarmonicPosition omega f (P f)
  let v : ι → ℝ → ℝ := finiteHarmonicVelocity omega f (P f)
  have hu : ∀ i s, HasDerivAt (u i) (v i s) s :=
    finiteHarmonicPosition_hasDerivAt omega f (P f) hω
  have hv : ∀ i s, HasDerivAt (v i) ((omega i)^2 * u i s) s :=
    finiteHarmonicVelocity_hasDerivAt omega f (P f) hω
  have h0 : 0 ≤ boundaryFlux u v 0 := by
    simpa [boundaryFlux, u, v, finiteHarmonicPosition,
      finiteHarmonicVelocity, harmonicModePosition,
      harmonicModeVelocity] using (hGreen f)
  have h := h0.trans ((boundaryFlux_monotone u v omega hu hv) ht)
  simpa [boundaryFlux, u, v, finiteHarmonicPosition,
    finiteHarmonicVelocity, finiteHarmonicExtensionLinear,
    finiteHarmonicNeumannLinear, finiteHarmonicExtension] using h

/-- The constructed inner Neumann map is Green-positive, including
frequency-mixing P. This follows from the *actual* finite inverse,
without assuming symmetry, diagonalization, or new analytic data. -/
theorem finiteHarmonicInteriorNeumann_green_positive
    (omega : ι → ℝ) (hω : ∀ i, omega i ≠ 0)
    (P : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hGreen : GreenPositive (fun f => P f))
    (t : ℝ) (ht : 0 ≤ t) :
    GreenPositive (fun g => finiteHarmonicInteriorNeumannLinear omega hω P hGreen t ht g) := by
  intro g
  let E := finiteHarmonicExtensionEquiv omega hω P hGreen t ht
  let f := E.symm g
  have hE : (finiteHarmonicExtensionLinear omega P t) f = g :=
    E.apply_symm_apply g
  have hg : ∀ i : ι, (finiteHarmonicExtensionLinear omega P t f) i = g i :=
    fun i => congrFun hE i
  have h := finiteHarmonic_neumann_green_pairing omega hω P hGreen t ht f
  simpa only [finiteHarmonicInteriorNeumannLinear,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, f, hg] using h

end ArithCoh.Archimedean.WentworthHarmonic

end
