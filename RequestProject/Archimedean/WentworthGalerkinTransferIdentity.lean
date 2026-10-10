module

public import RequestProject.Archimedean.WentworthGalerkinNeumann

set_option autoImplicit false

/-!
# Wentworth Proposition 3.5: operator-valued finite Galerkin identity

The prior merged scalar calculation is not valid as a matrix proof when the
exterior Neumann P mixes frequencies. Here the *actual* Galerkin extension E,
derivative N, and inverse E⁻¹ are used to prove an equality of linear maps:

  N ∘ E⁻¹ = - V T⁻¹ + V (U⁻)⁻¹ ∘ E⁻¹,

in the positive-frequency real coefficient convention
  V_i = omega_i,  T⁻¹_i = -cosh(omega_i*t)/sinh(omega_i*t),
  (U⁻)⁻¹_i = -1/sinh(omega_i*t).

The right factor E⁻¹ stays on the RIGHT; it is never commuted past the
diagonal multipliers, and P is not required to be diagonal or symmetric.

The geometric boundary trace, zero Fourier mode and infinite L² operator
remain independent proofs to be constructed.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthHarmonic

variable {ι : Type*} [Fintype ι]

/-- Cosh/sinh denominator is strictly positive for positive time and
positive Fourier frequency. -/
theorem harmonic_sinh_pos (omega t : ℝ) (hω : 0 < omega) (ht : 0 < t) :
    0 < Real.sinh (omega * t) :=
  Real.sinh_pos_iff.mpr (mul_pos hω ht)

/-- The actual constructed inner Neumann map equals the multiplier
expression after *right composing* with the actual finite inverse. -/
theorem finiteHarmonicInteriorNeumann_ratio
    (omega : ι → ℝ) (hωpos : ∀ i, 0 < omega i)
    (P : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hGreen : GreenPositive (fun f => P f))
    (t : ℝ) (ht : 0 < t) (g : ι → ℝ) (i : ι) :
    (finiteHarmonicInteriorNeumannLinear omega
      (fun j => (hωpos j).ne') P hGreen t ht.le g) i =
      (omega i * Real.cosh (omega i * t) * g i -
        omega i * ((finiteHarmonicExtensionEquiv omega
          (fun j => (hωpos j).ne') P hGreen t ht.le).symm g) i) /
        Real.sinh (omega i * t) := by
  let hω : ∀ i, omega i ≠ 0 := fun j => (hωpos j).ne'
  let E := finiteHarmonicExtensionEquiv omega hω P hGreen t ht.le
  let f := E.symm g
  have hEf : (finiteHarmonicExtensionLinear omega P t) f = g :=
    E.apply_symm_apply g
  have hEfi : (finiteHarmonicExtensionLinear omega P t f) i = g i :=
    congrFun hEf i
  have hMode := finiteHarmonic_neumann_transfer omega hω P t f i
  rw [hEfi] at hMode
  have hs : Real.sinh (omega i * t) ≠ 0 :=
    ne_of_gt (harmonic_sinh_pos (omega i) t (hωpos i) ht)
  change (finiteHarmonicNeumannLinear omega P t f) i =
    (omega i * Real.cosh (omega i * t) * g i - omega i * f i) /
      Real.sinh (omega i * t)
  apply (eq_div_iff hs).2
  calc
    (finiteHarmonicNeumannLinear omega P t f) i *
        Real.sinh (omega i * t) =
      Real.sinh (omega i * t) *
        (finiteHarmonicNeumannLinear omega P t f) i := by ring
    _ = omega i * Real.cosh (omega i * t) * g i - omega i * f i := hMode

/-- An explicit diagonal linear multiplier on finite Fourier coefficient
vectors. The only available commuting relations concern *diagonal* maps,
not the exterior P or the full extension E. -/
def finiteFourierDiagonal (coeff : ι → ℝ) :
    (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun := fun f i => coeff i * f i
  map_add' := by
    intro f g
    ext i
    simp only [Pi.add_apply]
    ring
  map_smul' := by
    intro c f
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The Wentworth universal Fourier piece: V coth(omega*t). -/
def finiteWentworthUniversal (omega : ι → ℝ) (t : ℝ) :
    (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  finiteFourierDiagonal (fun i =>
    omega i * Real.cosh (omega i * t) / Real.sinh (omega i * t))

/-- The transfer Fourier factor V csch(omega*t), before composing E⁻¹. -/
def finiteWentworthTransfer (omega : ι → ℝ) (t : ℝ) :
    (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  finiteFourierDiagonal (fun i =>
    omega i / Real.sinh (omega i * t))

/-- Exact finite-mode Proposition 3.5: the outer-to-inner Neumann map
agrees with the universal annular multiplier minus the Fourier transfer
factor times the *actual* mixed-mode inverse E⁻¹. -/
theorem finiteHarmonicInteriorNeumann_operator_identity
    (omega : ι → ℝ) (hωpos : ∀ i, 0 < omega i)
    (P : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hGreen : GreenPositive (fun f => P f))
    (t : ℝ) (ht : 0 < t) :
    finiteHarmonicInteriorNeumannLinear omega
        (fun i => (hωpos i).ne') P hGreen t ht.le =
      finiteWentworthUniversal omega t -
        (finiteWentworthTransfer omega t).comp
          (finiteHarmonicExtensionEquiv omega
            (fun i => (hωpos i).ne') P hGreen t ht.le).symm.toLinearMap := by
  apply LinearMap.ext
  intro g
  funext i
  have hi := finiteHarmonicInteriorNeumann_ratio omega hωpos P hGreen t ht g i
  have hs : Real.sinh (omega i * t) ≠ 0 :=
    ne_of_gt (harmonic_sinh_pos (omega i) t (hωpos i) ht)
  change
    (finiteHarmonicInteriorNeumannLinear omega
      (fun j => (hωpos j).ne') P hGreen t ht.le g) i =
    (omega i * Real.cosh (omega i * t) / Real.sinh (omega i * t)) * g i -
      (omega i / Real.sinh (omega i * t)) *
        ((finiteHarmonicExtensionEquiv omega
          (fun j => (hωpos j).ne') P hGreen t ht.le).symm g) i
  rw [hi]
  field_simp [hs]

/-- The literal sign convention of Wentworth Proposition 3.5:
T⁻¹=-coth and (U⁻)⁻¹=-csch in the positive-frequency real basis. -/
def finiteWentworthTInverse (omega : ι → ℝ) (t : ℝ) :
    (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  finiteFourierDiagonal (fun i =>
    -(Real.cosh (omega i * t) / Real.sinh (omega i * t)))

def finiteWentworthUMinusInverse (omega : ι → ℝ) (t : ℝ) :
    (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  finiteFourierDiagonal (fun i =>
    -(1 / Real.sinh (omega i * t)))

/-- An operator (not scalar) equality in Wentworth's exact sign convention.
The term E⁻¹ is on the right; there is no illicit commutation with P. -/
theorem finiteWentworth_proposition35_operator
    (omega : ι → ℝ) (hωpos : ∀ i, 0 < omega i)
    (P : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hGreen : GreenPositive (fun f => P f))
    (t : ℝ) (ht : 0 < t) :
    finiteHarmonicInteriorNeumannLinear omega
        (fun i => (hωpos i).ne') P hGreen t ht.le =
      -((finiteFourierDiagonal omega).comp
        (finiteWentworthTInverse omega t)) +
      ((finiteFourierDiagonal omega).comp
        (finiteWentworthUMinusInverse omega t)).comp
          (finiteHarmonicExtensionEquiv omega
            (fun i => (hωpos i).ne') P hGreen t ht.le).symm.toLinearMap := by
  rw [finiteHarmonicInteriorNeumann_operator_identity omega hωpos P hGreen t ht]
  apply LinearMap.ext
  intro g
  funext i
  simp only [LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.add_apply,
    LinearMap.comp_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
  change
    (omega i * Real.cosh (omega i * t) / Real.sinh (omega i * t)) * g i -
      (omega i / Real.sinh (omega i * t)) *
        ((finiteHarmonicExtensionEquiv omega
          (fun j => (hωpos j).ne') P hGreen t ht.le).symm g) i =
    -(omega i * (-(Real.cosh (omega i * t) /
        Real.sinh (omega i * t))) * g i) +
      omega i * (-(1 / Real.sinh (omega i * t))) *
        ((finiteHarmonicExtensionEquiv omega
          (fun j => (hωpos j).ne') P hGreen t ht.le).symm g) i
  ring

end ArithCoh.Archimedean.WentworthHarmonic

end
