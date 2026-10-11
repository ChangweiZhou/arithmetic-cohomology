module

public import RequestProject.Archimedean.WentworthCircleFourier

set_option autoImplicit false

/-!
# Genuine periodic real boundary data in Wentworth's complex circle L² space

The real function is embedded into complex scalars, then descended to the
actual angle quotient and passed to its genuine L² equivalence class. The
pairing formula records the probability-Haar factor 1/(2π) explicitly.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCircle

open MeasureTheory
open scoped ComplexConjugate

/-- The continuous circle function induced by a continuous 2π-periodic real function. -/
def periodicTraceMap (f : ℝ → ℝ) (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi)) : C(Angle, ℂ) where
  toFun := AddCircle.liftIoc (2 * Real.pi) 0 (fun θ => (f θ : ℂ))
  continuous_toFun := AddCircle.liftIoc_zero_continuous
    (by simpa only [zero_add] using (congrArg Complex.ofReal (hper 0)).symm)
    (Complex.continuous_ofReal.comp hf).continuousOn

/-- This trace really agrees with the supplied function on the angular interval. -/
theorem periodicTraceMap_coe (f : ℝ → ℝ) (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi)) (θ : ℝ)
    (hθ : θ ∈ Set.Ioc 0 (2 * Real.pi)) :
    periodicTraceMap f hf hper (θ : Angle) = (f θ : ℂ) := by
  change AddCircle.liftIoc (2 * Real.pi) 0 (fun θ => (f θ : ℂ)) (θ : Angle) = _
  exact AddCircle.liftIoc_zero_coe_apply hθ

/-- The actual L² class, in the same complex space as the two-sided Fourier transform. -/
def periodicTrace (f : ℝ → ℝ) (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi)) : H :=
  ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ (periodicTraceMap f hf hper)

/-- The circle L² pairing is the genuine angular integral, with its exact normalization. -/
theorem periodicTrace_inner (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hpf : Function.Periodic f (2 * Real.pi))
    (hpg : Function.Periodic g (2 * Real.pi)) :
    inner ℂ (periodicTrace f hf hpf) (periodicTrace g hg hpg) =
      (((2 * Real.pi)⁻¹ * ∫ θ in 0..(2 * Real.pi), f θ * g θ : ℝ) : ℂ) := by
  rw [periodicTrace, periodicTrace, ContinuousMap.inner_toLp,
    AddCircle.integral_haarAddCircle]
  have heq : (fun θ : Angle => periodicTraceMap g hg hpg θ *
      conj (periodicTraceMap f hf hpf θ)) =
      AddCircle.liftIoc (2 * Real.pi) 0 (fun θ => ((f θ * g θ : ℝ) : ℂ)) := by
    funext θ
    change (g (AddCircle.equivIoc (2 * Real.pi) 0 θ) : ℂ) *
      conj (f (AddCircle.equivIoc (2 * Real.pi) 0 θ) : ℂ) =
      ((f (AddCircle.equivIoc (2 * Real.pi) 0 θ) *
        g (AddCircle.equivIoc (2 * Real.pi) 0 θ) : ℝ) : ℂ)
    rw [Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]
  rw [heq, AddCircle.integral_liftIoc_eq_intervalIntegral]
  rw [zero_add]
  change (2 * Real.pi)⁻¹ • (∫ θ in 0..(2 * Real.pi), ((f θ * g θ : ℝ) : ℂ)) = _
  rw [intervalIntegral.integral_ofReal]
  simp only [Complex.real_smul, Complex.ofReal_mul]

end ArithCoh.Archimedean.WentworthCircle

end
