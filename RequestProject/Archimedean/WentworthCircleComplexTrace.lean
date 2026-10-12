module

public import RequestProject.Archimedean.WentworthCirclePeriodicTrace

set_option autoImplicit false

/-!
# Actual complex periodic tests on the normalized geometric circle

Complex-valued continuous periodic functions descend to the angle quotient;
`traceC` is their genuine L² class for Haar measure dθ/(2π).
-/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCircle
open MeasureTheory
open scoped ComplexConjugate

/-- The actual quotient function, retaining both real components. -/
def traceMapC (f : ℝ → ℂ) (hf : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi)) : C(Angle, ℂ) where
  toFun := AddCircle.liftIoc (2 * Real.pi) 0 f
  continuous_toFun := AddCircle.liftIoc_zero_continuous
    (by simpa only [zero_add] using (hp 0).symm) hf.continuousOn

theorem traceMapC_coe (f : ℝ → ℂ) (hf : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi)) (θ : ℝ)
    (hθ : θ ∈ Set.Ioc 0 (2 * Real.pi)) : traceMapC f hf hp (θ : Angle) = f θ :=
  AddCircle.liftIoc_zero_coe_apply hθ

/-- The genuine complex L² class of the supplied periodic function. -/
def traceC (f : ℝ → ℂ) (hf : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi)) : H :=
  ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ (traceMapC f hf hp)

/-- Identification with any already constructed continuous circle function. -/
theorem traceC_eq_toLp (f : ℝ → ℂ) (hf : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi)) (F : C(Angle, ℂ))
    (he : ∀ θ : ℝ, f θ = F (θ : Angle)) :
    traceC f hf hp = ContinuousMap.toLp (E := ℂ) 2 AddCircle.haarAddCircle ℂ F := by
  have hm : traceMapC f hf hp = F := by
    apply DFunLike.coe_injective
    apply AddCircle.Ioc_ext (p := 2 * Real.pi) (0 : ℝ)
    intro θ hθ
    change traceMapC f hf hp (θ : Angle) = F (θ : Angle)
    rw [traceMapC_coe f hf hp θ (by simpa only [zero_add] using hθ)]
    exact he θ
  rw [traceC, hm]

/-- No change of normalization occurs on passing to interval Fourier coefficients. -/
theorem coeff_traceC_eqOn (f : ℝ → ℂ) (hf : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi)) (n : ℤ) :
    coeff (traceC f hf hp) n = fourierCoeffOn (show 0 < 2 * Real.pi by positivity) f n := by
  rw [coeff_eq_integral, traceC, fourierCoeff_toLp]
  change fourierCoeff (AddCircle.liftIoc (2 * Real.pi) 0 f) n = _
  simpa only [zero_add] using
    (fourierCoeff_liftIoc_eq (T := 2 * Real.pi) (a := 0) f n)

/-- The Hermitian pairing is the actual normalized integral, with conjugation on
its first argument. -/
theorem traceC_inner (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g)
    (hpf : Function.Periodic f (2 * Real.pi))
    (hpg : Function.Periodic g (2 * Real.pi)) :
    inner ℂ (traceC f hf hpf) (traceC g hg hpg) =
      (2 * Real.pi)⁻¹ • ∫ θ in 0..(2 * Real.pi), g θ * conj (f θ) := by
  rw [traceC, traceC, ContinuousMap.inner_toLp, AddCircle.integral_haarAddCircle]
  have he : (fun θ : Angle => traceMapC g hg hpg θ * conj (traceMapC f hf hpf θ)) =
      AddCircle.liftIoc (2 * Real.pi) 0 (fun θ => g θ * conj (f θ)) := rfl
  rw [he, AddCircle.integral_liftIoc_eq_intervalIntegral, zero_add]

end ArithCoh.Archimedean.WentworthCircle
end
