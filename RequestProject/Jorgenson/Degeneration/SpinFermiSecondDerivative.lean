module
public import RequestProject.Jorgenson.Degeneration.SpinComplexRadialPullback
public import RequestProject.Jorgenson.Degeneration.SpinCollarSecondOrderModes
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem complexRadialPullback_second_derivative {a : ℝ} (ha : a ≠ 0)
    (v v₁ v₂ : ℝ → ℂ) (hv : ∀ s, HasDerivAt v (v₁ s) s)
    (hv₁ : ∀ s, HasDerivAt v₁ (v₂ s) s) (r : ℝ) :
    HasDerivAt (deriv (complexRadialPullback a v))
      ((1 / (a * Real.cosh r) : ℂ)^2 * v₂ (orientedCoordinate a r) -
        (Real.sinh r / (a * Real.cosh r ^ 2) : ℝ) * v₁ (orientedCoordinate a r)) r := by
  have he : deriv (complexRadialPullback a v) = fun t =>
      ((1 / (a * Real.cosh t) : ℝ) : ℂ) * v₁ (orientedCoordinate a t) := by
    funext t
    simpa only [Complex.real_smul] using
      (complexRadialPullback_deriv ha v t (v₁ (orientedCoordinate a t)) (hv _)).deriv
  have hn : a * Real.cosh r ≠ 0 := mul_ne_zero ha (Real.cosh_pos r).ne'
  have hq := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r
    (((hasDerivAt_const r a).mul (Real.hasDerivAt_cosh r)).inv hn)
  have hc := (hv₁ (orientedCoordinate a r)).scomp r (orientedCoordinate_deriv ha r)
  rw [he]
  convert hq.mul hc using 1
  · funext t
    simp only [one_div]
    rfl
  · simp only [Complex.real_smul, Function.comp_apply, Pi.mul_apply, Pi.inv_apply, Complex.ofRealCLM_apply]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr ha, Complex.ofReal_ne_zero.mpr (Real.cosh_pos r).ne']
    <;> ring
end ArithCoh.Jorgenson.Degeneration.Spin
