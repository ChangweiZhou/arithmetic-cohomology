module

public import RequestProject.Jorgenson.Degeneration.TowerDualFormsLog
public import RequestProject.Theta.Surface.CupTorusPrimitive

/-!
# Route D (part (a)): forms with a potential modulo `ℤ` have integral periods

For a `C^∞` form `β` with a potential modulo `ℤ` (`ModPotential β`), the function
`u = e(Φ) = cos 2πΦ + i sin 2πΦ` is a nonvanishing `C^∞` function (`modPotentialFn`) with
`(1/2π) Im (du/u) = β` in every chart (`argForm_modPotentialFn_coeff`); hence
**`chainPeriod_int_of_modPotential`**: the periods of `β` on closed chart chains are integers.
-/

@[expose] public noncomputable section

open Set Complex Filter Metric
open scoped Topology ContDiff

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerDualForms

open ArithCoh.Theta ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials

universe u

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}

/-- `x ↦ cos 2πx`. -/
def cos2π (x : ℝ) : ℝ := Real.cos (2 * Real.pi * x)

/-- `x ↦ sin 2πx`. -/
def sin2π (x : ℝ) : ℝ := Real.sin (2 * Real.pi * x)

theorem cos2π_periodic : Function.Periodic cos2π 1 := fun x => by
  simp only [cos2π, mul_add, mul_one, Real.cos_add_two_pi]

theorem sin2π_periodic : Function.Periodic sin2π 1 := fun x => by
  simp only [sin2π, mul_add, mul_one, Real.sin_add_two_pi]

theorem cos2π_contDiff : ContDiff ℝ ∞ cos2π :=
  Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)

theorem sin2π_contDiff : ContDiff ℝ ∞ sin2π :=
  Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

theorem hasDerivAt_cos2π (x : ℝ) : HasDerivAt cos2π (-(2 * Real.pi) * sin2π x) x := by
  have h := ((hasDerivAt_id x).const_mul (2 * Real.pi)).cos
  convert h using 1
  simp only [sin2π, mul_one, id]
  ring

theorem hasDerivAt_sin2π (x : ℝ) : HasDerivAt sin2π (2 * Real.pi * cos2π x) x := by
  have h := ((hasDerivAt_id x).const_mul (2 * Real.pi)).sin
  convert h using 1
  simp only [cos2π, mul_one, id]
  ring

theorem deriv_cos2π (x : ℝ) : deriv cos2π x = -(2 * Real.pi) * sin2π x :=
  (hasDerivAt_cos2π x).deriv

theorem deriv_sin2π (x : ℝ) : deriv sin2π x = 2 * Real.pi * cos2π x :=
  (hasDerivAt_sin2π x).deriv

variable {β : SmoothRealForm S}

/-- **The function `e(Φ)`** of a potential modulo `ℤ`. -/
def modPotentialFn (Φ : ModPotential β) : NonvanishingFn S where
  u p := ((cos2π (Φ.Φ p) : ℝ) : ℂ) + ((sin2π (Φ.Φ p) : ℝ) : ℂ) * I
  smooth i w hw := by
    have hc := (Φ.chartSmooth_comp cos2π_periodic cos2π_contDiff i).contDiffAt
      ((S.chart i).open_target.mem_nhds hw)
    have hs := (Φ.chartSmooth_comp sin2π_periodic sin2π_contDiff i).contDiffAt
      ((S.chart i).open_target.mem_nhds hw)
    exact (ofRealCLM.contDiff.contDiffAt.comp w hc).add
      ((ofRealCLM.contDiff.contDiffAt.comp w hs).mul (contDiffAt_const (c := I)))
  ne_zero p := by
    intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp at h1 h2
    have := Real.cos_sq_add_sin_sq (2 * Real.pi * Φ.Φ p)
    simp only [cos2π, sin2π] at h1 h2
    rw [h1, h2] at this
    norm_num at this

/-- **`(1/2π) Im (du/u) = β`** for `u = e(Φ)`. -/
theorem argForm_modPotentialFn_coeff (Φ : ModPotential β) {i : S.ι} {z : ℂ}
    (hz : z ∈ (S.chart i).target) : (modPotentialFn Φ).argForm.coeff i z = β.coeff i z := by
  set c := Φ.Φ ((S.chart i).symm z)
  have hc := Φ.hasFDerivAt_comp cos2π_periodic (cos2π_contDiff.differentiable (by simp)) hz
  have hs := Φ.hasFDerivAt_comp sin2π_periodic (sin2π_contDiff.differentiable (by simp)) hz
  rw [deriv_cos2π] at hc
  rw [deriv_sin2π] at hs
  have hG : HasFDerivAt ((modPotentialFn Φ).G i)
      (ofRealCLM.comp ((-(2 * Real.pi) * sin2π c) • β.coeff i z) +
        (ofRealCLM.comp ((2 * Real.pi * cos2π c) • β.coeff i z)).smulRight I) z := by
    have h1 := ofRealCLM.hasFDerivAt.comp z hc
    have h2 := (ofRealCLM.hasFDerivAt.comp z hs).mul_const I
    convert h1.add h2 using 1
    ext v
    simp [c]
    ring
  have hGz : (modPotentialFn Φ).G i z = ((cos2π c : ℝ) : ℂ) + ((sin2π c : ℝ) : ℂ) * I := rfl
  have hne : (modPotentialFn Φ).G i z ≠ 0 := (modPotentialFn Φ).ne_zero _
  refine ContinuousLinearMap.ext fun v => ?_
  change (2 * Real.pi)⁻¹ * (((modPotentialFn Φ).G i z)⁻¹ *
    fderiv ℝ ((modPotentialFn Φ).G i) z v).im = β.coeff i z v
  rw [hG.fderiv]
  have hkey : ((modPotentialFn Φ).G i z)⁻¹ *
      (ofRealCLM.comp ((-(2 * Real.pi) * sin2π c) • β.coeff i z) +
        (ofRealCLM.comp ((2 * Real.pi * cos2π c) • β.coeff i z)).smulRight I) v =
      ((2 * Real.pi * β.coeff i z v : ℝ) : ℂ) * I := by
    rw [inv_mul_eq_iff_eq_mul₀ hne, hGz]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, ofRealCLM_apply,
      smul_eq_mul]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hkey]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_one, mul_zero, add_zero]
  field_simp

/-- **A form with a potential modulo `ℤ` has integral periods on closed chart chains.** -/
theorem chainPeriod_int_of_modPotential (Φ : ModPotential β) (δ : ChartLoop S) :
    ∃ n : ℤ, β.chainPeriod δ.chain = n := by
  obtain ⟨n, hn⟩ := (modPotentialFn Φ).argForm_chainPeriod_mem δ
  refine ⟨n, Eq.trans ?_ hn⟩
  unfold SmoothRealForm.chainPeriod
  refine Finset.sum_congr rfl fun k _ => intervalIntegral.integral_congr fun t ht => ?_
  change β.coeff _ _ _ = (modPotentialFn Φ).argForm.coeff _ _ _
  rw [argForm_modPotentialFn_coeff Φ (δ.chain.mem k ht)]

end ArithCoh.Jorgenson.Degeneration.TowerDualForms
