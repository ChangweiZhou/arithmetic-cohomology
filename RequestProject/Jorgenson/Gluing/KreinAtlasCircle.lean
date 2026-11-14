module

public import RequestProject.Jorgenson.Gluing.KreinAtlasForm
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# The boundary space of a circle and the trace inequality on the flat cylinder (item B4c, part 2)

The Krein data (`Gluing/KreinForm.lean`) need a bounded surjective trace map `γ` from the form
domain to a boundary Hilbert space `B`. For a cut along a circle `Σ = {s = 0}` in the exact flat
cylinder chart `ζ = s + iθ` (the situation after `flatNeckWeight`, where the metric is
`|dζ|²`), separation of variables writes a section as `u = Σₙ gₙ(s) e^{i νₙ θ}`, with
`νₙ = n + τ` (`τ = 0` scalar, `τ = 1/2` Neveu–Schwarz). Per unit angle,
`|∂_ζ̄ (g e^{iνθ})|² = ¼ |g' − ν g|²`.

**Boundary space.** `CircleTraceSpace = Realify (ℓ²(ℤ, ℂ))`: the boundary datum
`φ = Σ φₙ e^{iνₙθ}` is stored through its `H^{1/2}`-normalized Fourier coefficients
`√(max 1 |νₙ|) · φₙ`, so `CircleTraceSpace ≅ H^{1/2}(S¹)` isometrically for the norm
`Σ max(1, |νₙ|) |φₙ|²`.

**Trace inequality (proved).**
* `modeDbarEnergy_eq`: `∫ |g' − ν g|² = ∫ |g'|² + ν² ∫ |g|²` (whole line, `g ∈ C¹_c`).
* `mul_norm_sq_le_halfLine`: `k |g(0)|² ≤ ∫₀^∞ (|g'|² + k² |g|²)` for `k > 0`.
* `traceWeight_mul_norm_sq_le`: `max(1,|ν|) |g(0)|² ≤ ∫ |g' − ν g|² + ∫ |g|²`: the boundary
  value of one mode is controlled by that mode's graph norm (`4·∂̄`-energy plus `L²`).
* `cylinderTrace` / `norm_sq_cylinderTrace_le`: for a finite Fourier family the trace
  `(√(max 1 |νₙ|) gₙ(0))ₙ ∈ CircleTraceSpace` satisfies
  `‖γ u‖² ≤ Σₙ (∫ |gₙ' − νₙ gₙ|² + ∫ |gₙ|²)`, the flat-cylinder graph norm of `u`
  (up to the factor `2π` of Parseval in `θ`).
* `halfCylinder_extension_energy`: the decaying profile `c e^{-ks}` has half-cylinder energy
  `∫₀^∞ (|g'|² + k²|g|²) = k |c|²`, matching the half-cylinder DtN value `κ` of
  `NSCylinderDtN` and showing the weight `max(1, |ν|)` is sharp (`H^{1/2}` is the trace space).

**What remains** (not done here): (i) Fourier decomposition of AtlasPort smooth sections in the
flat neck chart (the chart coefficient of `complexFibreLineEnergySectionEquiv` restricted to the
annulus, and Parseval in `θ` identifying the modewise sums with the chart integrals of
`complexFibreIntegratedDbarEnergy` / `ScalarEnergy` for sections supported in the chart, plus a
cutoff for general sections); (ii) the continuous extension of `cylinderTrace` from smooth
sections to the completed graph `complexFibreIntegratedGlobalGraph` (by density,
`complexFibreIntegratedGlobalGraphOfSmooth_denseRange`); (iii) surjectivity, via the cut-off
extension `χ(s) Σ φₙ e^{-kₙ|s|} e^{iνₙθ}` (energy bound from `halfCylinder_extension_energy`).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ENNReal
open Filter Topology MeasureTheory Set

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.KreinAtlas

/-! ### One Fourier mode on the flat cylinder -/

section Mode

variable {g : ℝ → ℂ}

/-- `4 ×` the ∂̄-energy (per unit angle) of the mode `g(s) e^{iνθ}`: `∫ |g' − ν g|²`. -/
def modeDbarEnergy (ν : ℝ) (g : ℝ → ℂ) : ℝ := ∫ s, ‖deriv g s - (ν : ℂ) * g s‖ ^ 2

/-- The `L²` norm squared (per unit angle) of the mode. -/
def modeL2 (g : ℝ → ℂ) : ℝ := ∫ s, ‖g s‖ ^ 2

/-- The `H^{1/2}` weight of the frequency `ν`. -/
def traceWeight (ν : ℝ) : ℝ := max 1 |ν|

theorem traceWeight_pos (ν : ℝ) : 0 < traceWeight ν := lt_max_of_lt_left one_pos

theorem traceWeight_sq_le (ν : ℝ) : traceWeight ν ^ 2 ≤ ν ^ 2 + 1 := by
  unfold traceWeight
  rcases le_total 1 |ν| with h | h
  · rw [max_eq_right h, sq_abs]; linarith
  · rw [max_eq_left h]; nlinarith [sq_nonneg ν]

variable (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
include hg hc

theorem mode_differentiable : Differentiable ℝ g := hg.differentiable one_ne_zero

theorem mode_continuous_deriv : Continuous (deriv g) := hg.continuous_deriv le_rfl

theorem mode_hasDerivAt (x : ℝ) : HasDerivAt g (deriv g x) x :=
  ((mode_differentiable hg hc) x).hasDerivAt

theorem mode_hasDerivAt_norm_sq (x : ℝ) :
    HasDerivAt (fun s => ‖g s‖ ^ 2) (2 * ⟪g x, deriv g x⟫_ℝ) x :=
  (mode_hasDerivAt hg hc x).norm_sq

theorem mode_integrable_norm_sq : Integrable fun s => ‖g s‖ ^ 2 :=
  (hg.continuous.norm.pow 2).integrable_of_hasCompactSupport
    (hc.norm.comp_left (g := fun r : ℝ => r ^ 2) (by simp))

theorem mode_integrable_norm_sq_deriv : Integrable fun s => ‖deriv g s‖ ^ 2 :=
  ((mode_continuous_deriv hg hc).norm.pow 2).integrable_of_hasCompactSupport
    (hc.deriv.norm.comp_left (g := fun r : ℝ => r ^ 2) (by simp))

theorem mode_integrable_inner : Integrable fun s => 2 * ⟪g s, deriv g s⟫_ℝ := by
  refine (continuous_const.mul (hg.continuous.inner (mode_continuous_deriv hg hc))).integrable_of_hasCompactSupport ?_
  exact hc.mono fun s hs h0 => hs (by simp [h0])

/-- `∫ (|g|²)' = 0` on the whole line. -/
theorem integral_inner_deriv_eq_zero : ∫ s, 2 * ⟪g s, deriv g s⟫_ℝ = 0 :=
  integral_eq_zero_of_hasDerivAt_of_integrable (mode_hasDerivAt_norm_sq hg hc)
    (mode_integrable_inner hg hc) (mode_integrable_norm_sq hg hc)

/-- **Mode energy identity**: `∫ |g' − ν g|² = ∫ |g'|² + ν² ∫ |g|²` (flat cylinder, compact
support). -/
theorem modeDbarEnergy_eq (ν : ℝ) :
    modeDbarEnergy ν g = (∫ s, ‖deriv g s‖ ^ 2) + ν ^ 2 * ∫ s, ‖g s‖ ^ 2 := by
  have hpt : ∀ s, ‖deriv g s - (ν : ℂ) * g s‖ ^ 2 =
      ‖deriv g s‖ ^ 2 + ν ^ 2 * ‖g s‖ ^ 2 - ν * (2 * ⟪g s, deriv g s⟫_ℝ) := fun s => by
    rw [show (ν : ℂ) * g s = ν • g s from (Complex.real_smul).symm, norm_sub_sq_real,
      inner_smul_right, norm_smul, real_inner_comm, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  unfold modeDbarEnergy
  simp only [hpt]
  have iA : Integrable (fun s => ‖deriv g s‖ ^ 2 + ν ^ 2 * ‖g s‖ ^ 2) :=
    (mode_integrable_norm_sq_deriv hg hc).add ((mode_integrable_norm_sq hg hc).const_mul _)
  have iB : Integrable (fun s => ν * (2 * ⟪g s, deriv g s⟫_ℝ)) :=
    (mode_integrable_inner hg hc).const_mul ν
  rw [integral_sub iA iB,
    integral_add (mode_integrable_norm_sq_deriv hg hc) ((mode_integrable_norm_sq hg hc).const_mul _),
    integral_const_mul, integral_const_mul, integral_inner_deriv_eq_zero hg hc]
  ring

/-- **Half-line trace inequality**: `k |g(0)|² ≤ ∫₀^∞ (|g'|² + k² |g|²)`. -/
theorem mul_norm_sq_le_halfLine {k : ℝ} (hk : 0 < k) :
    k * ‖g 0‖ ^ 2 ≤ ∫ s in Ioi 0, (‖deriv g s‖ ^ 2 + k ^ 2 * ‖g s‖ ^ 2) := by
  -- `‖g 0‖² = -∫₀^∞ 2 ⟪g, g'⟫`
  have htend : Tendsto (fun s => ‖g s‖ ^ 2) atTop (𝓝 0) :=
    (HasCompactSupport.is_zero_at_infty
      (hc.norm.comp_left (g := fun r : ℝ => r ^ 2) (by simp))).mono_left atTop_le_cocompact
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0)
    ((hg.continuous.norm.pow 2).continuousWithinAt)
    (fun x _ => mode_hasDerivAt_norm_sq hg hc x) (mode_integrable_inner hg hc).integrableOn htend
  have hI : IntegrableOn (fun s => ‖deriv g s‖ ^ 2 + k ^ 2 * ‖g s‖ ^ 2) (Ioi 0) :=
    ((mode_integrable_norm_sq_deriv hg hc).add
      ((mode_integrable_norm_sq hg hc).const_mul _)).integrableOn
  have hpt : ∀ s, -(k * (2 * ⟪g s, deriv g s⟫_ℝ)) ≤ ‖deriv g s‖ ^ 2 + k ^ 2 * ‖g s‖ ^ 2 := by
    intro s
    have h1 := abs_real_inner_le_norm (g s) (deriv g s)
    have h2 := neg_abs_le ⟪g s, deriv g s⟫_ℝ
    nlinarith [sq_nonneg (k * ‖g s‖ - ‖deriv g s‖), norm_nonneg (g s), norm_nonneg (deriv g s)]
  calc k * ‖g 0‖ ^ 2 = ∫ s in Ioi 0, -(k * (2 * ⟪g s, deriv g s⟫_ℝ)) := by
        rw [integral_neg, integral_const_mul, hftc]; ring
    _ ≤ _ := setIntegral_mono_on ((mode_integrable_inner hg hc).integrableOn.const_mul k).neg hI
        measurableSet_Ioi (fun s _ => hpt s)

/-- **Trace inequality for one mode**: `max(1,|ν|) |g(0)|² ≤ ∫ |g' − ν g|² + ∫ |g|²`. -/
theorem traceWeight_mul_norm_sq_le (ν : ℝ) :
    traceWeight ν * ‖g 0‖ ^ 2 ≤ modeDbarEnergy ν g + modeL2 g := by
  have h1 := mul_norm_sq_le_halfLine hg hc (traceWeight_pos ν)
  have hint : Integrable fun s => ‖deriv g s‖ ^ 2 + (ν ^ 2 + 1) * ‖g s‖ ^ 2 :=
    (mode_integrable_norm_sq_deriv hg hc).add ((mode_integrable_norm_sq hg hc).const_mul _)
  have h2 : ∫ s in Ioi 0, (‖deriv g s‖ ^ 2 + traceWeight ν ^ 2 * ‖g s‖ ^ 2) ≤
      ∫ s in Ioi 0, (‖deriv g s‖ ^ 2 + (ν ^ 2 + 1) * ‖g s‖ ^ 2) :=
    setIntegral_mono_on (((mode_integrable_norm_sq_deriv hg hc).add
      ((mode_integrable_norm_sq hg hc).const_mul _)).integrableOn) hint.integrableOn
      measurableSet_Ioi (fun s _ => by
        nlinarith [traceWeight_sq_le ν, sq_nonneg ‖g s‖])
  have h3 : ∫ s in Ioi 0, (‖deriv g s‖ ^ 2 + (ν ^ 2 + 1) * ‖g s‖ ^ 2) ≤
      ∫ s, (‖deriv g s‖ ^ 2 + (ν ^ 2 + 1) * ‖g s‖ ^ 2) :=
    setIntegral_le_integral hint (Eventually.of_forall fun s => by positivity)
  have h4 : ∫ s, (‖deriv g s‖ ^ 2 + (ν ^ 2 + 1) * ‖g s‖ ^ 2) = modeDbarEnergy ν g + modeL2 g := by
    rw [modeDbarEnergy_eq hg hc, modeL2, integral_add (mode_integrable_norm_sq_deriv hg hc)
      ((mode_integrable_norm_sq hg hc).const_mul _), integral_const_mul]
    ring
  linarith

end Mode

/-! ### The boundary space and the trace of a finite Fourier family -/

/-- The boundary Hilbert space of a circle: `H^{1/2}`-normalized Fourier coefficients in
`ℓ²(ℤ, ℂ)`, realified (the Krein library is real). -/
abbrev CircleTraceSpace : Type := Realify (lp (fun _ : ℤ => ℂ) 2)

/-- The trace on the cut `{s = 0}` of the finite Fourier family `u = Σ_{n ∈ S} gₙ(s) e^{iνₙθ}`,
`νₙ = n + τ`: the coefficients `√(max 1 |νₙ|) · gₙ(0)`. -/
def cylinderTrace (τ : ℝ) (S : Finset ℤ) (g : ℤ → ℝ → ℂ) : CircleTraceSpace :=
  Realify.up (∑ n ∈ S, lp.single 2 n (((Real.sqrt (traceWeight (n + τ)) : ℝ) : ℂ) * g n 0))

theorem norm_sq_cylinderTrace (τ : ℝ) (S : Finset ℤ) (g : ℤ → ℝ → ℂ) :
    ‖cylinderTrace τ S g‖ ^ 2 = ∑ n ∈ S, traceWeight (n + τ) * ‖g n 0‖ ^ 2 := by
  have h := lp.norm_sum_single (p := 2) (E := fun _ : ℤ => ℂ) (by norm_num)
    (fun n => (((Real.sqrt (traceWeight (n + τ)) : ℝ) : ℂ) * g n 0)) S
  have h2 : ((2 : ℝ≥0∞).toReal) = ((2 : ℕ) : ℝ) := by norm_num
  rw [h2] at h
  simp only [Real.rpow_natCast] at h
  rw [Realify.norm_def]
  change ‖∑ n ∈ S, lp.single 2 n (((Real.sqrt (traceWeight (n + τ)) : ℝ) : ℂ) * g n 0)‖ ^ 2 = _
  rw [h]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (traceWeight_pos _).le]

/-- **Trace inequality on the flat cylinder.** The trace of a finite Fourier family of
`C¹_c` profiles is bounded by its modewise graph norm:
`‖γ u‖² ≤ Σₙ (∫ |gₙ' − νₙ gₙ|² + ∫ |gₙ|²)`. -/
theorem norm_sq_cylinderTrace_le (τ : ℝ) (S : Finset ℤ) (g : ℤ → ℝ → ℂ)
    (hg : ∀ n ∈ S, ContDiff ℝ 1 (g n)) (hc : ∀ n ∈ S, HasCompactSupport (g n)) :
    ‖cylinderTrace τ S g‖ ^ 2 ≤ ∑ n ∈ S, (modeDbarEnergy (n + τ) (g n) + modeL2 (g n)) := by
  rw [norm_sq_cylinderTrace]
  exact Finset.sum_le_sum fun n hn => traceWeight_mul_norm_sq_le (hg n hn) (hc n hn) _

/-- The trace is additive in the profiles. -/
theorem cylinderTrace_add (τ : ℝ) (S : Finset ℤ) (g h : ℤ → ℝ → ℂ) :
    cylinderTrace τ S (g + h) = cylinderTrace τ S g + cylinderTrace τ S h := by
  simp only [cylinderTrace, Pi.add_apply, mul_add, lp.single_add, Finset.sum_add_distrib]
  rfl

/-! ### The half-cylinder extension -/

theorem hasDerivAt_halfCylinderProfile (k : ℝ) (c : ℂ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => c * (Real.exp (-k * s) : ℂ))
      (-(k : ℂ) * c * (Real.exp (-k * s) : ℂ)) s := by
  have h1 : HasDerivAt (fun s : ℝ => Real.exp (-k * s)) (Real.exp (-k * s) * (-k)) s := by
    simpa using ((hasDerivAt_id s).const_mul (-k)).exp
  have h2 := (h1.ofReal_comp).const_mul c
  convert h2 using 1
  push_cast; ring

/-- **Energy of the decaying half-cylinder extension** `g(s) = c e^{-ks}`:
`∫₀^∞ (|g'|² + k² |g|²) = k |c|²`. With `k = κ_ν` this is the half-cylinder DtN value
(`NSCylinderDtN.halfCylinder_dtN_of_ode`), and it shows the trace weight `max(1, |ν|)` is
sharp. -/
theorem halfCylinder_extension_energy {k : ℝ} (hk : 0 < k) (c : ℂ) :
    ∫ s in Ioi (0 : ℝ), (‖-(k : ℂ) * c * (Real.exp (-k * s) : ℂ)‖ ^ 2 +
        k ^ 2 * ‖c * (Real.exp (-k * s) : ℂ)‖ ^ 2) = k * ‖c‖ ^ 2 := by
  have hpt : ∀ s : ℝ, ‖-(k : ℂ) * c * (Real.exp (-k * s) : ℂ)‖ ^ 2 +
      k ^ 2 * ‖c * (Real.exp (-k * s) : ℂ)‖ ^ 2 =
      (2 * k ^ 2 * ‖c‖ ^ 2) * Real.exp (-(2 * k) * s) := by
    intro s
    simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk,
      abs_of_pos (Real.exp_pos _)]
    rw [show Real.exp (-(2 * k) * s) = Real.exp (-k * s) ^ 2 by
      rw [← Real.exp_nat_mul]; ring_nf]
    ring
  simp only [hpt]
  rw [integral_const_mul]
  have h := integral_exp_mul_Ioi (a := -(2 * k)) (by linarith) 0
  simp only [mul_zero, Real.exp_zero] at h
  rw [h]
  field_simp

end ArithCoh.Jorgenson.Gluing.KreinAtlas
