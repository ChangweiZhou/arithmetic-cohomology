module

public import RequestProject.Theta.Support.RiemannPlanarParts
public import RequestProject.Theta.Support.RiemannDegreeLocal
public import RequestProject.Theta.Support.RiemannLocalize

/-!
# Reciprocity toolkit, layer 0: planar residue calculus for poles of order `≤ 2`

Cutoff versions of the residue formulas used by every reciprocity law. `χ` is a test function
on `Ω₀` with `χ = 1` near `a`.

* **`integral_localDbar_mul_inv_sq`**: `∫ ∂̄ψ · (z − a)⁻² = 0` for a compactly supported smooth
  `ψ` equal to `1` near `a` (the double pole has no residue). Proof: the integral does not depend on
  `ψ` (planar Stokes on `ℂ ∖ {a}`), and the rescaling `ψ(a + (z − a)/2)` halves it.
* **`integral_localDbar_mul_principal`**: for `f, G` holomorphic on `Ω₀`,
  `∫ ∂̄(χ f) · (s (z − a)⁻² + r (z − a)⁻¹ + G) = −π (r f(a) + s f′(a))`.
-/

@[expose] public noncomputable section

open Set Complex Filter MeasureTheory TopologicalSpace
open scoped Topology Distributions ContDiff

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta.Reciprocity

open ArithCoh.Archimedean (localDbar dbarCoefficient)
open ArithCoh.Theta

theorem hasCompactSupport_localDbar {ψ : ℂ → ℂ} (hc : HasCompactSupport ψ) :
    HasCompactSupport (localDbar ψ) := by
  have h := hc.fderiv (𝕜 := ℝ)
  exact h.comp_left (g := dbarCoefficient) (map_zero _)

theorem continuous_localDbar {ψ : ℂ → ℂ} (hψ : ContDiff ℝ ∞ ψ) : Continuous (localDbar ψ) :=
  dbarCoefficient.continuous.comp (hψ.continuous_fderiv (by simp))

theorem localDbar_eventually_zero_of_eventually_const {ψ : ℂ → ℂ} {a c : ℂ}
    (h : ∀ᶠ z in 𝓝 a, ψ z = c) : ∀ᶠ z in 𝓝 a, localDbar ψ z = 0 := by
  filter_upwards [h.eventually_nhds] with y hy
  exact localDbar_eq_zero_of_eventuallyEq_const hy

/-- Integrability of `∂̄ψ · g` for `g` continuous off `a`, when `ψ` is constant near `a`. -/
theorem integrable_localDbar_mul_of_const {ψ : ℂ → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) {a c : ℂ} (ha : ∀ᶠ z in 𝓝 a, ψ z = c) {g : ℂ → ℂ}
    (hg : ∀ z, z ≠ a → ContinuousAt g z) : Integrable fun z => localDbar ψ z * g z := by
  have hcont : Continuous fun z => localDbar ψ z * g z := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hza : z = a
    · subst hza
      refine continuousAt_const (y := (0 : ℂ)) |>.congr ?_
      filter_upwards [localDbar_eventually_zero_of_eventually_const ha] with w hw
      simp [hw]
    · exact (continuous_localDbar hψ).continuousAt.mul (hg z hza)
  exact hcont.integrable_of_hasCompactSupport (hasCompactSupport_localDbar hc).mul_right

/-- The double-pole integral does not depend on the cutoff. -/
theorem integral_localDbar_mul_inv_sq_eq {ψ₁ ψ₂ : ℂ → ℂ} (h₁ : ContDiff ℝ ∞ ψ₁)
    (h₂ : ContDiff ℝ ∞ ψ₂) (hc₁ : HasCompactSupport ψ₁) (hc₂ : HasCompactSupport ψ₂) {a : ℂ}
    (ha₁ : ∀ᶠ z in 𝓝 a, ψ₁ z = 1) (ha₂ : ∀ᶠ z in 𝓝 a, ψ₂ z = 1) :
    ∫ z, localDbar ψ₁ z * ((z - a) ^ 2)⁻¹ = ∫ z, localDbar ψ₂ z * ((z - a) ^ 2)⁻¹ := by
  set Ω₁ : Opens ℂ := ⟨{a}ᶜ, isOpen_compl_singleton⟩
  have hD0 : ∀ᶠ z in 𝓝 a, ψ₁ z - ψ₂ z = 0 := by
    filter_upwards [ha₁, ha₂] with z h1 h2
    rw [h1, h2, sub_self]
  have hsub : tsupport (fun z => ψ₁ z - ψ₂ z) ⊆ Ω₁ := by
    intro z hz hza
    rw [mem_singleton_iff] at hza
    subst hza
    exact (notMem_tsupport_iff_eventuallyEq.mpr hD0) hz
  let D : 𝓓(Ω₁, ℂ) :=
    { toFun := fun z => ψ₁ z - ψ₂ z
      contDiff' := h₁.sub h₂
      hasCompactSupport' := hc₁.sub hc₂
      tsupport_subset' := hsub }
  have hh : AnalyticOnNhd ℂ (fun z => ((z - a) ^ 2)⁻¹) Ω₁ := by
    intro z hz
    have hz' : z - a ≠ 0 := sub_ne_zero.2 hz
    exact ((analyticAt_id.sub analyticAt_const).pow 2).inv (pow_ne_zero 2 hz')
  have h0 := ArithCoh.Archimedean.integral_localDbar_test_mul_analytic_eq_zero D _ hh
  have hg : ∀ z, z ≠ a → ContinuousAt (fun z => ((z - a) ^ 2)⁻¹) z := fun z hz =>
    (hh z hz).continuousAt
  have i1 := integrable_localDbar_mul_of_const h₁ hc₁ ha₁ hg
  have i2 := integrable_localDbar_mul_of_const h₂ hc₂ ha₂ hg
  have hpt : (fun z => localDbar D z * ((z - a) ^ 2)⁻¹) =
      fun z => localDbar ψ₁ z * ((z - a) ^ 2)⁻¹ - localDbar ψ₂ z * ((z - a) ^ 2)⁻¹ := by
    funext z
    change localDbar (fun z => ψ₁ z - ψ₂ z) z * _ = _
    rw [localDbar_sub (h₁.differentiable (by simp) z) (h₂.differentiable (by simp) z)]
    ring
  rw [hpt, integral_sub i1 i2] at h0
  exact sub_eq_zero.1 h0

/-- **The double pole has no residue**: `∫ ∂̄ψ · (z − a)⁻² = 0`. -/
theorem integral_localDbar_mul_inv_sq {ψ : ℂ → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) {a : ℂ} (ha : ∀ᶠ z in 𝓝 a, ψ z = 1) :
    ∫ z, localDbar ψ z * ((z - a) ^ 2)⁻¹ = 0 := by
  set τ : ℂ → ℂ := fun z => a + (2 : ℂ)⁻¹ * (z - a)
  have hτd : ∀ z, HasDerivAt τ (2 : ℂ)⁻¹ z := fun z => by
    have h := (((hasDerivAt_id z).sub_const a).const_mul (2 : ℂ)⁻¹).const_add a
    rw [mul_one] at h
    exact h
  have hτc : ContDiff ℝ ∞ τ :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
  set ψ₂ := ψ ∘ τ
  have h₂ : ContDiff ℝ ∞ ψ₂ := hψ.comp hτc
  have hτh : ∀ z, τ z = a + (2 : ℂ)⁻¹ * (z - a) := fun _ => rfl
  have hc₂ : HasCompactSupport ψ₂ := by
    have hhom : ψ₂ = ψ ∘ (Homeomorph.addRight (-a)).trans
        ((Homeomorph.mulLeft₀ (2 : ℂ)⁻¹ (by norm_num)).trans (Homeomorph.addRight a)) := by
      funext z
      simp only [ψ₂, Function.comp_apply, Homeomorph.trans_apply, Homeomorph.coe_addRight,
        Homeomorph.coe_mulLeft₀, τ]
      ring_nf
    rw [hhom]
    exact hc.comp_homeomorph _
  have ha₂ : ∀ᶠ z in 𝓝 a, ψ₂ z = 1 := by
    have hτa : τ a = a := by simp [τ]
    have := (hτd a).continuousAt.eventually (hτa.symm ▸ ha)
    exact this
  have heq := integral_localDbar_mul_inv_sq_eq h₂ hψ hc₂ hc ha₂ ha
  -- the rescaled integral is half the original one
  have hconj : (starRingEnd ℂ) (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by rw [map_inv₀, map_ofNat]
  have hloc : ∀ z, localDbar ψ₂ z = localDbar ψ (τ z) * (2 : ℂ)⁻¹ := fun z => by
    rw [show ψ₂ = ψ ∘ τ from rfl,
      localDbar_comp_holo (hψ.differentiable (by simp) (τ z)) (hτd z), hconj]
  set J := ∫ z, localDbar ψ z * ((z - a) ^ 2)⁻¹
  have htrans : ∀ g : ℂ → ℂ, ∫ z, g (z - a) = ∫ w, g w := fun g =>
    integral_sub_right_eq_self g a
  have hJ : J = ∫ w, localDbar ψ (a + w) * (w ^ 2)⁻¹ := by
    change (∫ z, localDbar ψ z * ((z - a) ^ 2)⁻¹) = _
    rw [← htrans fun w => localDbar ψ (a + w) * (w ^ 2)⁻¹]
    simp only [add_sub_cancel]
  have hJ₂ : ∫ z, localDbar ψ₂ z * ((z - a) ^ 2)⁻¹ =
      ∫ w, (2 : ℂ)⁻¹ * (localDbar ψ (a + (2 : ℝ)⁻¹ • w) * (w ^ 2)⁻¹) := by
    rw [← htrans fun w => (2 : ℂ)⁻¹ * (localDbar ψ (a + (2 : ℝ)⁻¹ • w) * (w ^ 2)⁻¹)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [hloc, hτh, Complex.real_smul]
    push_cast
    ring
  have hscale : ∫ w, localDbar ψ (a + (2 : ℝ)⁻¹ • w) * (w ^ 2)⁻¹ =
      ∫ u, localDbar ψ (a + u) * (u ^ 2)⁻¹ := by
    have h := Measure.integral_comp_smul (μ := (volume : Measure ℂ))
      (fun u => localDbar ψ (a + u) * (((2 : ℝ) • u) ^ 2)⁻¹) (2 : ℝ)⁻¹
    simp only [Complex.finrank_real_complex] at h
    have h' : ∫ w, localDbar ψ (a + (2 : ℝ)⁻¹ • w) * (w ^ 2)⁻¹ =
        ∫ w, localDbar ψ (a + (2 : ℝ)⁻¹ • w) * (((2 : ℝ) • ((2 : ℝ)⁻¹ • w)) ^ 2)⁻¹ := by
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      simp only [smul_smul]
      norm_num
    rw [h', h]
    have h4 : ∀ u : ℂ, (((2 : ℝ) • u) ^ 2)⁻¹ = (4 : ℂ)⁻¹ * (u ^ 2)⁻¹ := fun u => by
      rw [Complex.real_smul, mul_pow, mul_inv]
      norm_num
    simp only [h4]
    rw [show (fun u => localDbar ψ (a + u) * ((4 : ℂ)⁻¹ * (u ^ 2)⁻¹)) =
      fun u => (4 : ℂ)⁻¹ * (localDbar ψ (a + u) * (u ^ 2)⁻¹) by funext u; ring,
      integral_const_mul, Complex.real_smul, ← mul_assoc]
    norm_num
  rw [hJ₂, integral_const_mul, hscale, ← hJ] at heq
  linear_combination (-2 : ℂ) * heq

/-! ### The principal-part formula -/

theorem dslope_analyticOnNhd {Ω₀ : Set ℂ} (_hΩ : IsOpen Ω₀) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f Ω₀) {a : ℂ} (ha : a ∈ Ω₀) : AnalyticOnNhd ℂ (dslope f a) Ω₀ := by
  intro z hz
  by_cases hza : z = a
  · subst hza
    obtain ⟨p, hp⟩ := hf z hz
    exact hp.has_fpower_series_dslope_fslope.analyticAt
  · have hev : (fun w => (w - a)⁻¹ * (f w - f a)) =ᶠ[𝓝 z] dslope f a := by
      filter_upwards [isOpen_ne.mem_nhds hza] with w hw
      rw [dslope_of_ne _ hw, slope_def_field]
      field_simp [sub_ne_zero.2 hw]
    refine AnalyticAt.congr ?_ hev
    exact ((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.2 hza)).mul
      ((hf z hz).sub analyticAt_const)

variable {Ω₀ : Opens ℂ}

/-- **The principal-part formula with cutoff**: for a test function `χ = 1` near `a ∈ Ω₀` and
`f, G` holomorphic on `Ω₀`,
`∫ ∂̄(χ f) · (s (z − a)⁻² + r (z − a)⁻¹ + G) = −π (r f(a) + s f′(a))`. -/
theorem integral_localDbar_mul_principal (χ : 𝓓(Ω₀, ℂ)) {a : ℂ} (haΩ : a ∈ (Ω₀ : Set ℂ))
    (ha : ∀ᶠ z in 𝓝 a, χ z = 1) {f G : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω₀)
    (hG : AnalyticOnNhd ℂ G Ω₀) (s r : ℂ) :
    ∫ z, localDbar (fun w => χ w * f w) z * (s * ((z - a) ^ 2)⁻¹ + r * (z - a)⁻¹ + G z) =
      -(Real.pi : ℂ) * (r * f a + s * deriv f a) := by
  have hfs : ContDiffOn ℝ ∞ f Ω₀ :=
    (hf.contDiffOn_of_completeSpace (n := ∞)).restrict_scalars ℝ
  set q := ArithCoh.Archimedean.chartSupportedComplexCoefficientTest χ f hfs
  have hq : (q : ℂ → ℂ) = fun w => χ w * f w := rfl
  set g := dslope f a
  have hg : AnalyticOnNhd ℂ g Ω₀ := dslope_analyticOnNhd Ω₀.isOpen hf haΩ
  have hgs : ContDiffOn ℝ ∞ g Ω₀ :=
    (hg.contDiffOn_of_completeSpace (n := ∞)).restrict_scalars ℝ
  set qg := ArithCoh.Archimedean.chartSupportedComplexCoefficientTest χ g hgs
  have hqg : (qg : ℂ → ℂ) = fun w => χ w * g w := rfl
  have hχd : Differentiable ℝ (χ : ℂ → ℂ) := χ.contDiff.differentiable (by simp)
  -- `∂̄(χ h) = ∂̄χ · h` for `h` holomorphic on `Ω₀`
  have hdbar : ∀ {h : ℂ → ℂ}, AnalyticOnNhd ℂ h Ω₀ → ∀ z,
      localDbar (fun w => χ w * h w) z = localDbar χ z * h z := by
    intro h hh z
    by_cases hz : z ∈ (Ω₀ : Set ℂ)
    · rw [localDbar_mul (hχd z) ((hh z hz).differentiableAt.restrictScalars ℝ),
        localDbar_eq_zero_of_holo (hh z hz).differentiableAt, mul_zero, add_zero]
    · have hz' : z ∉ tsupport (χ : ℂ → ℂ) := fun h => hz (χ.tsupport_subset h)
      have hev : ∀ᶠ w in 𝓝 z, w ∉ tsupport (χ : ℂ → ℂ) :=
        (isClosed_tsupport _).isOpen_compl.mem_nhds hz'
      have h1 : (fun w => χ w * h w) =ᶠ[𝓝 z] fun _ => 0 := hev.mono fun w hw => by
        simp [image_eq_zero_of_notMem_tsupport hw]
      have h2 : (χ : ℂ → ℂ) =ᶠ[𝓝 z] fun _ => 0 :=
        hev.mono fun w hw => image_eq_zero_of_notMem_tsupport hw
      rw [localDbar_eq_zero_of_eventuallyEq_const h1, localDbar_eq_zero_of_eventuallyEq_const h2,
        zero_mul]
  have hdχa : ∀ᶠ z in 𝓝 a, localDbar χ z = 0 :=
    ArithCoh.Archimedean.complexFibreRR_localDbar_eventually_zero χ ha
  have hinv : ∀ z, z ≠ a → ContinuousAt (fun z : ℂ => (z - a)⁻¹) z := fun z hz =>
    ((analyticAt_id (𝕜 := ℂ)).sub analyticAt_const |>.inv (sub_ne_zero.2 hz)).continuousAt
  have hinv2 : ∀ z, z ≠ a → ContinuousAt (fun z : ℂ => ((z - a) ^ 2)⁻¹) z := fun z hz =>
    ((((analyticAt_id (𝕜 := ℂ)).sub analyticAt_const).pow 2).inv
      (pow_ne_zero 2 (sub_ne_zero.2 hz))).continuousAt
  -- the three pieces
  have hP1 : ∫ z, localDbar q z * (z - a)⁻¹ = -(Real.pi : ℂ) * f a := by
    have h := ArithCoh.Archimedean.complexFibreRR_cauchyPompeiu q.hasCompactSupport
      (q.contDiff.of_le (by norm_num)) a
    rw [hq] at h
    rw [show (fun w => χ w * f w) a = f a by simp [ha.self_of_nhds]] at h
    rw [← h, hq]
    congr 1
    funext z
    ring
  have hP0 : ∫ z, localDbar q z * G z = 0 :=
    ArithCoh.Archimedean.integral_localDbar_test_mul_analytic_eq_zero q G hG
  have hP2 : ∫ z, localDbar q z * ((z - a) ^ 2)⁻¹ = -(Real.pi : ℂ) * deriv f a := by
    have hfa : deriv f a = g a := by
      rw [show g = dslope f a from rfl, dslope_same]
    -- pointwise: `∂̄χ f (z−a)⁻² = f(a) ∂̄χ (z−a)⁻² + ∂̄(χ g) (z−a)⁻¹`
    have hpt : (fun z => localDbar q z * ((z - a) ^ 2)⁻¹) = fun z =>
        f a * (localDbar χ z * ((z - a) ^ 2)⁻¹) + (z - a)⁻¹ * localDbar qg z := by
      funext z
      rw [hq, hqg, hdbar hf z, hdbar hg z]
      by_cases hza : z = a
      · subst hza
        rw [hdχa.self_of_nhds]
        ring
      · have hfz : f z = f a + (z - a) * g z := by
          rw [show g = dslope f a from rfl, dslope_of_ne _ hza, slope_def_field]
          field_simp [sub_ne_zero.2 hza]
          ring
        rw [hfz]
        field_simp [sub_ne_zero.2 hza]
    have i1 : Integrable fun z => f a * (localDbar χ z * ((z - a) ^ 2)⁻¹) :=
      (integrable_localDbar_mul_of_const χ.contDiff χ.hasCompactSupport ha hinv2).const_mul _
    have i2 := ArithCoh.Archimedean.complexFibreRR_cauchyPompeiu_integrable qg.hasCompactSupport
      (qg.contDiff.of_le (by norm_num)) a
    rw [hpt, integral_add i1 i2, integral_const_mul,
      integral_localDbar_mul_inv_sq χ.contDiff χ.hasCompactSupport ha,
      ArithCoh.Archimedean.complexFibreRR_cauchyPompeiu qg.hasCompactSupport
        (qg.contDiff.of_le (by norm_num)) a, hqg]
    simp only
    rw [ha.self_of_nhds, one_mul, hfa]
    ring
  -- integrability
  have hqa : ∀ᶠ z in 𝓝 a, localDbar q z = 0 := by
    filter_upwards [hdχa] with z hz
    rw [hq, hdbar hf z, hz, zero_mul]
  have hint : ∀ {h : ℂ → ℂ}, (∀ z, z ≠ a → z ∈ (Ω₀ : Set ℂ) → ContinuousAt h z) →
      Integrable fun z => localDbar q z * h z := by
    intro h hh
    have hcont : Continuous fun z => localDbar q z * h z := by
      refine continuous_iff_continuousAt.2 fun z => ?_
      by_cases hza : z = a
      · subst hza
        refine continuousAt_const (y := (0 : ℂ)) |>.congr ?_
        filter_upwards [hqa] with w hw
        simp [hw]
      by_cases hz : z ∈ (Ω₀ : Set ℂ)
      · exact (continuous_localDbar q.contDiff).continuousAt.mul (hh z hza hz)
      · have hsupp : tsupport (localDbar q) ⊆ Ω₀ :=
          (ArithCoh.Archimedean.chartDbar_support Ω₀ q).trans q.tsupport_subset
        have hz' : z ∉ tsupport (localDbar q) := fun h => hz (hsupp h)
        refine continuousAt_const (y := (0 : ℂ)) |>.congr ?_
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hz'] with w hw
        rw [image_eq_zero_of_notMem_tsupport hw, zero_mul]
    exact hcont.integrable_of_hasCompactSupport
      (hasCompactSupport_localDbar q.hasCompactSupport).mul_right
  have j2 : Integrable fun z => localDbar q z * ((z - a) ^ 2)⁻¹ :=
    hint fun z hz _ => hinv2 z hz
  have j1 : Integrable fun z => localDbar q z * (z - a)⁻¹ := hint fun z hz _ => hinv z hz
  have j0 : Integrable fun z => localDbar q z * G z :=
    hint fun z _ hz => (hG z hz).continuousAt
  rw [← hq]
  have hsplit : (fun z => localDbar q z * (s * ((z - a) ^ 2)⁻¹ + r * (z - a)⁻¹ + G z)) =
      fun z => (s * (localDbar q z * ((z - a) ^ 2)⁻¹) + r * (localDbar q z * (z - a)⁻¹)) +
        localDbar q z * G z := by
    funext z; ring
  have j21 : Integrable fun z => s * (localDbar q z * ((z - a) ^ 2)⁻¹) +
      r * (localDbar q z * (z - a)⁻¹) := (j2.const_mul s).add (j1.const_mul r)
  rw [hsplit, integral_add j21 j0,
    integral_add (j2.const_mul s) (j1.const_mul r), integral_const_mul, integral_const_mul,
    hP2, hP1, hP0]
  ring

end ArithCoh.Theta.Reciprocity
