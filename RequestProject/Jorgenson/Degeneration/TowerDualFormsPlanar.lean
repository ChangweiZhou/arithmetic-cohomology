module

public import RequestProject.Jorgenson.Degeneration.TowerGlueAnnulus
public import RequestProject.Theta.Surface.WedgeIntegral
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Route D (N9, planar part): the Poincaré-dual identity of a radial step on an annulus

For a closed `C¹` real covector field `β` on the annulus `r₁ < |z| < r₂` and a radial step
`Λ(z) = b(|z|)` (`b = 1` on `[0, a₁]`, `b = 0` on `[a₂, ∞)`, `r₁ < a₁ ≤ a₂ < r₂`):

  `∫_{annulus} cw(β, dΛ) = ∮_{|z| = ρ} β`        (any `r₁ < ρ < r₂`, counter-clockwise).

So `∫ β ∧ dΛ` is the period of `β` around the core: `dΛ` is Poincaré dual to the circle.

Proof: polar coordinates (`Complex.integral_comp_polarCoord_symm`) and Fubini; in polar
coordinates `r · cw(β, dΛ) = −b'(r) · β(z)(iz)` (`mul_cw_radial`), the angular integral of
`β(z)(iz)` is the jump `D` of a primitive of `exp^* β` on the strip, which is constant
(closedness), and `∫₀^∞ b' = −1`.
-/

@[expose] public noncomputable section

open Set Complex Filter MeasureTheory
open scoped Topology ContDiff

set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerDualForms

open ArithCoh.Theta ArithCoh.Jorgenson.Degeneration.TowerGlue

/-! ### Radial functions -/

/-- The radial function `z ↦ b |z|`. -/
def radial (b : ℝ → ℝ) (z : ℂ) : ℝ := b ‖z‖

variable {b : ℝ → ℝ}

theorem radial_contDiffAt (hb : ContDiff ℝ 1 b) {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ 1 (radial b) z :=
  hb.contDiffAt.comp z (contDiffAt_norm ℝ hz)

theorem radial_hasFDerivAt (hb : ContDiff ℝ 1 b) {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (radial b) (fderiv ℝ (radial b) z) z :=
  ((radial_contDiffAt hb hz).differentiableAt (by norm_num)).hasFDerivAt

theorem continuousOn_fderiv_radial (hb : ContDiff ℝ 1 b) :
    ContinuousOn (fderiv ℝ (radial b)) {z : ℂ | z ≠ 0} := by
  have h : ContDiffOn ℝ 1 (radial b) {z : ℂ | z ≠ 0} := fun z hz =>
    (radial_contDiffAt hb hz).contDiffWithinAt
  exact h.continuousOn_fderiv_of_isOpen isOpen_ne le_rfl

/-- The angular derivative of a radial function vanishes. -/
theorem fderiv_radial_angular (hb : ContDiff ℝ 1 b) {z : ℂ} (hz : z ≠ 0) :
    fderiv ℝ (radial b) z (z * I) = 0 := by
  set c : ℝ → ℂ := fun t => z * exp ((t : ℂ) * I)
  have hc : HasDerivAt c (z * I) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I
    have h2 := (h1.cexp).const_mul z
    simpa [c] using h2
  have hc0 : c 0 = z := by simp [c]
  have h := HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (f := c)
    (by rw [hc0]; exact radial_hasFDerivAt hb hz) hc
  have hconst : (radial b ∘ c) = fun _ => b ‖z‖ := by
    funext t
    simp [c, radial, norm_exp_ofReal_mul_I]
  rw [hconst] at h
  exact h.unique (hasDerivAt_const (0 : ℝ) (b ‖z‖))

/-- The radial derivative of a radial function. -/
theorem fderiv_radial_radial (hb : ContDiff ℝ 1 b) {z : ℂ} (hz : z ≠ 0) :
    fderiv ℝ (radial b) z z = ‖z‖ * deriv b ‖z‖ := by
  set c : ℝ → ℂ := fun t => z * ((Real.exp t : ℝ) : ℂ)
  have hc : HasDerivAt c z 0 := by
    have h1 := ((Real.hasDerivAt_exp 0).ofReal_comp).const_mul z
    simpa [c] using h1
  have hc0 : c 0 = z := by simp [c]
  have h := HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (f := c)
    (by rw [hc0]; exact radial_hasFDerivAt hb hz) hc
  have hconst : (radial b ∘ c) = fun t => b (‖z‖ * Real.exp t) := by
    funext t
    simp [c, radial]
  rw [hconst] at h
  have h2 : HasDerivAt (fun t => b (‖z‖ * Real.exp t)) (deriv b ‖z‖ * (‖z‖ * 1)) 0 := by
    have hi : HasDerivAt (fun t => ‖z‖ * Real.exp t) (‖z‖ * 1) 0 := by
      simpa using (Real.hasDerivAt_exp 0).const_mul ‖z‖
    have hbd : HasDerivAt b (deriv b ‖z‖) (‖z‖ * Real.exp 0) := by
      rw [Real.exp_zero, mul_one]
      exact (hb.differentiable (by norm_num) _).hasDerivAt
    exact hbd.comp 0 hi
  rw [h.unique h2]
  ring

/-- **The wedge with a radial differential, in polar form**: `|z| · cw(a, dΛ) = −b'(|z|) a(iz)`. -/
theorem mul_cw_radial (hb : ContDiff ℝ 1 b) {z : ℂ} (hz : z ≠ 0) (a : ℂ →L[ℝ] ℝ) :
    ‖z‖ * cw a (fderiv ℝ (radial b) z) = -(deriv b ‖z‖ * a (z * I)) := by
  have h := cw_comp_smul a (fderiv ℝ (radial b) z) z
  simp only [cw, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, smul_eq_mul, mul_one] at h
  rw [fderiv_radial_angular hb hz, fderiv_radial_radial hb hz, Complex.normSq_eq_norm_sq] at h
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have : ‖z‖ ^ 2 * cw a (fderiv ℝ (radial b) z) = -(‖z‖ * (deriv b ‖z‖ * a (z * I))) := by
    rw [cw]; linarith
  have h' : ‖z‖ * (‖z‖ * cw a (fderiv ℝ (radial b) z)) = ‖z‖ * (-(deriv b ‖z‖ * a (z * I))) := by
    rw [← mul_assoc, ← sq, this]; ring
  exact mul_left_cancel₀ hn.ne' h'

/-- A radial function constant near `|z|` has zero differential at `z`. -/
theorem fderiv_radial_eq_zero_of_eventually {z : ℂ} {c : ℝ}
    (h : ∀ᶠ w in 𝓝 z, radial b w = c) : fderiv ℝ (radial b) z = 0 := by
  have hev : radial b =ᶠ[𝓝 z] fun _ => c := h
  rw [hev.fderiv_eq]
  exact fderiv_const_apply c

/-! ### The strip primitive and the angular jump -/

variable {r₁ r₂ : ℝ} {β : ℂ → ℂ →L[ℝ] ℝ}

/-- **The angular periods of a closed field on an annulus**: there is a constant `C` such that for
every radius `r₁ < r < r₂`, `∫_{-π}^{π} β(z)(iz) dθ = C` (`z = r e^{iθ}`), and `C` is the
counter-clockwise period around every circle `|z| = ρ`. -/
theorem exists_angular_period (h₁ : 0 < r₁)
    (hβ : DifferentiableOn ℝ β (annulus r₁ r₂))
    (hcl : ∀ z ∈ annulus r₁ r₂, ∀ u v, fderiv ℝ β z u v = fderiv ℝ β z v u)
    {ρ : ℝ} (hρ : r₁ < ρ ∧ ρ < r₂) :
    ∀ r, r₁ < r → r < r₂ →
      ∫ θ in (-Real.pi)..Real.pi, β (exp ((Real.log r : ℂ) + (θ : ℂ) * I))
          (exp ((Real.log r : ℂ) + (θ : ℂ) * I) * I) =
        ∫ t in (0 : ℝ)..1, β (circ ρ t) (circ ρ t * ((2 * Real.pi : ℝ) * I)) := by
  have h₂ : 0 < r₂ := h₁.trans (hρ.1.trans hρ.2)
  have hρ0 : 0 < ρ := h₁.trans hρ.1
  set Sg := strip (Real.log r₁) (Real.log r₂) with hSg
  have hβat : ∀ w ∈ Sg, DifferentiableAt ℝ β (exp w) := fun w hw =>
    hβ.differentiableAt ((isOpen_annulus r₁ r₂).mem_nhds (exp_mem_annulus h₁ h₂ hw))
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℝ, ∀ w ∈ Sg, HasFDerivAt F (pullExp β w) w :=
    (convex_strip _ _).exists_forall_hasFDerivAt_of_fderiv_symmetric (isOpen_strip _ _)
      (fun w hw => (differentiableAt_pullExp (hβat w hw)).differentiableWithinAt)
      (fun w hw u v => fderiv_pullExp_symm (hβat w hw)
        (hcl _ (exp_mem_annulus h₁ h₂ hw)) u v)
  have hper2 : ∀ w : ℂ, pullExp β (w + 2 * Real.pi * I) = pullExp β w := by
    intro w
    simp only [pullExp, exp_add, exp_two_pi_mul_I, mul_one]
  set D : ℂ → ℝ := fun w => F (w + 2 * Real.pi * I) - F w with hD
  have hDd : ∀ w ∈ Sg, HasFDerivAt D (0 : ℂ →L[ℝ] ℝ) w := by
    intro w hw
    have hw' : w + 2 * Real.pi * I ∈ Sg := by
      simpa using add_int_mem_strip hw 1
    have h1 := (hF _ hw').comp w ((hasFDerivAt_id w).add_const (2 * Real.pi * I))
    have h2 := h1.sub (hF w hw)
    simp only [ContinuousLinearMap.comp_id, hper2, sub_self] at h2
    exact h2
  have hDc : ∀ w ∈ Sg, ∀ w' ∈ Sg, D w = D w' := by
    intro w hw w' hw'
    exact (isOpen_strip _ _).is_const_of_fderiv_eq_zero (convex_strip _ _).isPreconnected
      (fun x hx => (hDd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hDd x hx).fderiv) hw hw'
  have hpc : ContinuousOn (pullExp β) Sg := fun w hw =>
    (differentiableAt_pullExp (hβat w hw)).continuousAt.continuousWithinAt
  -- the jump at `log ρ` is the circle period
  set w₀ : ℂ := (Real.log ρ : ℂ) with hw₀
  have hw₀S : w₀ ∈ Sg := by
    simp only [hSg, strip, mem_setOf_eq, hw₀, ofReal_re]
    exact ⟨Real.log_lt_log h₁ hρ.1, Real.log_lt_log hρ0 hρ.2⟩
  have hseg : ∀ t : ℝ, w₀ + ((2 * Real.pi * t : ℝ) : ℂ) * I ∈ Sg := by
    intro t
    have : (w₀ + ((2 * Real.pi * t : ℝ) : ℂ) * I).re = w₀.re := by simp
    simp only [hSg, strip, mem_setOf_eq, this]
    exact hw₀S
  have hexp : ∀ t : ℝ, exp (w₀ + ((2 * Real.pi * t : ℝ) : ℂ) * I) = circ ρ t := by
    intro t
    rw [exp_add, hw₀, ← ofReal_exp, Real.exp_log hρ0]
    rfl
  have hD0 : D w₀ =
      ∫ t in (0 : ℝ)..1, β (circ ρ t) (circ ρ t * ((2 * Real.pi : ℝ) * I)) := by
    have hder : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => F (w₀ + ((2 * Real.pi * t : ℝ) : ℂ) * I))
        (β (circ ρ t) (circ ρ t * ((2 * Real.pi : ℝ) * I))) t := by
      intro t _
      have hc : HasDerivAt (fun t : ℝ => w₀ + ((2 * Real.pi * t : ℝ) : ℂ) * I)
          (((2 * Real.pi : ℝ) : ℂ) * I) t := by
        have h := ((hasDerivAt_id t).const_mul (2 * Real.pi)).ofReal_comp
        have h2 := (h.mul_const I).const_add w₀
        convert h2 using 1
        simp
      have := (hF _ (hseg t)).comp_hasDerivAt t hc
      convert this using 1
      rw [pullExp_apply, hexp]
    have hcont : Continuous fun t : ℝ => β (circ ρ t) (circ ρ t * ((2 * Real.pi : ℝ) * I)) := by
      have hcurve : Continuous fun t : ℝ => w₀ + ((2 * Real.pi * t : ℝ) : ℂ) * I := by fun_prop
      have := (hpc.comp_continuous hcurve hseg).clm_apply
        (continuous_const : Continuous fun _ : ℝ => (((2 * Real.pi : ℝ) : ℂ) * I))
      convert this using 2 with t
      simp only [Function.comp_apply, pullExp_apply, hexp]
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (hcont.intervalIntegrable 0 1)
    rw [hI]
    simp only [hD, mul_one, mul_zero, ofReal_zero, zero_mul, add_zero]
    congr 2
    push_cast
    ring
  intro r hr₁ hr₂
  have hr0 : 0 < r := h₁.trans hr₁
  set w₁ : ℂ := (Real.log r : ℂ) - Real.pi * I with hw₁
  have hvS : ∀ θ : ℝ, (Real.log r : ℂ) + (θ : ℂ) * I ∈ Sg := by
    intro θ
    have : ((Real.log r : ℂ) + (θ : ℂ) * I).re = Real.log r := by simp
    simp only [hSg, strip, mem_setOf_eq, this]
    exact ⟨Real.log_lt_log h₁ hr₁, Real.log_lt_log hr0 hr₂⟩
  have hw₁S : w₁ ∈ Sg := by
    have := hvS (-Real.pi)
    simpa [hw₁, sub_eq_add_neg] using this
  have hder : ∀ θ ∈ uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun θ : ℝ => F ((Real.log r : ℂ) + (θ : ℂ) * I))
        (β (exp ((Real.log r : ℂ) + (θ : ℂ) * I)) (exp ((Real.log r : ℂ) + (θ : ℂ) * I) * I))
        θ := by
    intro θ _
    have hc : HasDerivAt (fun θ : ℝ => (Real.log r : ℂ) + (θ : ℂ) * I) I θ := by
      simpa using ((hasDerivAt_id θ).ofReal_comp.mul_const I).const_add (Real.log r : ℂ)
    have := (hF _ (hvS θ)).comp_hasDerivAt θ hc
    convert this using 1
  have hcont : Continuous fun θ : ℝ => β (exp ((Real.log r : ℂ) + (θ : ℂ) * I))
      (exp ((Real.log r : ℂ) + (θ : ℂ) * I) * I) := by
    have hcurve : Continuous fun θ : ℝ => (Real.log r : ℂ) + (θ : ℂ) * I := by fun_prop
    have := (hpc.comp_continuous hcurve hvS).clm_apply
      (continuous_const : Continuous fun _ : ℝ => I)
    convert this using 2 with θ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable _ _), ← hD0,
    ← hDc w₁ hw₁S w₀ hw₀S]
  have e1 : (Real.log r : ℂ) + ((Real.pi : ℝ) : ℂ) * I = w₁ + 2 * Real.pi * I := by
    rw [hw₁]; ring
  have e2 : (Real.log r : ℂ) + ((-Real.pi : ℝ) : ℂ) * I = w₁ := by
    rw [hw₁]; push_cast; ring
  simp only [hD]
  rw [e1, e2]

theorem continuous_polarCoord_symm' : Continuous (Complex.polarCoord.symm : ℝ × ℝ → ℂ) := by
  have : (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
      fun p => (p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * I) :=
    funext Complex.polarCoord_symm_apply
  rw [this]
  fun_prop

/-- **N9, planar part: the radial step is Poincaré dual to the core circle.** For a closed `C¹`
field `β` on the annulus `r₁ < |z| < r₂` and a radial step `Λ = b(|z|)` with `b = 1` on
`[0, a₁]`, `b = 0` on `[a₂, ∞)` (`r₁ < a₁`, `a₂ < r₂`): `∫ cw(β, dΛ) = ∮_{|z|=ρ} β`. -/
theorem integral_cw_radial (h₁ : 0 < r₁)
    (hβ : DifferentiableOn ℝ β (annulus r₁ r₂))
    (hcl : ∀ z ∈ annulus r₁ r₂, ∀ u v, fderiv ℝ β z u v = fderiv ℝ β z v u)
    (hb : ContDiff ℝ 1 b) {a₁ a₂ : ℝ} (ha₁ : r₁ < a₁) (ha₂ : a₂ < r₂)
    (hb1 : ∀ t, 0 ≤ t → t ≤ a₁ → b t = 1) (hb0 : ∀ t, a₂ ≤ t → b t = 0)
    {ρ : ℝ} (hρ : r₁ < ρ ∧ ρ < r₂) :
    ∫ z in annulus r₁ r₂, cw (β z) (fderiv ℝ (radial b) z) =
      ∫ t in (0 : ℝ)..1, β (circ ρ t) (circ ρ t * ((2 * Real.pi : ℝ) * I)) := by
  set C := ∫ t in (0 : ℝ)..1, β (circ ρ t) (circ ρ t * ((2 * Real.pi : ℝ) * I)) with hC
  have hang := exists_angular_period h₁ hβ hcl hρ
  have ha₁0 : 0 < a₁ := h₁.trans ha₁
  -- `dΛ` vanishes off the band
  have hzero : ∀ z : ℂ, (‖z‖ < a₁ ∨ a₂ < ‖z‖) → fderiv ℝ (radial b) z = 0 := by
    intro z hz
    rcases hz with hz | hz
    · apply fderiv_radial_eq_zero_of_eventually (c := 1)
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz)] with w hw
      exact hb1 _ (norm_nonneg w) hw.le
    · apply fderiv_radial_eq_zero_of_eventually (c := 0)
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz)] with w hw
      exact hb0 _ hw.le
  have hderiv0 : ∀ r : ℝ, (0 < r ∧ r < a₁) ∨ a₂ < r → deriv b r = 0 := by
    intro r hr
    rcases hr with hr | hr
    · have hev : b =ᶠ[𝓝 r] fun _ => 1 := by
        filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
        exact hb1 t ht.1.le ht.2.le
      rw [hev.deriv_eq]; exact deriv_const _ _
    · have hev : b =ᶠ[𝓝 r] fun _ => 0 := by
        filter_upwards [lt_mem_nhds hr] with t ht
        exact hb0 t ht.le
      rw [hev.deriv_eq]; exact deriv_const _ _
  have hA : MeasurableSet (annulus r₁ r₂) := (isOpen_annulus _ _).measurableSet
  have hsub : annulus r₁ r₂ ⊆ {z : ℂ | z ≠ 0} := fun z hz =>
    norm_pos_iff.mp (h₁.trans hz.1)
  have hgc : ContinuousOn (fun z => cw (β z) (fderiv ℝ (radial b) z)) (annulus r₁ r₂) := by
    have h1 := hβ.continuousOn
    have h2 := (continuousOn_fderiv_radial hb).mono hsub
    unfold cw
    exact ((h1.clm_apply continuousOn_const).mul (h2.clm_apply continuousOn_const)).sub
      ((h1.clm_apply continuousOn_const).mul (h2.clm_apply continuousOn_const))
  set g : ℂ → ℝ := (annulus r₁ r₂).indicator fun z => cw (β z) (fderiv ℝ (radial b) z) with hg
  have hnorm : ∀ p : ℝ × ℝ, ‖Complex.polarCoord.symm p‖ = |p.1| := Complex.norm_polarCoord_symm
  rw [← integral_indicator hA, ← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  set f : ℝ × ℝ → ℝ := fun p => p.1 • g (Complex.polarCoord.symm p) with hf
  change ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, f p = C
  -- integrability
  have hint : IntegrableOn f (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
    have hK : IsCompact (Icc a₁ a₂ ×ˢ Icc (-Real.pi) Real.pi) := isCompact_Icc.prod isCompact_Icc
    have hmaps : MapsTo Complex.polarCoord.symm (Icc a₁ a₂ ×ˢ Icc (-Real.pi) Real.pi)
        (annulus r₁ r₂) := fun p hp => by
      have hp0 : 0 ≤ p.1 := by linarith [hp.1.1]
      change r₁ < ‖_‖ ∧ ‖_‖ < r₂
      rw [hnorm, abs_of_nonneg hp0]
      exact ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
    have hgA : ContinuousOn g (annulus r₁ r₂) :=
      hgc.congr fun z hz => indicator_of_mem hz _
    have hfK : ContinuousOn f (Icc a₁ a₂ ×ˢ Icc (-Real.pi) Real.pi) :=
      continuous_fst.continuousOn.smul
        (hgA.comp continuous_polarCoord_symm'.continuousOn hmaps)
    refine (hfK.integrableOn_compact hK).of_forall_diff_eq_zero
      (measurableSet_Ioi.prod measurableSet_Ioo) ?_
    rintro p ⟨⟨hp1, hp2⟩, hpK⟩
    have hnot : ¬ (a₁ ≤ p.1 ∧ p.1 ≤ a₂) := fun h => hpK ⟨h, Ioo_subset_Icc_self hp2⟩
    simp only [hf, hg]
    by_cases hz : Complex.polarCoord.symm p ∈ annulus r₁ r₂
    · rw [indicator_of_mem hz, hzero _ ?_]
      · simp [cw]
      · rw [hnorm, abs_of_pos (show (0 : ℝ) < p.1 from hp1)]
        by_contra hc
        push_neg at hc
        exact hnot hc
    · rw [indicator_of_notMem hz, smul_zero]
  rw [Measure.volume_eq_prod, setIntegral_prod f hint]
  -- the angular integrals
  have hinner : ∀ r ∈ Ioi (0 : ℝ), ∫ θ in Ioo (-Real.pi) Real.pi, f (r, θ) = -(deriv b r) * C := by
    intro r hr
    have hr0 : (0 : ℝ) < r := hr
    by_cases hra : r₁ < r ∧ r < r₂
    · have hpt : ∀ θ : ℝ, f (r, θ) = -(deriv b r * β (exp ((Real.log r : ℂ) + (θ : ℂ) * I))
          (exp ((Real.log r : ℂ) + (θ : ℂ) * I) * I)) := by
        intro θ
        have hz : Complex.polarCoord.symm (r, θ) = exp ((Real.log r : ℂ) + (θ : ℂ) * I) := by
          rw [Complex.polarCoord_symm_apply, exp_add, ← ofReal_exp, Real.exp_log hr0, exp_mul_I,
            ← ofReal_cos, ← ofReal_sin]
        have hzn : ‖exp ((Real.log r : ℂ) + (θ : ℂ) * I)‖ = r := by
          rw [← hz, hnorm, abs_of_pos hr0]
        have hzA : exp ((Real.log r : ℂ) + (θ : ℂ) * I) ∈ annulus r₁ r₂ := by
          change r₁ < ‖_‖ ∧ ‖_‖ < r₂
          rw [hzn]; exact hra
        simp only [hf, hg, hz, indicator_of_mem hzA, smul_eq_mul]
        have := mul_cw_radial hb (exp_ne_zero ((Real.log r : ℂ) + (θ : ℂ) * I))
          (β (exp ((Real.log r : ℂ) + (θ : ℂ) * I)))
        rw [hzn] at this
        exact this
      rw [setIntegral_congr_fun measurableSet_Ioo (fun θ _ => hpt θ),
        ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, hang r hra.1 hra.2]
      ring
    · have hd : deriv b r = 0 := by
        apply hderiv0 r
        rcases not_and_or.mp hra with h | h
        · left; exact ⟨hr0, by linarith⟩
        · right; linarith
      have hpt : ∀ θ : ℝ, f (r, θ) = 0 := by
        intro θ
        simp only [hf, hg]
        rw [indicator_of_notMem, smul_zero]
        change ¬ (r₁ < ‖_‖ ∧ ‖_‖ < r₂)
        rw [hnorm, abs_of_pos hr0]
        exact hra
      simp [hpt, hd]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner]
  -- the radial integral
  have hI : ∫ r in Ioi (0 : ℝ), deriv b r = -1 := by
    have hint' : IntegrableOn (deriv b) (Ioi 0) := by
      refine ((hb.continuous_deriv le_rfl).continuousOn.integrableOn_compact
        (isCompact_Icc (a := (0 : ℝ)) (b := a₂))).of_forall_diff_eq_zero measurableSet_Ioi ?_
      rintro x ⟨hx, hxK⟩
      apply hderiv0 x
      right
      by_contra hc
      push_neg at hc
      exact hxK ⟨le_of_lt hx, hc⟩
    have htend : Tendsto b atTop (𝓝 0) :=
      tendsto_const_nhds.congr' ((eventually_ge_atTop a₂).mono fun t ht => (hb0 t ht).symm)
    rw [integral_Ioi_of_hasDerivAt_of_tendsto hb.continuous.continuousWithinAt
      (fun x _ => (hb.differentiable (by norm_num) x).hasDerivAt) hint' htend,
      hb1 0 le_rfl ha₁0.le]
    ring
  rw [integral_mul_const, integral_neg, hI]
  ring

end ArithCoh.Jorgenson.Degeneration.TowerDualForms
