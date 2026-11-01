module

public import RequestProject.Theta.Surface.WedgeIntegral
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# Tower gluing (N3): the Poincaré lemma on an annulus
-/

@[expose] public noncomputable section

open Set Complex Filter
open scoped Topology

set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerGlue

/-- The pullback of a real covector field by `exp`. -/
def pullExp (β : ℂ → ℂ →L[ℝ] ℝ) (w : ℂ) : ℂ →L[ℝ] ℝ :=
  (β (exp w)).comp (exp w • (1 : ℂ →L[ℝ] ℂ))

theorem pullExp_apply (β : ℂ → ℂ →L[ℝ] ℝ) (w v : ℂ) : pullExp β w v = β (exp w) (exp w * v) := by
  simp [pullExp]

theorem hasFDerivAt_exp_real (w : ℂ) :
    HasFDerivAt exp (exp w • (1 : ℂ →L[ℝ] ℂ)) w := by
  have h := ((hasDerivAt_exp w).hasFDerivAt).restrictScalars ℝ
  convert h using 1
  ext v
  simp [mul_comm]

theorem differentiableAt_pullExp {β : ℂ → ℂ →L[ℝ] ℝ} {w : ℂ}
    (hβ : DifferentiableAt ℝ β (exp w)) : DifferentiableAt ℝ (pullExp β) w := by
  have h1 : DifferentiableAt ℝ (fun w => β (exp w)) w :=
    hβ.comp w (hasFDerivAt_exp_real w).differentiableAt
  have h2 : DifferentiableAt ℝ (fun w : ℂ => exp w • (1 : ℂ →L[ℝ] ℂ)) w :=
    ((hasFDerivAt_exp_real w).differentiableAt).smul_const _
  exact h1.clm_comp h2

theorem fderiv_pullExp_apply {β : ℂ → ℂ →L[ℝ] ℝ} {w : ℂ}
    (hβ : DifferentiableAt ℝ β (exp w)) (u v : ℂ) :
    fderiv ℝ (pullExp β) w u v =
      β (exp w) (exp w * u * v) + fderiv ℝ β (exp w) (exp w * u) (exp w * v) := by
  rw [← ArithCoh.Theta.fderiv_apply_const (differentiableAt_pullExp hβ) v u]
  have hc : HasFDerivAt (fun y => β (exp y))
      ((fderiv ℝ β (exp w)).comp (exp w • (1 : ℂ →L[ℝ] ℂ))) w :=
    hβ.hasFDerivAt.comp w (hasFDerivAt_exp_real w)
  have hu : HasFDerivAt (fun y => exp y * v) ((exp w * v) • (1 : ℂ →L[ℝ] ℂ)) w := by
    have h := (((hasDerivAt_exp w).mul_const v).hasFDerivAt).restrictScalars ℝ
    convert h using 1
    ext x
    simp [mul_comm]
  have h := hc.clm_apply hu
  have hf : (fun w => pullExp β w v) = fun y => β (exp y) (exp y * v) := by
    funext y; exact pullExp_apply β y v
  rw [hf, h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
    smul_eq_mul]
  ring_nf

theorem fderiv_pullExp_symm {β : ℂ → ℂ →L[ℝ] ℝ} {w : ℂ}
    (hβ : DifferentiableAt ℝ β (exp w))
    (hcl : ∀ u v, fderiv ℝ β (exp w) u v = fderiv ℝ β (exp w) v u) (u v : ℂ) :
    fderiv ℝ (pullExp β) w u v = fderiv ℝ (pullExp β) w v u := by
  rw [fderiv_pullExp_apply hβ, fderiv_pullExp_apply hβ, hcl, mul_right_comm]


/-! ### The strip and the annulus -/

/-- The open annulus `r₁ < |z| < r₂`. -/
def annulus (r₁ r₂ : ℝ) : Set ℂ := {z | r₁ < ‖z‖ ∧ ‖z‖ < r₂}

/-- The vertical strip `a < Re w < b`. -/
def strip (a b : ℝ) : Set ℂ := {w | a < w.re ∧ w.re < b}

theorem isOpen_annulus (r₁ r₂ : ℝ) : IsOpen (annulus r₁ r₂) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem isOpen_strip (a b : ℝ) : IsOpen (strip a b) :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)

theorem convex_strip (a b : ℝ) : Convex ℝ (strip a b) := by
  have h1 : Convex ℝ {w : ℂ | a < w.re} := convex_halfSpace_gt reLm.isLinear a
  have h2 : Convex ℝ {w : ℂ | w.re < b} := convex_halfSpace_lt reLm.isLinear b
  exact h1.inter h2

theorem exp_mem_annulus {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) {w : ℂ}
    (hw : w ∈ strip (Real.log r₁) (Real.log r₂)) : exp w ∈ annulus r₁ r₂ := by
  rw [annulus, mem_setOf_eq, norm_exp]
  exact ⟨by rw [← Real.exp_log h₁]; exact Real.exp_lt_exp.mpr hw.1,
    by rw [← Real.exp_log h₂]; exact Real.exp_lt_exp.mpr hw.2⟩

theorem log_norm_mem_strip {r₁ r₂ : ℝ} (h₁ : 0 < r₁) {z : ℂ} (hz : z ∈ annulus r₁ r₂) :
    Real.log ‖z‖ ∈ Set.Ioo (Real.log r₁) (Real.log r₂) := by
  have hz0 : 0 < ‖z‖ := h₁.trans hz.1
  exact ⟨Real.log_lt_log h₁ hz.1, Real.log_lt_log hz0 hz.2⟩

theorem add_int_mem_strip {a b : ℝ} {w : ℂ} (hw : w ∈ strip a b) (n : ℤ) :
    w + n * (2 * Real.pi * I) ∈ strip a b := by
  have : (w + n * (2 * Real.pi * I)).re = w.re := by simp
  rw [strip, mem_setOf_eq, this]
  exact hw

/-! ### The Poincaré lemma on the annulus -/

variable {r₁ r₂ : ℝ} {β : ℂ → ℂ →L[ℝ] ℝ}

/-- The circle `t ↦ ρ exp(2π i t)`. -/
def circ (ρ t : ℝ) : ℂ := (ρ : ℂ) * exp (((2 * Real.pi * t : ℝ) : ℂ) * I)

/-- **The Poincaré lemma on an annulus**: a closed `C¹` real covector field on `r₁ < |z| < r₂`
with zero period around one circle `|z| = ρ` has a primitive. -/
theorem exists_primitive_annulus (h₁ : 0 < r₁)
    (hβ : DifferentiableOn ℝ β (annulus r₁ r₂))
    (hcl : ∀ z ∈ annulus r₁ r₂, ∀ u v, fderiv ℝ β z u v = fderiv ℝ β z v u)
    {ρ : ℝ} (hρ : r₁ < ρ ∧ ρ < r₂)
    (hper : ∫ t in (0 : ℝ)..1, β (circ ρ t) (circ ρ t * ((2 * Real.pi : ℝ) * I)) = 0) :
    ∃ ψ : ℂ → ℝ, ∀ z ∈ annulus r₁ r₂, HasFDerivAt ψ (β z) z := by
  have h₂ : 0 < r₂ := h₁.trans (hρ.1.trans hρ.2)
  have hρ0 : 0 < ρ := h₁.trans hρ.1
  set Sg := strip (Real.log r₁) (Real.log r₂) with hSg
  have hA := isOpen_annulus r₁ r₂
  have hβat : ∀ w ∈ Sg, DifferentiableAt ℝ β (exp w) := fun w hw =>
    hβ.differentiableAt (hA.mem_nhds (exp_mem_annulus h₁ h₂ hw))
  -- the primitive on the strip
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℝ, ∀ w ∈ Sg, HasFDerivAt F (pullExp β w) w :=
    (convex_strip _ _).exists_forall_hasFDerivAt_of_fderiv_symmetric (isOpen_strip _ _)
      (fun w hw => (differentiableAt_pullExp (hβat w hw)).differentiableWithinAt)
      (fun w hw u v => fderiv_pullExp_symm (hβat w hw)
        (hcl _ (exp_mem_annulus h₁ h₂ hw)) u v)
  have hper2 : ∀ w : ℂ, pullExp β (w + 2 * Real.pi * I) = pullExp β w := by
    intro w
    simp only [pullExp, exp_add, exp_two_pi_mul_I, mul_one]
  -- the jump is constant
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
  have hD0 : D w₀ = 0 := by
    have hder : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => F (w₀ + ((2 * Real.pi * t : ℝ) : ℂ) * I))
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
      have hpc : ContinuousOn (pullExp β) Sg := fun w hw =>
        (differentiableAt_pullExp (hβat w hw)).continuousAt.continuousWithinAt
      have hcurve : Continuous fun t : ℝ => w₀ + ((2 * Real.pi * t : ℝ) : ℂ) * I := by fun_prop
      have := (hpc.comp_continuous hcurve hseg).clm_apply
        (continuous_const : Continuous fun _ : ℝ => (((2 * Real.pi : ℝ) : ℂ) * I))
      convert this using 2 with t
      simp only [Function.comp_apply, pullExp_apply, hexp]
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (hcont.intervalIntegrable 0 1)
    rw [hper] at hI
    simp only [mul_one, mul_zero, ofReal_zero, zero_mul, add_zero] at hI
    have : D w₀ = F (w₀ + ((2 * Real.pi : ℝ) : ℂ) * I) - F w₀ := by
      simp only [hD]; congr 2; push_cast; ring
    rw [this]
    linarith
  have hDz : ∀ w ∈ Sg, F (w + 2 * Real.pi * I) = F w := by
    intro w hw
    have := hDc w hw w₀ hw₀S
    rw [hD0] at this
    simpa [hD, sub_eq_zero] using this
  have hFint : ∀ n : ℤ, ∀ w ∈ Sg, F (w + n * (2 * Real.pi * I)) = F w := by
    intro n
    induction n using Int.induction_on with
    | zero => intro w _; simp
    | succ n ih =>
      intro w hw
      have h := hDz _ (add_int_mem_strip hw n)
      rw [← ih w hw, ← h]
      congr 1
      push_cast; ring
    | pred n ih =>
      intro w hw
      have h := hDz _ (add_int_mem_strip hw (-(n : ℤ) - 1))
      rw [← ih w hw, ← h]
      congr 1
      push_cast; ring
  -- descend by `log`
  refine ⟨fun z => F (log z), fun z hz => ?_⟩
  have hz0 : z ≠ 0 := norm_pos_iff.mp (h₁.trans hz.1)
  obtain ⟨L, hL, hLe, hLre⟩ : ∃ L : ℂ → ℂ, HasDerivAt L z⁻¹ z ∧
      (∀ᶠ w in 𝓝 z, exp (L w) = w) ∧ ∀ w, (L w).re = Real.log ‖w‖ := by
    by_cases hs : z ∈ slitPlane
    · refine ⟨log, hasDerivAt_log hs, ?_, log_re⟩
      filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
      exact exp_log hw
    · have hs' : -z ∈ slitPlane := by
        rw [mem_slitPlane_iff] at hs ⊢
        push_neg at hs
        have hre : z.re ≠ 0 := fun h => hz0 (Complex.ext h (by simpa using hs.2))
        left
        simp only [neg_re]
        exact neg_pos.mpr (lt_of_le_of_ne hs.1 hre)
      refine ⟨fun w => log (-w) + Real.pi * I, ?_, ?_, ?_⟩
      · have h := ((hasDerivAt_log hs').comp z (hasDerivAt_neg z)).add_const ((Real.pi : ℂ) * I)
        convert h using 1
        field_simp
      · filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
        rw [exp_add, exp_log (neg_ne_zero.mpr hw), exp_pi_mul_I]
        ring
      · intro w
        simp [log_re]
  have hLS : ∀ w ∈ annulus r₁ r₂, L w ∈ Sg := by
    intro w hw
    have := log_norm_mem_strip h₁ hw
    simp only [hSg, strip, mem_setOf_eq, hLre]
    exact this
  have heq : (fun z => F (log z)) =ᶠ[𝓝 z] F ∘ L := by
    filter_upwards [hLe, hA.mem_nhds hz, isOpen_ne.mem_nhds hz0] with w hw hwA hw0
    have h : exp (log w) = exp (L w) := by rw [exp_log hw0, hw]
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp h
    simp only [Function.comp_apply]
    rw [hn]
    exact hFint n _ (hLS w hwA)
  refine HasFDerivAt.congr_of_eventuallyEq ?_ heq
  have hLz := hLe.self_of_nhds
  have hc := (hF (L z) (hLS z hz)).comp z ((hL.hasFDerivAt).restrictScalars ℝ)
  convert hc using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    pullExp_apply, hLz]
  congr 1
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  field_simp

end ArithCoh.Jorgenson.Degeneration.TowerGlue
