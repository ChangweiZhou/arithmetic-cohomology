module

public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Convex.Basic

/-!
# Genus one, modular half (roadmap row E01, milestone M20a): the Dedekind eta function

Faltings, *Calculus on arithmetic surfaces*, p. 416:
`η(τ) = e^{πiτ/12} ∏_{n ≥ 1} (1 - e^{2πinτ})` (Mathlib's `ModularForm.eta`),
`‖η‖(a + ib) = b^{1/4} |η(a + ib)|`.

Main results:
* `faltingsEllipticEta_add_one`: `η(τ + 1) = e^{πi/12} η(τ)` (all `τ ∈ ℂ`);
* `faltingsEllipticEta_neg_inv`: `η(-1/τ) = √(-iτ) η(τ)` for `Im τ > 0`, with the principal
  branch `(-iτ)^{1/2}` (the branch of Mathlib's `jacobiTheta₂_functional_equation`).
  The proof compares logarithmic derivatives: `logDeriv_eta_eq_E2` and `G2_S_transform` give
  the same logarithmic derivative `(πi/12) E₂(τ) + 1/(2τ)` on both sides, and both sides agree
  at `τ = i`.
* `faltingsEllipticEtaNorm`: `‖η‖`.
-/

@[expose] public noncomputable section

open Complex Filter Topology
open scoped Real

namespace ArithCoh.Faltings.Elliptic

/-- Faltings' `‖η‖(a + ib) = b^{1/4} |η(a + ib)|` (p. 416). -/
def faltingsEllipticEtaNorm (τ : ℂ) : ℝ := τ.im ^ (1 / 4 : ℝ) * ‖ModularForm.eta τ‖

/-- `η(τ + 1) = e^{πi/12} η(τ)`. -/
theorem faltingsEllipticEta_add_one (z : ℂ) :
    ModularForm.eta (z + 1) = cexp (π * I / 12) * ModularForm.eta z := by
  have hq : ∀ n, ModularForm.eta_q n (z + 1) = ModularForm.eta_q n z := by
    intro n
    simp only [ModularForm.eta_q, Function.Periodic.qParam]
    congr 1
    rw [show 2 * (π : ℂ) * I * (z + 1) / ((1 : ℝ) : ℂ) =
        2 * π * I * z / ((1 : ℝ) : ℂ) + 2 * π * I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have h24 : Function.Periodic.qParam 24 (z + 1) =
      cexp (π * I / 12) * Function.Periodic.qParam 24 z := by
    simp only [Function.Periodic.qParam]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  unfold ModularForm.eta
  simp only [hq, h24]
  ring

/-- `η(τ + 1)^24 = η(τ)^24`. -/
theorem faltingsEllipticEta_add_one_pow24 (z : ℂ) :
    ModularForm.eta (z + 1) ^ 24 = ModularForm.eta z ^ 24 := by
  rw [faltingsEllipticEta_add_one, mul_pow, ← Complex.exp_nat_mul]
  have : ((24 : ℕ) : ℂ) * (π * I / 12) = 2 * π * I := by push_cast; ring
  rw [this, Complex.exp_two_pi_mul_I, one_mul]

theorem faltingsElliptic_isPreconnected_upperHalfPlaneSet :
    IsPreconnected UpperHalfPlane.upperHalfPlaneSet :=
  (convex_halfSpace_gt (f := Complex.im) Complex.imLm.isLinear 0).isPreconnected

theorem faltingsElliptic_neg_one_div_mem {z : ℂ} (hz : 0 < z.im) : 0 < (-1 / z).im := by
  have := (UpperHalfPlane.mk z hz).im_inv_neg_coe_pos
  simpa [neg_div, inv_neg, one_div] using this

theorem faltingsElliptic_neg_I_mul_mem_slitPlane {z : ℂ} (hz : 0 < z.im) :
    -I * z ∈ slitPlane := by
  left
  simpa [Complex.mul_re] using hz

theorem faltingsElliptic_hasDerivAt_neg_one_div {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (fun x : ℂ => -1 / x) ((z ^ 2)⁻¹) z := by
  have h := (hasDerivAt_inv hz).neg
  have hf : (fun x : ℂ => -1 / x) = fun x => -x⁻¹ := by
    funext x; rw [neg_div, one_div]
  rw [hf]
  simpa using h

theorem faltingsElliptic_hasDerivAt_sqrt {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (fun x : ℂ => (-I * x) ^ (1 / 2 : ℂ))
      ((1 / 2 : ℂ) * (-I * z) ^ ((1 / 2 : ℂ) - 1) * (-I)) z := by
  have h := ((hasDerivAt_id z).const_mul (-I)).cpow_const (c := (1 / 2 : ℂ))
    (by simpa using faltingsElliptic_neg_I_mul_mem_slitPlane hz)
  simpa using h

theorem faltingsElliptic_sqrt_ne_zero {z : ℂ} (hz : z ≠ 0) : (-I * z) ^ (1 / 2 : ℂ) ≠ 0 := by
  rw [Ne, Complex.cpow_eq_zero_iff]
  simp [hz]

theorem faltingsElliptic_logDeriv_sqrt {z : ℂ} (hz : 0 < z.im) :
    logDeriv (fun x : ℂ => (-I * x) ^ (1 / 2 : ℂ)) z = 1 / (2 * z) := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hb : -I * z ≠ 0 := mul_ne_zero (by simp) hz0
  rw [logDeriv_apply, (faltingsElliptic_hasDerivAt_sqrt hz).deriv,
    Complex.cpow_sub _ _ hb, Complex.cpow_one]
  have hs := faltingsElliptic_sqrt_ne_zero hz0
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- `E₂(-1/z) = z² E₂(z) - 6iz/π`, in the form used below (from Mathlib's `G2_S_transform`). -/
theorem faltingsElliptic_logDeriv_eta_neg_one_div {z : ℂ} (hz : 0 < z.im) :
    logDeriv (fun x : ℂ => ModularForm.eta (-1 / x)) z =
      (π * I / 12) * EisensteinSeries.E2 ⟨z, hz⟩ + 1 / (2 * z) := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hm := faltingsElliptic_neg_one_div_mem hz
  have hcomp : (fun x : ℂ => ModularForm.eta (-1 / x)) = ModularForm.eta ∘ fun x => -1 / x := rfl
  rw [hcomp, logDeriv_comp (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hm)
    (faltingsElliptic_hasDerivAt_neg_one_div hz0).differentiableAt,
    (faltingsElliptic_hasDerivAt_neg_one_div hz0).deriv]
  have hS : (⟨-1 / z, hm⟩ : UpperHalfPlane) = ModularGroup.S • (⟨z, hz⟩ : UpperHalfPlane) := by
    rw [UpperHalfPlane.modular_S_smul]
    ext
    simp [neg_div, inv_neg, one_div]
  have hE := ModularForm.logDeriv_eta_eq_E2 ⟨-1 / z, hm⟩
  simp only [UpperHalfPlane.coe_mk_subtype] at hE
  rw [hE, hS]
  have hG := EisensteinSeries.G2_S_transform ⟨z, hz⟩
  simp only [UpperHalfPlane.coe_mk_subtype] at hG
  have hE2 : ∀ w, EisensteinSeries.E2 w = (1 / (2 * riemannZeta 2)) * EisensteinSeries.G2 w :=
    fun w => rfl
  rw [hE2, hE2]
  have hGS : EisensteinSeries.G2 (ModularGroup.S • (⟨z, hz⟩ : UpperHalfPlane)) =
      z ^ 2 * (EisensteinSeries.G2 ⟨z, hz⟩ - 2 * π * I / z) := by
    rw [hG]
    field_simp
    ring
  rw [hGS, riemannZeta_two]
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- `η(-1/τ) = √(-iτ) · η(τ)` for `Im τ > 0` (principal branch). -/
theorem faltingsEllipticEta_neg_inv {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta (-1 / τ) = (-I * τ) ^ (1 / 2 : ℂ) * ModularForm.eta τ := by
  set U := UpperHalfPlane.upperHalfPlaneSet with hUdef
  set f : ℂ → ℂ := fun z => ModularForm.eta (-1 / z) with hfdef
  set g : ℂ → ℂ := fun z => (-I * z) ^ (1 / 2 : ℂ) * ModularForm.eta z with hgdef
  have hU : IsOpen U := UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hUc : IsPreconnected U := faltingsElliptic_isPreconnected_upperHalfPlaneSet
  have hne : ∀ z ∈ U, z ≠ 0 := fun z hz h => by
    have : (0 : ℝ) < z.im := hz
    simp [h] at this
  have hfda : ∀ z ∈ U, DifferentiableAt ℂ f z := fun z hz =>
    (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet
      (faltingsElliptic_neg_one_div_mem (z := z) hz)).comp z
      (faltingsElliptic_hasDerivAt_neg_one_div (hne z hz)).differentiableAt
  have hsda : ∀ z ∈ U, DifferentiableAt ℂ (fun x : ℂ => (-I * x) ^ (1 / 2 : ℂ)) z :=
    fun z hz => (faltingsElliptic_hasDerivAt_sqrt (z := z) hz).differentiableAt
  have hgda : ∀ z ∈ U, DifferentiableAt ℂ g z := fun z hz =>
    (hsda z hz).mul (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz)
  have hfn : ∀ z ∈ U, f z ≠ 0 := fun z hz =>
    ModularForm.eta_ne_zero (faltingsElliptic_neg_one_div_mem (z := z) hz)
  have hgn : ∀ z ∈ U, g z ≠ 0 := fun z hz =>
    mul_ne_zero (faltingsElliptic_sqrt_ne_zero (hne z hz)) (ModularForm.eta_ne_zero hz)
  have hlog : Set.EqOn (logDeriv f) (logDeriv g) U := by
    intro z hz
    have hz' : 0 < z.im := hz
    rw [hfdef, faltingsElliptic_logDeriv_eta_neg_one_div hz', hgdef,
      logDeriv_mul z (faltingsElliptic_sqrt_ne_zero (hne z hz)) (ModularForm.eta_ne_zero hz)
        (hsda z hz) (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz),
      faltingsElliptic_logDeriv_sqrt hz', ModularForm.logDeriv_eta_eq_E2 ⟨z, hz'⟩]
    simp only [UpperHalfPlane.coe_mk_subtype]
    ring
  obtain ⟨c, -, hc⟩ := (logDeriv_eqOn_iff (fun z hz => (hfda z hz).differentiableWithinAt)
    (fun z hz => (hgda z hz).differentiableWithinAt) hU hUc hgn hfn).1 hlog
  have hI : I ∈ U := by show (0 : ℝ) < I.im; simp
  have hcI := hc hI
  have hfI : f I = ModularForm.eta I := by
    simp only [hfdef]
    congr 1
    rw [div_I]
    simp
  have hgI : g I = ModularForm.eta I := by
    simp only [hgdef]
    rw [show -I * I = 1 by rw [neg_mul, Complex.I_mul_I, neg_neg], Complex.one_cpow, one_mul]
  rw [Pi.smul_apply, smul_eq_mul, hfI, hgI] at hcI
  have hc1 : c = 1 := by
    have h0 := ModularForm.eta_ne_zero hI
    have : (c - 1) * ModularForm.eta I = 0 := by rw [sub_mul, ← hcI]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h h0
  have := hc (show τ ∈ U from hτ)
  rw [hc1, one_smul] at this
  exact this

/-- `η(-1/τ)^24 = τ^12 η(τ)^24` for `Im τ > 0`. -/
theorem faltingsEllipticEta_neg_inv_pow24 {τ : ℂ} (hτ : 0 < τ.im) :
    ModularForm.eta (-1 / τ) ^ 24 = τ ^ 12 * ModularForm.eta τ ^ 24 := by
  rw [faltingsEllipticEta_neg_inv hτ, mul_pow, ← Complex.cpow_nat_mul]
  have : ((24 : ℕ) : ℂ) * (1 / 2 : ℂ) = ((12 : ℕ) : ℂ) := by push_cast; ring
  rw [this, Complex.cpow_natCast, mul_pow]
  have hI : (-I) ^ 12 = (1 : ℂ) := by
    rw [show (12 : ℕ) = 4 * 3 by norm_num, pow_mul]
    simp
  rw [hI, one_mul]

end ArithCoh.Faltings.Elliptic
