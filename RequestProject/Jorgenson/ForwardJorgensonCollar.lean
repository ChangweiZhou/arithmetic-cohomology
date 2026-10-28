module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Jorgenson Lemma 3.6: the collar model

The collar C_τ ≅ {|τ| < |z| < 1}. In log-polar coordinates z = e^{s + iθ},
s ∈ (-L, 0), L = -log|τ| > 0, its complete hyperbolic metric is
λ(s)² (ds² + dθ²) with

  λ(s) = a / sin(-a s),   a = π / L.

Proved here:
* `curvature_eq`: (log λ)'' = λ², i.e. the Gaussian curvature
  K = -λ⁻² Δ log λ equals -1 (λ depends only on s);
* `circleLength_ge`: the circle |z| = e^s has length 2π λ(s) ≥ 2π a, with
  equality exactly at the core s = -L/2 (|z| = |τ|^{1/2});
* `core_length`: the core geodesic length ℓ = 2πa satisfies
  ℓ/2π = 2π / (-log|τ|²) — the main term of Lemma 3.6.

Wolpert's comparison (the hyperbolic metric of X_τ equals the collar model on
C_τ up to a factor 1 + O((log|τ|)⁻²); [Wp1, §2], [Wp2, Ex. 4.3]) is the remaining
input. Under it, `lemma_3_6_ratio` gives the form used in Theorem 3.13:
(2π/(-log|τ|²)) / ℓ → 1/(2π).
-/

@[expose] public noncomputable section

open Real Filter Topology

namespace ArithCoh.Jorgenson.Collar

/-- The collar conformal factor λ(s) = a / sin(-a s). -/
def lam (a s : ℝ) : ℝ := a / Real.sin (-a * s)

theorem lam_pos {a s : ℝ} (ha : 0 < a) (hs : s < 0) (hs' : -π / a < s) : 0 < lam a s := by
  unfold lam
  refine div_pos ha (Real.sin_pos_of_pos_of_lt_pi (by nlinarith) ?_)
  have h0 : -s < π / a := by rw [neg_div] at hs'; linarith
  have := (lt_div_iff₀ ha).mp h0
  linarith

/-- log λ(s) = log a - log sin(-as) has second derivative λ(s)²: curvature -1. -/
theorem curvature_eq {a s : ℝ} (ha : 0 < a) (hs : s < 0) (hs' : -π / a < s) :
    deriv (deriv fun t => Real.log (lam a t)) s = lam a s ^ 2 := by
  have hsin : ∀ t, t < 0 → -π / a < t → 0 < Real.sin (-a * t) := fun t ht ht' => by
    have := lam_pos ha ht ht'
    unfold lam at this
    exact (div_pos_iff_of_pos_left ha).mp this
  -- On the open interval, log λ(t) = log a - log sin(-a t).
  have hU : Set.Ioo (-π / a) 0 ∈ 𝓝 s := Ioo_mem_nhds hs' hs
  have h1 : ∀ t ∈ Set.Ioo (-π / a) 0, HasDerivAt (fun t => Real.log (lam a t))
      (a * Real.cos (-a * t) / Real.sin (-a * t)) t := by
    intro t ht
    have hst := hsin t ht.2 ht.1
    have hd : HasDerivAt (fun t => Real.sin (-a * t)) (Real.cos (-a * t) * (-a)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-a)).sin
    have hl : HasDerivAt (fun t => lam a t)
        (-(a * (Real.cos (-a * t) * (-a))) / Real.sin (-a * t) ^ 2) t := by
      unfold lam; exact (hd.inv hst.ne').const_mul a |>.congr_deriv (by field_simp)
    have hlp : 0 < lam a t := lam_pos ha ht.2 ht.1
    convert hl.log hlp.ne' using 1
    unfold lam; field_simp
  have hderiv : (deriv fun t => Real.log (lam a t)) =ᶠ[𝓝 s]
      fun t => a * Real.cos (-a * t) / Real.sin (-a * t) :=
    Filter.eventually_of_mem hU fun t ht => (h1 t ht).deriv
  rw [hderiv.deriv_eq]
  have hst := hsin s hs hs'
  have hd : HasDerivAt (fun t => a * Real.cos (-a * t) / Real.sin (-a * t))
      (a * (-Real.sin (-a * s) * (-a)) / Real.sin (-a * s) -
        a * Real.cos (-a * s) * (Real.cos (-a * s) * (-a)) / Real.sin (-a * s) ^ 2) s := by
    have hc : HasDerivAt (fun t => Real.cos (-a * t)) (-Real.sin (-a * s) * (-a)) s := by
      simpa using ((hasDerivAt_id s).const_mul (-a)).cos
    have hsn : HasDerivAt (fun t => Real.sin (-a * t)) (Real.cos (-a * s) * (-a)) s := by
      simpa using ((hasDerivAt_id s).const_mul (-a)).sin
    have := (hc.const_mul a).div hsn hst.ne'
    convert this using 1
    field_simp
  rw [hd.deriv]
  unfold lam
  have hpy := Real.sin_sq_add_cos_sq (-(a * s))
  simp only [neg_mul] at hst ⊢
  field_simp
  rw [sub_neg_eq_add, hpy]

/-- Circle length 2πλ(s) ≥ 2πa, with equality at the core s = -L/2. -/
theorem circleLength_ge {a s : ℝ} (ha : 0 < a) (hs : s < 0) (hs' : -π / a < s) :
    2 * π * a ≤ 2 * π * lam a s := by
  have hsin : 0 < Real.sin (-a * s) := by
    have := lam_pos ha hs hs'; unfold lam at this; exact (div_pos_iff_of_pos_left ha).mp this
  have h1 : a ≤ lam a s := by
    unfold lam
    rw [le_div_iff₀ hsin]
    nlinarith [Real.sin_le_one (-a * s)]
  nlinarith [Real.pi_pos]

theorem core_lam {L : ℝ} (hL : 0 < L) : lam (π / L) (-L / 2) = π / L := by
  unfold lam
  have : -(π / L) * (-L / 2) = π / 2 := by field_simp
  rw [this, Real.sin_pi_div_two, div_one]

/-- The core geodesic length ℓ = 2π·(π/L), L = -log|τ|: ℓ/2π = 2π/(-log|τ|²). -/
theorem core_length {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) :
    2 * π * lam (π / -Real.log τ) (Real.log τ / 2) / (2 * π) = 2 * π / -Real.log (τ ^ 2) := by
  have hL : 0 < -Real.log τ := neg_pos.mpr (Real.log_neg hτ hτ1)
  have : Real.log τ / 2 = -(-Real.log τ) / 2 := by ring
  rw [this, core_lam hL, Real.log_pow]
  push_cast
  field_simp

/-- Lemma 3.6 in the form used for Theorem 3.13: if the hyperbolic length ℓ of
the pinching geodesic equals the model core length up to a factor
1 + O((log|τ|)⁻²) (Wolpert's comparison) — here only 1 + o(1) is needed —
then x/ℓ → 1/(2π) with x = 2π/(-log|τ|²). -/
theorem lemma_3_6_ratio {α : Type*} {F : Filter α} (τ ℓ : α → ℝ)
    (hτ : ∀ᶠ t in F, 0 < τ t ∧ τ t < 1)
    (hwolpert : Tendsto (fun t => ℓ t / (2 * π * lam (π / -Real.log (τ t)) (Real.log (τ t) / 2)))
      F (𝓝 1)) :
    Tendsto (fun t => (2 * π / -Real.log (τ t ^ 2)) / ℓ t) F (𝓝 (1 / (2 * π))) := by
  have h := hwolpert.inv₀ one_ne_zero
  rw [inv_one] at h
  have h2 := h.div_const (2 * π)
  refine h2.congr' ?_
  filter_upwards [hτ] with t ht
  rw [← core_length ht.1 ht.2]
  field_simp

end ArithCoh.Jorgenson.Collar
