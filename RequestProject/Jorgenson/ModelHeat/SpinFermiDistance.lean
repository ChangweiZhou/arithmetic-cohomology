module

public import RequestProject.Jorgenson.ModelHeat.CollarLimit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Fermi-coordinate distance on `Γ_ℓ \ ℍ` and Gaussian off-diagonal decay, uniform in `ℓ`

This file proves the geometric and counting inputs for Jorgenson's (4.14) (p. 26): Gaussian
decay of the collar heat kernel in the *intrinsic* hyperbolic distance of the quotient cylinder
`A_ℓ = Γ_ℓ \ ℍ`, uniformly in the cylinder length `ℓ`.

* `cosh_dist_point` (**Fermi distance formula**): for the Fermi parametrization
  `point ℓ r θ` of `Degeneration/HyperbolicCylinder.lean`,
  `cosh d(point ℓ r θ, point ℓ s φ) = cosh r cosh s cosh(ℓ(θ-φ)) - sinh r sinh s`
  `= cosh(r-s) + 2 cosh r cosh s sinh²(ℓ(θ-φ)/2)`.
* `cylDist ℓ r θ s φ = inf_n d(point ℓ r θ, e^{nℓ} point ℓ s φ)` is the distance on `A_ℓ`;
  `abs_sub_le_cylDist : |r - s| ≤ cylDist`.
* `tsum_inv_one_add_mul_sq_le` (**counting**): `Σ_{n ∈ ℤ} 1/(1 + b (x-n)²) ≤ 2 + π/√b`.
* `hypKernel_point_le_gaussian` (**scalar (4.14), uniform in ℓ**): if the warp of the first point
  is bounded below, `κ ≤ ℓ cosh r`, then for every `0 < ε` and every second point,
  `K_ℓ(t, x, y) ≤ e^{-t/4}/(4πt) · e^{t/ε} (2 + π√2 e^{t/(4ε)}/κ) · e^{-(1-2ε) d_{A_ℓ}(x,y)²/(4t)}`.
  The constant is independent of `ℓ > 0`, of the angular coordinates and of the second point.

The Gaussian constant is `4/(1-2ε)` for every `ε > 0`, not the printed `4`: the lattice count near the
core costs a factor `e^{d/2}`, and for the scalar kernel that loss is real (see the spike notes).
-/

@[expose] public noncomputable section

open Real Set Filter Topology UpperHalfPlane

namespace ArithCoh.Jorgenson.ModelHeat

open Degeneration.Cylinder (point warp)

/-! ### The Fermi distance formula -/

theorem cosh_dist_point (ℓ r θ s φ : ℝ) :
    Real.cosh (dist (point ℓ r θ) (point ℓ s φ)) =
      Real.cosh r * Real.cosh s * Real.cosh (ℓ * (θ - φ)) - Real.sinh r * Real.sinh s := by
  rw [UpperHalfPlane.cosh_dist, Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
    Degeneration.Cylinder.point_re, Degeneration.Cylinder.point_im, Degeneration.Cylinder.x,
    Degeneration.Cylinder.y]
  set A := Real.exp (ℓ * θ)
  set B := Real.exp (ℓ * φ)
  have hA : 0 < A := Real.exp_pos _
  have hB : 0 < B := Real.exp_pos _
  have hcr := Real.cosh_pos r
  have hcs := Real.cosh_pos s
  have hr := Real.cosh_sq_sub_sinh_sq r
  have hs := Real.cosh_sq_sub_sinh_sq s
  have hC : 2 * A * B * Real.cosh (ℓ * (θ - φ)) = A ^ 2 + B ^ 2 := by
    rw [Real.cosh_eq]
    have h1 : Real.exp (ℓ * (θ - φ)) * B = A := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-(ℓ * (θ - φ))) * A = B := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith [h1, h2]
  field_simp
  linear_combination (-(Real.cosh r ^ 2 * Real.cosh s ^ 2)) * hC +
    (-(A ^ 2 * Real.cosh s ^ 2)) * hr + (-(B ^ 2 * Real.cosh r ^ 2)) * hs

theorem cosh_dist_point' (ℓ r θ s φ : ℝ) :
    Real.cosh (dist (point ℓ r θ) (point ℓ s φ)) =
      Real.cosh (r - s) + 2 * Real.cosh r * Real.cosh s * Real.sinh (ℓ * (θ - φ) / 2) ^ 2 := by
  rw [cosh_dist_point, Real.cosh_sub]
  have h : Real.cosh (ℓ * (θ - φ)) = 1 + 2 * Real.sinh (ℓ * (θ - φ) / 2) ^ 2 := by
    have := Real.cosh_two_mul (ℓ * (θ - φ) / 2)
    rw [show 2 * (ℓ * (θ - φ) / 2) = ℓ * (θ - φ) by ring] at this
    rw [this]; nlinarith [Real.cosh_sq_sub_sinh_sq (ℓ * (θ - φ) / 2)]
  rw [h]; ring

/-- The Fermi radius is `1`-Lipschitz: `|r - s| ≤ d(point ℓ r θ, point ℓ s φ)`. -/
theorem abs_sub_le_dist_point (ℓ r θ s φ : ℝ) :
    |r - s| ≤ dist (point ℓ r θ) (point ℓ s φ) := by
  have h : Real.cosh (r - s) ≤ Real.cosh (dist (point ℓ r θ) (point ℓ s φ)) := by
    rw [cosh_dist_point']
    have : 0 ≤ 2 * Real.cosh r * Real.cosh s * Real.sinh (ℓ * (θ - φ) / 2) ^ 2 := by
      have := Real.cosh_pos r; have := Real.cosh_pos s; positivity
    linarith
  rw [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg] at h
  exact h

/-- Angular separation: `cosh d ≥ 1 + (ℓ cosh r)(ℓ cosh s)(θ - φ)²/2`. -/
theorem one_add_warp_mul_le_cosh_dist (ℓ r θ s φ : ℝ) :
    1 + warp ℓ r * warp ℓ s * (θ - φ) ^ 2 / 2 ≤
      Real.cosh (dist (point ℓ r θ) (point ℓ s φ)) := by
  rw [cosh_dist_point']
  have h1 := Real.one_le_cosh (r - s)
  have h2 : (ℓ * (θ - φ) / 2) ^ 2 ≤ Real.sinh (ℓ * (θ - φ) / 2) ^ 2 := by
    rw [← sq_abs, ← sq_abs (Real.sinh _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_sinh_ge _) 2
  have hc : 0 ≤ 2 * Real.cosh r * Real.cosh s := by
    have := Real.cosh_pos r; have := Real.cosh_pos s; positivity
  have h3 := mul_le_mul_of_nonneg_left h2 hc
  unfold warp
  nlinarith

/-- `cosh r ≤ cosh s · e^{|r - s|}`. -/
theorem cosh_le_cosh_mul_exp (r s : ℝ) : Real.cosh r ≤ Real.cosh s * Real.exp |r - s| := by
  have e : Real.cosh r = Real.cosh s * Real.cosh (r - s) + Real.sinh s * Real.sinh (r - s) := by
    rw [← Real.cosh_add]; ring_nf
  have h1 : Real.sinh s * Real.sinh (r - s) ≤ Real.cosh s * |Real.sinh (r - s)| := by
    calc Real.sinh s * Real.sinh (r - s) ≤ |Real.sinh s * Real.sinh (r - s)| := le_abs_self _
      _ = |Real.sinh s| * |Real.sinh (r - s)| := abs_mul _ _
      _ ≤ Real.cosh s * |Real.sinh (r - s)| := by
          gcongr
          rw [Real.abs_sinh, ← Real.cosh_abs s]; exact (Real.sinh_lt_cosh _).le
  have h2 : Real.cosh (r - s) + |Real.sinh (r - s)| = Real.exp |r - s| := by
    rcases le_or_gt 0 (r - s) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr h), Real.cosh_add_sinh]
    · rw [abs_of_neg h, abs_of_neg (Real.sinh_neg_iff.mpr h), ← Real.cosh_neg, ← Real.sinh_neg,
        Real.cosh_add_sinh]
  have hc := Real.cosh_pos s
  rw [e, ← h2]
  nlinarith

/-! ### Distance on the quotient cylinder `A_ℓ = Γ_ℓ \ ℍ` -/

/-- The distance on `A_ℓ` between the classes of `point ℓ r θ` and `point ℓ s φ`. -/
def cylDist (ℓ r θ s φ : ℝ) : ℝ := ⨅ n : ℤ, dist (point ℓ r θ) (dil ℓ n (point ℓ s φ))

theorem bddBelow_cylDist (ℓ r θ s φ : ℝ) :
    BddBelow (range fun n : ℤ => dist (point ℓ r θ) (dil ℓ n (point ℓ s φ))) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact dist_nonneg⟩

theorem cylDist_le (ℓ r θ s φ : ℝ) (n : ℤ) :
    cylDist ℓ r θ s φ ≤ dist (point ℓ r θ) (dil ℓ n (point ℓ s φ)) :=
  ciInf_le (bddBelow_cylDist ℓ r θ s φ) n

theorem dist_dil_point (ℓ r θ s φ : ℝ) (n : ℤ) :
    dist (point ℓ r θ) (dil ℓ n (point ℓ s φ)) = dist (point ℓ r θ) (point ℓ s (φ + n)) := by
  rw [dil_point]

theorem abs_sub_le_cylDist (ℓ r θ s φ : ℝ) : |r - s| ≤ cylDist ℓ r θ s φ :=
  le_ciInf fun n => by rw [dist_dil_point]; exact abs_sub_le_dist_point ℓ r θ s (φ + n)

theorem cylDist_nonneg (ℓ r θ s φ : ℝ) : 0 ≤ cylDist ℓ r θ s φ :=
  (abs_nonneg _).trans (abs_sub_le_cylDist ℓ r θ s φ)

/-- The warp of the second point is controlled by the warp of the first and the distance. -/
theorem warp_mul_exp_neg_le {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (r θ s φ : ℝ) :
    warp ℓ r * Real.exp (-cylDist ℓ r θ s φ) ≤ warp ℓ s := by
  unfold warp
  have h1 := cosh_le_cosh_mul_exp r s
  have h2 : Real.exp (-cylDist ℓ r θ s φ) ≤ Real.exp (-|r - s|) :=
    Real.exp_le_exp.mpr (neg_le_neg (abs_sub_le_cylDist ℓ r θ s φ))
  have h3 : Real.cosh r * Real.exp (-|r - s|) ≤ Real.cosh s := by
    have := Real.exp_pos |r - s|
    calc Real.cosh r * Real.exp (-|r - s|)
        ≤ Real.cosh s * Real.exp |r - s| * Real.exp (-|r - s|) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.cosh s := by rw [mul_assoc, ← Real.exp_add]; simp
  have h4 : Real.cosh r * Real.exp (-cylDist ℓ r θ s φ) ≤ Real.cosh s :=
    (mul_le_mul_of_nonneg_left h2 (Real.cosh_pos r).le).trans h3
  calc ℓ * Real.cosh r * Real.exp (-cylDist ℓ r θ s φ)
      = ℓ * (Real.cosh r * Real.exp (-cylDist ℓ r θ s φ)) := by ring
    _ ≤ ℓ * Real.cosh s := mul_le_mul_of_nonneg_left h4 hℓ

/-! ### Bounded warp: the Fermi radius controls the quotient distance from above -/

/-- `sinh a ≤ a cosh a` for `a ≥ 0`. -/
theorem sinh_le_mul_cosh {a : ℝ} (ha : 0 ≤ a) : Real.sinh a ≤ a * Real.cosh a := by
  have h := (convex_Icc 0 a).image_sub_le_mul_sub_of_deriv_le
    (f := Real.sinh) Real.continuous_sinh.continuousOn
    Real.differentiable_sinh.differentiableOn (C := Real.cosh a) (fun x hx => by
      rw [interior_Icc] at hx
      rw [Real.deriv_sinh, Real.cosh_le_cosh, abs_of_pos hx.1, abs_of_nonneg ha]
      exact hx.2.le)
    0 ⟨le_rfl, ha⟩ a ⟨ha, le_rfl⟩ ha
  rw [Real.sinh_zero, sub_zero, sub_zero] at h
  linarith [mul_comm a (Real.cosh a)]

theorem abs_sinh_le_mul_cosh (u : ℝ) : |Real.sinh u| ≤ |u| * Real.cosh u := by
  rw [Real.abs_sinh, ← Real.cosh_abs u]
  exact sinh_le_mul_cosh (abs_nonneg u)

theorem cosh_le_exp_abs (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  rw [← Real.cosh_abs]
  exact (cosh_le_exp_of_nonneg (abs_nonneg x))

/-- The additive constant `L(W) = log(2 + W² cosh²(W/4)/4)`. -/
def warpShift (W : ℝ) : ℝ := Real.log (2 + W ^ 2 * Real.cosh (W / 4) ^ 2 / 4)

theorem warpShift_nonneg (W : ℝ) : 0 ≤ warpShift W :=
  Real.log_nonneg (by have : 0 ≤ W ^ 2 * Real.cosh (W / 4) ^ 2 / 4 := by positivity
                      linarith)

/-- If both warps are at most `W` and the angular offset is at most `1/2`, then
`d(point ℓ r θ, point ℓ s φ) ≤ |r - s| + L(W)`. -/
theorem dist_point_le_of_warp {ℓ r θ s φ W : ℝ} (hr : |warp ℓ r| ≤ W) (hs : |warp ℓ s| ≤ W)
    (hθ : |θ - φ| ≤ 1 / 2) :
    dist (point ℓ r θ) (point ℓ s φ) ≤ |r - s| + warpShift W := by
  set ρ := dist (point ℓ r θ) (point ℓ s φ)
  have hcr := Real.cosh_pos r
  have hcs := Real.cosh_pos s
  have hwr : |ℓ| * Real.cosh r ≤ W := by
    rwa [warp, abs_mul, abs_of_pos hcr] at hr
  have hws : |ℓ| * Real.cosh s ≤ W := by
    rwa [warp, abs_mul, abs_of_pos hcs] at hs
  have hW0 : 0 ≤ W := (abs_nonneg _).trans hr
  have hℓW : |ℓ| ≤ W := le_trans (le_mul_of_one_le_right (abs_nonneg ℓ) (Real.one_le_cosh r)) hwr
  set u := ℓ * (θ - φ) / 2
  have hu : |u| ≤ W / 4 := by
    simp only [u, abs_div, abs_mul, abs_two]
    have : |ℓ| * |θ - φ| ≤ W * (1 / 2) :=
      mul_le_mul hℓW hθ (abs_nonneg _) hW0
    linarith
  have hcu : Real.cosh u ≤ Real.cosh (W / 4) := by
    rw [Real.cosh_le_cosh]; rwa [abs_of_nonneg (by positivity : 0 ≤ W / 4)]
  have hsu : Real.sinh u ^ 2 ≤ u ^ 2 * Real.cosh (W / 4) ^ 2 := by
    have h1 := abs_sinh_le_mul_cosh u
    have h2 : |Real.sinh u| ≤ |u| * Real.cosh (W / 4) :=
      h1.trans (mul_le_mul_of_nonneg_left hcu (abs_nonneg u))
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rwa [sq_abs, mul_pow, sq_abs] at h3
  have hA : 2 * Real.cosh r * Real.cosh s * Real.sinh u ^ 2 ≤
      W ^ 2 * Real.cosh (W / 4) ^ 2 / 8 := by
    have hu2 : u ^ 2 = ℓ ^ 2 * (θ - φ) ^ 2 / 4 := by simp only [u]; ring
    have hθ2 : (θ - φ) ^ 2 ≤ 1 / 4 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hθ 2
      rw [sq_abs] at this; linarith
    have hprod : (|ℓ| * Real.cosh r) * (|ℓ| * Real.cosh s) ≤ W ^ 2 := by
      have := mul_le_mul hwr hws (by positivity) hW0
      nlinarith
    have hℓ2 : ℓ ^ 2 = |ℓ| ^ 2 := (sq_abs ℓ).symm
    calc 2 * Real.cosh r * Real.cosh s * Real.sinh u ^ 2
        ≤ 2 * Real.cosh r * Real.cosh s * (u ^ 2 * Real.cosh (W / 4) ^ 2) := by
          gcongr
      _ = (|ℓ| * Real.cosh r) * (|ℓ| * Real.cosh s) * (θ - φ) ^ 2 / 2 *
            Real.cosh (W / 4) ^ 2 := by rw [hu2, hℓ2]; ring
      _ ≤ W ^ 2 * (1 / 4) / 2 * Real.cosh (W / 4) ^ 2 := by
          have : 0 ≤ (θ - φ) ^ 2 := sq_nonneg _
          have : 0 ≤ (|ℓ| * Real.cosh r) * (|ℓ| * Real.cosh s) := by positivity
          gcongr
      _ = W ^ 2 * Real.cosh (W / 4) ^ 2 / 8 := by ring
  have hcosh : Real.cosh ρ ≤ Real.exp |r - s| + W ^ 2 * Real.cosh (W / 4) ^ 2 / 8 := by
    rw [cosh_dist_point']
    have := cosh_le_exp_abs (r - s)
    linarith
  have hexp : Real.exp ρ ≤ (2 + W ^ 2 * Real.cosh (W / 4) ^ 2 / 4) * Real.exp |r - s| := by
    have h1 : Real.exp ρ ≤ 2 * Real.cosh ρ := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-ρ)]
    have h2 : 1 ≤ Real.exp |r - s| := Real.one_le_exp (abs_nonneg _)
    have h3 : 0 ≤ W ^ 2 * Real.cosh (W / 4) ^ 2 / 8 := by positivity
    nlinarith
  have hpos : 0 < 2 + W ^ 2 * Real.cosh (W / 4) ^ 2 / 4 := by positivity
  unfold warpShift
  have := Real.log_le_log (Real.exp_pos ρ) hexp
  rw [Real.log_exp, Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  linarith

/-- **The quotient distance under bounded warp**: `d_{A_ℓ} ≤ |r - s| + L(W)`. -/
theorem cylDist_le_of_warp {ℓ r θ s φ W : ℝ} (hr : |warp ℓ r| ≤ W) (hs : |warp ℓ s| ≤ W) :
    cylDist ℓ r θ s φ ≤ |r - s| + warpShift W := by
  refine (cylDist_le ℓ r θ s φ (round (θ - φ))).trans ?_
  rw [dist_dil_point]
  refine dist_point_le_of_warp hr hs ?_
  have := abs_sub_round (θ - φ)
  rwa [show θ - (φ + (round (θ - φ) : ℝ)) = θ - φ - round (θ - φ) by ring]

/-- Converting a Fermi-radius Gaussian into an intrinsic one under bounded warp:
`e^{-(r-s)²/(16t)} ≤ e^{L(W)²/(16t)} e^{-d_{A_ℓ}²/(32t)}`. -/
theorem exp_neg_sq_sub_le_cylDist {ℓ r θ s φ W t : ℝ} (ht : 0 < t) (hr : |warp ℓ r| ≤ W)
    (hs : |warp ℓ s| ≤ W) :
    Real.exp (-(s - r) ^ 2 / (16 * t)) ≤
      Real.exp (warpShift W ^ 2 / (16 * t)) * Real.exp (-cylDist ℓ r θ s φ ^ 2 / (32 * t)) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  set D := cylDist ℓ r θ s φ
  set L := warpShift W
  have hD : D ≤ |r - s| + L := cylDist_le_of_warp hr hs
  have hD0 : 0 ≤ D := cylDist_nonneg ℓ r θ s φ
  have hL0 : 0 ≤ L := warpShift_nonneg W
  have key : D ^ 2 / 2 - L ^ 2 ≤ (s - r) ^ 2 := by
    have hrs : (s - r) ^ 2 = |r - s| ^ 2 := by rw [sq_abs]; ring
    rcases le_or_gt D L with h | h
    · nlinarith [sq_nonneg (s - r)]
    · have h1 : D - L ≤ |r - s| := by linarith
      have h2 : (D - L) ^ 2 ≤ |r - s| ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
      nlinarith [sq_nonneg (D - 2 * L)]
  have e : L ^ 2 / (16 * t) + -D ^ 2 / (32 * t) = -(D ^ 2 / 2 - L ^ 2) / (16 * t) := by
    field_simp; ring
  rw [e]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

/-! ### Counting lattice points: `Σ_n 1/(1 + b (x-n)²) ≤ 2 + π/√b` -/

theorem arctan_sub_ge {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    (v - u) / (1 + v ^ 2) ≤ Real.arctan v - Real.arctan u := by
  have h := (convex_Icc u v).mul_sub_le_image_sub_of_le_deriv
    (f := Real.arctan) Real.continuous_arctan.continuousOn
    Real.differentiable_arctan.differentiableOn (C := 1 / (1 + v ^ 2)) (fun x hx => by
      rw [interior_Icc] at hx
      rw [Real.deriv_arctan]
      apply one_div_le_one_div_of_le (by positivity)
      have : x ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ (hu.trans hx.1.le) hx.2.le 2
      linarith)
    u ⟨le_rfl, huv⟩ v ⟨huv, le_rfl⟩ huv
  rw [div_eq_mul_one_div, mul_comm]; exact h

theorem inv_one_add_mul_sq_le {b : ℝ} (hb : 0 < b) (k : ℕ) :
    1 / (1 + b * ((k : ℝ) + 1) ^ 2) ≤
      (Real.arctan (Real.sqrt b * ((k : ℝ) + 1)) - Real.arctan (Real.sqrt b * k)) / Real.sqrt b := by
  have hs : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hs2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
  have h := arctan_sub_ge (u := Real.sqrt b * k) (v := Real.sqrt b * ((k : ℝ) + 1))
    (by positivity) (by nlinarith)
  rw [le_div_iff₀ hs]
  have e : (Real.sqrt b * ((k : ℝ) + 1) - Real.sqrt b * k) / (1 + (Real.sqrt b * ((k : ℝ) + 1)) ^ 2)
      = 1 / (1 + b * ((k : ℝ) + 1) ^ 2) * Real.sqrt b := by
    rw [mul_pow, hs2]; field_simp; ring
  rw [← e]; exact h

theorem sum_range_inv_one_add_mul_sq_le {b : ℝ} (hb : 0 < b) (N : ℕ) :
    ∑ k ∈ Finset.range N, 1 / (1 + b * (k : ℝ) ^ 2) ≤ 1 + π / (2 * Real.sqrt b) := by
  have hs : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  rcases N with _ | N
  · simp; positivity
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero, div_one]
  have h1 : ∑ k ∈ Finset.range N, 1 / (1 + b * ((k : ℝ) + 1) ^ 2) ≤
      ∑ k ∈ Finset.range N, (Real.arctan (Real.sqrt b * ((k : ℝ) + 1)) -
        Real.arctan (Real.sqrt b * k)) / Real.sqrt b :=
    Finset.sum_le_sum fun k _ => inv_one_add_mul_sq_le hb k
  have h2 : ∑ k ∈ Finset.range N, (Real.arctan (Real.sqrt b * ((k : ℝ) + 1)) -
      Real.arctan (Real.sqrt b * k)) / Real.sqrt b =
      Real.arctan (Real.sqrt b * N) / Real.sqrt b := by
    rw [← Finset.sum_div]
    have := Finset.sum_range_sub (fun k : ℕ => Real.arctan (Real.sqrt b * k)) N
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, Real.arctan_zero,
      sub_zero] at this
    rw [this]
  have h3 : Real.arctan (Real.sqrt b * N) / Real.sqrt b ≤ π / (2 * Real.sqrt b) := by
    rw [div_le_div_iff₀ hs (by positivity)]
    have := Real.arctan_lt_pi_div_two (Real.sqrt b * N)
    nlinarith
  linarith

theorem summable_inv_one_add_mul_sq_nat {b : ℝ} (hb : 0 < b) :
    Summable (fun k : ℕ => 1 / (1 + b * (k : ℝ) ^ 2)) :=
  summable_of_sum_range_le (fun k => by positivity) (sum_range_inv_one_add_mul_sq_le hb)

theorem tsum_inv_one_add_mul_sq_nat_le {b : ℝ} (hb : 0 < b) :
    ∑' k : ℕ, 1 / (1 + b * (k : ℝ) ^ 2) ≤ 1 + π / (2 * Real.sqrt b) :=
  Real.tsum_le_of_sum_range_le (fun k => by positivity) (sum_range_inv_one_add_mul_sq_le hb)

theorem inv_one_add_mul_sq_anti {b u v : ℝ} (hb : 0 ≤ b) (h : v ^ 2 ≤ u ^ 2) :
    1 / (1 + b * u ^ 2) ≤ 1 / (1 + b * v ^ 2) :=
  one_div_le_one_div_of_le (by positivity) (by nlinarith)

/-- **Lattice counting on a shifted line**: `Σ_{n ∈ ℤ} 1/(1 + b(x-n)²) ≤ 2 + π/√b`. -/
theorem summable_inv_one_add_mul_sq {b : ℝ} (hb : 0 < b) (x : ℝ) :
    Summable (fun n : ℤ => 1 / (1 + b * (x - n) ^ 2)) ∧
      ∑' n : ℤ, 1 / (1 + b * (x - n) ^ 2) ≤ 2 + π / Real.sqrt b := by
  set N : ℤ := ⌊x⌋ + 1
  set y : ℝ := x - N
  have hy0 : y < 0 := by
    have := Int.lt_floor_add_one x; simp only [y, N]; push_cast; linarith
  have hy1 : -1 ≤ y := by
    have := Int.floor_le x; simp only [y, N]; push_cast; linarith
  set g : ℤ → ℝ := fun j => 1 / (1 + b * (y - j) ^ 2)
  have hre : (fun n : ℤ => 1 / (1 + b * (x - n) ^ 2)) = fun n => g (n - N) := by
    funext n; simp only [g, y]; push_cast; ring_nf
  have hG := summable_inv_one_add_mul_sq_nat hb
  have hpos : ∀ j, 0 ≤ g j := fun j => by simp only [g]; positivity
  have h1 : ∀ k : ℕ, g k ≤ 1 / (1 + b * (k : ℝ) ^ 2) := fun k => by
    simp only [g, Int.cast_natCast]
    apply inv_one_add_mul_sq_anti hb.le
    have : (k : ℝ) ≤ k - y := by linarith
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h2 : ∀ k : ℕ, g (-(k + 1)) ≤ 1 / (1 + b * (k : ℝ) ^ 2) := fun k => by
    simp only [g]; push_cast
    apply inv_one_add_mul_sq_anti hb.le
    have : (k : ℝ) ≤ y + (k + 1) := by linarith
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hs1 : Summable (fun k : ℕ => g k) := hG.of_nonneg_of_le (fun k => hpos _) h1
  have hs2 : Summable (fun k : ℕ => g (-(k + 1))) := hG.of_nonneg_of_le (fun k => hpos _) h2
  have hS : Summable g := Summable.of_nat_of_neg_add_one hs1 hs2
  have hsum : ∑' j, g j ≤ 2 + π / Real.sqrt b := by
    rw [tsum_of_nat_of_neg_add_one hs1 hs2]
    have e1 := Summable.tsum_le_tsum h1 hs1 hG
    have e2 := Summable.tsum_le_tsum h2 hs2 hG
    have e3 := tsum_inv_one_add_mul_sq_nat_le hb
    have : π / Real.sqrt b = 2 * (π / (2 * Real.sqrt b)) := by
      have := Real.sqrt_pos.mpr hb; field_simp
    linarith
  have heq : (fun n : ℤ => g (n - N)) = g ∘ (Equiv.subRight N) := rfl
  rw [hre, heq]
  refine ⟨(Equiv.summable_iff _).mpr hS, ?_⟩
  rw [show tsum (g ∘ ⇑(Equiv.subRight N)) = ∑' j, g j from Equiv.tsum_eq (Equiv.subRight N) g]
  exact hsum

/-! ### Scalar (4.14): Gaussian decay in `d_{A_ℓ}`, uniformly in `ℓ` -/

/-- `ερ²/(4t) + t/ε ≥ ρ`: Gaussian to exponential. -/
theorem exp_neg_eps_sq_le {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) (ρ : ℝ) :
    Real.exp (-(ε * ρ ^ 2) / (4 * t)) ≤ Real.exp (t / ε) * Real.exp (-ρ) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have h : ρ ≤ ε * ρ ^ 2 / (4 * t) + t / ε := by
    have e : ε * ρ ^ 2 / (4 * t) + t / ε - ρ = (ε * ρ - 2 * t) ^ 2 / (4 * t * ε) := by
      field_simp; ring
    have : 0 ≤ (ε * ρ - 2 * t) ^ 2 / (4 * t * ε) := by positivity
    linarith
  have e2 : -(ε * ρ ^ 2) / (4 * t) = -(ε * ρ ^ 2 / (4 * t)) := by ring
  rw [e2]; linarith

/-- `D/2 - εD²/(4t) ≤ t/(4ε)`. -/
theorem half_sub_le {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) (D : ℝ) :
    D / 2 - ε * D ^ 2 / (4 * t) ≤ t / (4 * ε) := by
  have e : t / (4 * ε) - (D / 2 - ε * D ^ 2 / (4 * t)) = (ε * D - t) ^ 2 / (4 * t * ε) := by
    field_simp; ring
  have : 0 ≤ (ε * D - t) ^ 2 / (4 * t * ε) := by positivity
  linarith

/-- The `ℓ`-independent constant in the off-diagonal bound. -/
def offGaussConst (t ε κ : ℝ) : ℝ :=
  Real.exp (-t / 4) / (4 * π * t) * Real.exp (t / ε) *
    (2 + π * Real.sqrt 2 * Real.exp (t / (4 * ε)) / κ)

theorem offGaussConst_nonneg {t ε κ : ℝ} (ht : 0 < t) (hκ : 0 < κ) : 0 ≤ offGaussConst t ε κ := by
  unfold offGaussConst; positivity

/-- Termwise bound for the periodization in Fermi coordinates. -/
theorem hypTerm_point_le {ℓ t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (r θ s φ : ℝ) (n : ℤ) :
    hypTerm ℓ t (point ℓ r θ) (point ℓ s φ) n ≤
      Real.exp (-t / 4) / (4 * π * t) * Real.exp (t / ε) *
        Real.exp (-(1 - ε) * cylDist ℓ r θ s φ ^ 2 / (4 * t)) *
          (1 / (1 + warp ℓ r * warp ℓ s / 2 * (θ - φ - n) ^ 2)) := by
  set ρ := dist (point ℓ r θ) (dil ℓ n (point ℓ s φ))
  set D := cylDist ℓ r θ s φ
  have hD0 : 0 ≤ D := cylDist_nonneg ℓ r θ s φ
  have hDρ : D ≤ ρ := cylDist_le ℓ r θ s φ n
  have h4t : 0 < 4 * t := by positivity
  unfold hypTerm
  refine (heatKernel_le ht ρ).trans ?_
  have hsplit : Real.exp (-ρ ^ 2 / (4 * t)) ≤
      Real.exp (-(1 - ε) * D ^ 2 / (4 * t)) * Real.exp (-(ε * ρ ^ 2) / (4 * t)) := by
    rw [← Real.exp_add, Real.exp_le_exp, ← add_div]
    apply div_le_div_of_nonneg_right _ h4t.le
    have : D ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hD0 hDρ 2
    nlinarith
  have hexp := exp_neg_eps_sq_le ht hε ρ
  have hcosh : Real.exp (-ρ) ≤ 1 / (1 + warp ℓ r * warp ℓ s / 2 * (θ - φ - n) ^ 2) := by
    have h1 : 1 + warp ℓ r * warp ℓ s / 2 * (θ - φ - n) ^ 2 ≤ Real.cosh ρ := by
      have := one_add_warp_mul_le_cosh_dist ℓ r θ s (φ + n)
      simp only [ρ, dist_dil_point]
      calc 1 + warp ℓ r * warp ℓ s / 2 * (θ - φ - n) ^ 2
          = 1 + warp ℓ r * warp ℓ s * (θ - (φ + n)) ^ 2 / 2 := by ring
        _ ≤ _ := this
    have h2 : Real.exp (-ρ) ≤ 1 / Real.cosh ρ := exp_neg_le_inv_cosh dist_nonneg
    refine h2.trans (one_div_le_one_div_of_le ?_ h1)
    have hww : 0 ≤ warp ℓ r * warp ℓ s := by
      unfold warp
      have := Real.cosh_pos r; have := Real.cosh_pos s
      nlinarith [sq_nonneg ℓ, mul_pos (Real.cosh_pos r) (Real.cosh_pos s)]
    have : 0 ≤ warp ℓ r * warp ℓ s / 2 * (θ - φ - n) ^ 2 := by positivity
    linarith
  have hpos1 := Real.exp_pos (-t / 4)
  have hpos2 : 0 < 4 * π * t := by positivity
  rw [div_le_iff₀ hpos2]
  calc Real.exp (-t / 4) * Real.exp (-ρ ^ 2 / (4 * t))
      ≤ Real.exp (-t / 4) * (Real.exp (-(1 - ε) * D ^ 2 / (4 * t)) *
          (Real.exp (t / ε) * (1 / (1 + warp ℓ r * warp ℓ s / 2 * (θ - φ - n) ^ 2)))) := by
        gcongr
        refine hsplit.trans ?_
        gcongr
        exact hexp.trans (mul_le_mul_of_nonneg_left hcosh (Real.exp_pos _).le)
    _ = _ := by field_simp

/-- **Scalar (4.14), uniform in `ℓ`.** If the first point lies where the collar circle has length
at least `κ` (`κ ≤ ℓ cosh r`; this contains every compact subset of the cusp `𝒞₀` for small `ℓ`),
then for all `ε ∈ (0, 1/2]`, all `t > 0` and every second point,
`K_ℓ(t, x, y) ≤ C(t, ε, κ) · exp(-(1 - 2ε) d_{A_ℓ}(x, y)² / (4t))`, with `C` independent of `ℓ`. -/
theorem hypKernel_point_le_gaussian {ℓ t ε κ : ℝ} (hℓ : 0 < ℓ) (ht : 0 < t) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hκ : 0 < κ) {r : ℝ} (hr : κ ≤ warp ℓ r) (θ s φ : ℝ) :
    hypKernel ℓ t (point ℓ r θ) (point ℓ s φ) ≤
      offGaussConst t ε κ * Real.exp (-(1 - 2 * ε) * cylDist ℓ r θ s φ ^ 2 / (4 * t)) := by
  set D := cylDist ℓ r θ s φ
  have hD0 : 0 ≤ D := cylDist_nonneg ℓ r θ s φ
  have hwr : 0 < warp ℓ r := hκ.trans_le hr
  have hws : 0 < warp ℓ s := Degeneration.Cylinder.warp_pos hℓ s
  set b := warp ℓ r * warp ℓ s / 2
  have hb : 0 < b := by positivity
  obtain ⟨hsum, hle⟩ := summable_inv_one_add_mul_sq hb (θ - φ)
  set K0 := Real.exp (-t / 4) / (4 * π * t) * Real.exp (t / ε) *
    Real.exp (-(1 - ε) * D ^ 2 / (4 * t))
  have hK0 : 0 ≤ K0 := by positivity
  have hterm := fun n : ℤ => hypTerm_point_le (ℓ := ℓ) ht hε hε1 r θ s φ n
  have hmaj : Summable (fun n : ℤ => K0 * (1 / (1 + b * (θ - φ - n) ^ 2))) := hsum.mul_left K0
  have h1 : hypKernel ℓ t (point ℓ r θ) (point ℓ s φ) ≤ K0 * (2 + π / Real.sqrt b) := by
    unfold hypKernel
    calc ∑' n, hypTerm ℓ t (point ℓ r θ) (point ℓ s φ) n
        ≤ ∑' n : ℤ, K0 * (1 / (1 + b * (θ - φ - n) ^ 2)) :=
          Summable.tsum_le_tsum hterm (summable_hypTerm hℓ ht _ _) hmaj
      _ = K0 * ∑' n : ℤ, 1 / (1 + b * (θ - φ - n) ^ 2) := tsum_mul_left
      _ ≤ K0 * (2 + π / Real.sqrt b) := mul_le_mul_of_nonneg_left hle hK0
  -- `√b ≥ κ e^{-D/2} / √2`
  have hsb : π / Real.sqrt b ≤ π * Real.sqrt 2 * Real.exp (D / 2) / κ := by
    have hw := warp_mul_exp_neg_le hℓ.le r θ s φ
    have hbb : κ ^ 2 * Real.exp (-D) / 2 ≤ b := by
      have : κ * Real.exp (-D) ≤ warp ℓ s :=
        (mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le).trans hw
      have := mul_le_mul hr this (by positivity) hwr.le
      simp only [b]; nlinarith
    have hsq : Real.sqrt (κ ^ 2 * Real.exp (-D) / 2) ≤ Real.sqrt b := Real.sqrt_le_sqrt hbb
    have he : Real.sqrt (κ ^ 2 * Real.exp (-D) / 2) = κ / (Real.sqrt 2 * Real.exp (D / 2)) := by
      rw [Real.sqrt_div' _ (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_mul' _ (Real.exp_pos _).le,
        Real.sqrt_sq hκ.le]
      have : Real.sqrt (Real.exp (-D)) = (Real.exp (D / 2))⁻¹ := by
        rw [← Real.exp_neg, show -D = 2 * (-(D / 2)) by ring, Real.exp_mul, Real.sqrt_eq_iff_mul_self_eq]
        · rw [← Real.exp_mul, ← Real.exp_add]; ring_nf
        · positivity
        · positivity
      rw [this]; field_simp
    rw [he] at hsq
    have hpos : 0 < κ / (Real.sqrt 2 * Real.exp (D / 2)) := by positivity
    calc π / Real.sqrt b ≤ π / (κ / (Real.sqrt 2 * Real.exp (D / 2))) :=
          div_le_div_of_nonneg_left Real.pi_pos.le hpos hsq
      _ = π * Real.sqrt 2 * Real.exp (D / 2) / κ := by field_simp
  have hD2 : Real.exp (D / 2) * Real.exp (-(1 - ε) * D ^ 2 / (4 * t)) ≤
      Real.exp (t / (4 * ε)) * Real.exp (-(1 - 2 * ε) * D ^ 2 / (4 * t)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have := half_sub_le ht hε D
    have e1 : -(1 - ε) * D ^ 2 / (4 * t) = -(1 - 2 * ε) * D ^ 2 / (4 * t) - ε * D ^ 2 / (4 * t) := by
      ring
    rw [e1]; linarith
  have hD3 : Real.exp (-(1 - ε) * D ^ 2 / (4 * t)) ≤ Real.exp (-(1 - 2 * ε) * D ^ 2 / (4 * t)) := by
    rw [Real.exp_le_exp]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [sq_nonneg D]
  refine h1.trans ?_
  have hA : 0 ≤ Real.exp (-t / 4) / (4 * π * t) * Real.exp (t / ε) := by positivity
  calc K0 * (2 + π / Real.sqrt b)
      ≤ K0 * (2 + π * Real.sqrt 2 * Real.exp (D / 2) / κ) := by gcongr
    _ = Real.exp (-t / 4) / (4 * π * t) * Real.exp (t / ε) *
          (2 * Real.exp (-(1 - ε) * D ^ 2 / (4 * t)) +
            π * Real.sqrt 2 / κ * (Real.exp (D / 2) * Real.exp (-(1 - ε) * D ^ 2 / (4 * t)))) := by
        simp only [K0]; ring
    _ ≤ Real.exp (-t / 4) / (4 * π * t) * Real.exp (t / ε) *
          (2 * Real.exp (-(1 - 2 * ε) * D ^ 2 / (4 * t)) +
            π * Real.sqrt 2 / κ * (Real.exp (t / (4 * ε)) *
              Real.exp (-(1 - 2 * ε) * D ^ 2 / (4 * t)))) := by
        gcongr
    _ = offGaussConst t ε κ * Real.exp (-(1 - 2 * ε) * D ^ 2 / (4 * t)) := by
        unfold offGaussConst; ring

end ArithCoh.Jorgenson.ModelHeat
