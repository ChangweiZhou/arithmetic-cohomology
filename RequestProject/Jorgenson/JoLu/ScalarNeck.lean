module

public import RequestProject.Jorgenson.JoLu.ScalarLim

/-!
# R3e, 4-mode constant block: the neck residual from form comparison of the DtN maps

The per-member residual `ScalarConstNeckResidual D` compares the λ→0⁺ trace-level Gram
determinants `Δ(0⁺)` of the fibre and of the capped base. This file reduces it to **quadratic
form inequalities between the two DtN maps**, uniform for small `λ`:

* trace level (`B`): `ntd F hλ w = R(λ)⁻¹ w`; `variational_ntd`
  (`2⟪w, φ⟫ − ⟪R φ, φ⟫ ≤ ⟪w, R⁻¹ w⟫`), `inner_ntd_sq_le` (Cauchy–Schwarz for `R⁻¹`);
* link with `ZeroModeData4` (`T = T₀`): `ψ₁ = γ* g`, `ψ₃ = γ* h` (`g = e₁ − e₀`, `h = e₃ − e₂`),
  `Dv (γ* w) = ⟪w, R⁻¹ w⟫`, the limiting quadratic form `qform Y x y = D_{xg+yh}(0⁺)`;
* `det_le_of_qform_le`: Löwner monotonicity of `2×2` determinants;
* **`qform_bounds`**: if `⟪R_f(λ) U φ, U φ⟫ ≤ (1+η) ⟪R_c(λ) φ, φ⟫ + a (⟪g,φ⟫² + ⟪h,φ⟫²) + b(λ)‖φ‖²`
  and `(1−η) ⟪R_c(λ) φ, φ⟫ − b(λ) ‖φ‖² ≤ ⟪R_f(λ) U φ, U φ⟫` for all small `λ`, with `U` an
  isometry acting on `span(g, h)` by a sign `σ` (`σ² = 1`) and `b(λ) → 0`, then
  `Q_c/(1+θ) ≤ Q_f ≤ Q_c/(1−η)`, `θ = η + a (D_g^c(0⁺) + D_h^c(0⁺))`;
* **`abs_Δ0_sub_le_of_cmp`**: `|Δ_f(0⁺) − Δ_c(0⁺)| ≤ neckEps η θ · Δ_c(0⁺)`;
* **`NeckFormCmp`**, **`scalarConstNeckResidual_of_cmp`**: `ScalarConstNeckResidual D` from
  such form comparisons for every member and `m`, with `η_m → 0` and `a_m (D_g^c + D_h^c)(m) → 0`.

Geometrically (matched radii), `R_f(λ) U φ · U φ − R_c(λ) φ · φ = 2π⟪A_ℓ U φ, U φ⟫ − ⟪R_cp φ, φ⟫`
(`ScalarCmpPair.scalar_hX`); on `C⊥` this is small relative to `R_cp ≤ R_c`, on the constants the
neck block contributes `a ≈ 2π/ℓ_m` along `g, h` and `O(λ ℓ)` along the total constants.
-/

@[expose] public noncomputable section

open Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarNeck

open ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.JoLu.ScalarFour
open ArithCoh.Jorgenson.JoLu.ScalarLim
open ArithCoh.Jorgenson.JoLu.ScalarConst ArithCoh.Jorgenson.JoLu.ScalarConst.ClosedFormAux
open ContinuousLinearMap

variable {V B W V' W' : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [CompleteSpace W']

/-! ### Trace level -/

section Trace

variable (F : ClosedForm V B W)

/-- `R(λ)⁻¹ w` (Neumann-to-Dirichlet). -/
def ntd {lam : ℝ} (hlam : 0 < lam) (w : B) : B := (F.toFormData lam hlam).dtnInv w

theorem R_ntd {lam : ℝ} (hlam : 0 < lam) (w : B) : F.R lam (ntd F hlam w) = w :=
  F.R_dtnInv hlam w

theorem inner_R_comm {lam : ℝ} (hlam : 0 < lam) (φ ψ : B) :
    ⟪F.R lam φ, ψ⟫ = ⟪F.R lam ψ, φ⟫ := by
  rw [F.inner_R hlam, F.inner_R hlam, F.qt_apply, F.qt_apply, F.symm, real_inner_comm]

theorem inner_R_nonneg {lam : ℝ} (hlam : 0 < lam) (φ : B) : 0 ≤ ⟪F.R lam φ, φ⟫ := by
  rw [F.inner_R hlam, F.qt_apply, real_inner_self_eq_norm_sq]
  have := F.nonneg (F.E lam φ)
  positivity

theorem inner_R_ntd {lam : ℝ} (hlam : 0 < lam) (w : B) :
    ⟪F.R lam (ntd F hlam w), ntd F hlam w⟫ = ⟪w, ntd F hlam w⟫ := by
  rw [R_ntd]

theorem inner_ntd_nonneg {lam : ℝ} (hlam : 0 < lam) (w : B) : 0 ≤ ⟪w, ntd F hlam w⟫ := by
  rw [← inner_R_ntd]; exact inner_R_nonneg F hlam _

/-- **The variational principle** `2⟪w, φ⟫ − ⟪R φ, φ⟫ ≤ ⟪w, R⁻¹ w⟫`. -/
theorem variational_ntd {lam : ℝ} (hlam : 0 < lam) (w φ : B) :
    2 * ⟪w, φ⟫ - ⟪F.R lam φ, φ⟫ ≤ ⟪w, ntd F hlam w⟫ := by
  set ψ := ntd F hlam w
  have hR : F.R lam ψ = w := R_ntd F hlam w
  have h := inner_R_nonneg F hlam (φ - ψ)
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hR,
    inner_R_comm F hlam φ ψ, hR] at h
  have := real_inner_comm φ w
  linarith

/-- **Cauchy–Schwarz for `R⁻¹`**: `⟪g, R⁻¹ w⟫² ≤ ⟪g, R⁻¹ g⟫ ⟪w, R⁻¹ w⟫`. -/
theorem inner_ntd_sq_le {lam : ℝ} (hlam : 0 < lam) (g w : B) :
    ⟪g, ntd F hlam w⟫ ^ 2 ≤ ⟪g, ntd F hlam g⟫ * ⟪w, ntd F hlam w⟫ := by
  set a := ntd F hlam g
  set b := ntd F hlam w
  have hRa : F.R lam a = g := R_ntd F hlam g
  have hRb : F.R lam b = w := R_ntd F hlam w
  have hab : ⟪F.R lam b, a⟫ = ⟪g, b⟫ := by rw [inner_R_comm F hlam, hRa]
  have hq : ∀ t : ℝ, 0 ≤ ⟪w, b⟫ * (t * t) + (-2 * ⟪g, b⟫) * t + ⟪g, a⟫ := by
    intro t
    have h := inner_R_nonneg F hlam (a - t • b)
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
      inner_smul_right, inner_smul_right, inner_smul_left, hRa, hab, hRb] at h
    simp only [RCLike.conj_to_real] at h
    have := real_inner_comm a g
    nlinarith
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  nlinarith

theorem norm_ntd_le {lam : ℝ} (hlam : 0 < lam) (w : B) :
    ‖ntd F hlam w‖ ≤ ‖F.γ‖ * ‖sol F hlam (adjoint F.γ w)‖ := by
  rw [ntd, dtnInv_eq_γ_sol]
  exact F.γ.le_opNorm _

end Trace

/-! ### The link with `ZeroModeData4` -/

/-- `g = e₁ − e₀`. -/
def gvec (e : Fin 4 → B) : B := e 1 - e 0
/-- `h = e₃ − e₂`. -/
def hvec (e : Fin 4 → B) : B := e 3 - e 2
/-- `x g + y h`. -/
def wv (e : Fin 4 → B) (x y : ℝ) : B := x • gvec e + y • hvec e

section Zero

variable {F : ClosedForm V B W} {e : Fin 4 → B} (Y : ZeroModeData4 F e)

/-- The limiting quadratic form `Q(x, y) = D_{x g + y h}(0⁺)`. -/
def qform (x y : ℝ) : ℝ := x ^ 2 * Y.D0v (Y.ψ 1) + 2 * x * y * Y.c0 + y ^ 2 * Y.D0v (Y.ψ 3)

theorem comb_eq (hT : Y.T = T₀) (x y : ℝ) :
    x • Y.ψ 1 + y • Y.ψ 3 = adjoint F.γ (wv e x y) := by
  rw [Y.ψ₁₃_comb, hT]
  congr 1
  simp only [Fin.sum_univ_four, T₀, wv, gvec, hvec]
  simp
  module

theorem ψ₁_eq (hT : Y.T = T₀) : Y.ψ 1 = adjoint F.γ (gvec e) := by
  have h := comb_eq Y hT 1 0
  simpa [wv] using h

theorem ψ₃_eq (hT : Y.T = T₀) : Y.ψ 3 = adjoint F.γ (hvec e) := by
  have h := comb_eq Y hT 0 1
  simpa [wv] using h

theorem reg_comb (x y : ℝ) : Y.Reg (x • Y.ψ 1 + y • Y.ψ 3) :=
  ((Y.reg_ψ 1).smul Y x).add Y ((Y.reg_ψ 3).smul Y y)

theorem Dv_adjoint {lam : ℝ} (hlam : 0 < lam) (w : B) :
    Y.Dv (adjoint F.γ w) lam = ⟪w, ntd F hlam w⟫ := by
  rw [Y.Dv_of_pos _ hlam, adjoint_inner_left, ntd, dtnInv_eq_γ_sol]

theorem ntd_wv_eq {lam : ℝ} (hlam : 0 < lam) (hT : Y.T = T₀) (x y : ℝ) :
    ⟪wv e x y, ntd F hlam (wv e x y)⟫ = Y.Dv (x • Y.ψ 1 + y • Y.ψ 3) lam := by
  rw [comb_eq Y hT, Dv_adjoint]

theorem tendsto_ntd_wv (hT : Y.T = T₀) (x y : ℝ) :
    Tendsto (fun lam => if h : 0 < lam then ⟪wv e x y, ntd F h (wv e x y)⟫ else 0) (𝓝[>] 0)
      (𝓝 (qform Y x y)) := by
  rw [qform, ← Y.D0v_comb]
  refine (Y.tendsto_Dv (reg_comb Y x y)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  rw [dif_pos hlam, ntd_wv_eq Y hlam hT]

theorem ntd_wv_le {lam : ℝ} (hlam : 0 < lam) (hT : Y.T = T₀) (x y : ℝ) :
    ⟪wv e x y, ntd F hlam (wv e x y)⟫ ≤ qform Y x y := by
  rw [ntd_wv_eq Y hlam hT, qform, ← Y.D0v_comb]
  exact le_csSup (Y.bddAbove_Dv (reg_comb Y x y)) (mem_image_of_mem _ (Set.mem_Ioi.2 hlam))

theorem ntd_g_le {lam : ℝ} (hlam : 0 < lam) (hT : Y.T = T₀) :
    ⟪gvec e, ntd F hlam (gvec e)⟫ ≤ Y.D0v (Y.ψ 1) := by
  have h := ntd_wv_le Y hlam hT 1 0
  simpa [wv, qform] using h

theorem ntd_h_le {lam : ℝ} (hlam : 0 < lam) (hT : Y.T = T₀) :
    ⟪hvec e, ntd F hlam (hvec e)⟫ ≤ Y.D0v (Y.ψ 3) := by
  have h := ntd_wv_le Y hlam hT 0 1
  simpa [wv, qform] using h

/-- A uniform bound on `‖R(λ)⁻¹ (x g + y h)‖` (regular sources). -/
def ntdBound (x y : ℝ) : ℝ :=
  ‖F.γ‖ * (‖adjoint F.γ (wv e x y)‖ / Y.cW)

theorem norm_ntd_wv_le {lam : ℝ} (hlam : 0 < lam) (hT : Y.T = T₀) (x y : ℝ) :
    ‖ntd F hlam (wv e x y)‖ ≤ ntdBound Y x y := by
  refine (norm_ntd_le F hlam _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have h := Y.norm_sol_le hlam (reg_comb Y x y)
  rwa [comb_eq Y hT] at h

theorem D0v_ψ₃_pos (he : Orthonormal ℝ e) : 0 < Y.D0v (Y.ψ 3) := by
  have := Y.Q_pos he (x := 0) (y := 1) (Or.inr one_ne_zero)
  simpa using this

end Zero

/-! ### Löwner monotonicity of `2×2` determinants -/

theorem det_le_of_qform_le {a b d a' b' d' : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hab : b ^ 2 ≤ a * d)
    (h : ∀ x y : ℝ, x ^ 2 * a + 2 * x * y * b + y ^ 2 * d ≤
      x ^ 2 * a' + 2 * x * y * b' + y ^ 2 * d') :
    a * d - b ^ 2 ≤ a' * d' - b' ^ 2 := by
  set p := a' - a
  set q := b' - b
  set r := d' - d
  have hp : 0 ≤ p := by have := h 1 0; simp at this; simp only [p]; linarith
  have hr : 0 ≤ r := by have := h 0 1; simp at this; simp only [r]; linarith
  have hq : q ^ 2 ≤ p * r := by
    have hx : ∀ t : ℝ, 0 ≤ p * (t * t) + (2 * q) * t + r := by
      intro t
      have := h t 1
      simp only [p, q, r]
      nlinarith
    have hd := discrim_le_zero hx
    rw [discrim] at hd
    nlinarith
  have hS : 0 ≤ a * r + d * p := by positivity
  have h2 : (2 * b * q) ^ 2 ≤ (a * r + d * p) ^ 2 := by
    have e1 : b ^ 2 * q ^ 2 ≤ (a * d) * (p * r) :=
      mul_le_mul hab hq (sq_nonneg _) (by positivity)
    nlinarith [sq_nonneg (a * r - d * p)]
  have h3 : 2 * b * q ≤ a * r + d * p := by
    by_contra hc
    push_neg at hc
    nlinarith
  have e : a' * d' - b' ^ 2 = (a * d - b ^ 2) + (a * r + d * p - 2 * b * q) + (p * r - q ^ 2) := by
    simp only [p, q, r]; ring
  rw [e]
  linarith

/-! ### The comparison -/

section Cmp

variable {F : ClosedForm V B W} {C : ClosedForm V' B W'} {e : Fin 4 → B}

theorem U_wv_of_fix {U : B ≃ₗᵢ[ℝ] B} (hU : ∀ i, U (e i) = e i) (x y : ℝ) :
    U (wv e x y) = (1 : ℝ) • wv e x y := by
  simp [wv, gvec, hvec, hU]

theorem inner_wv_U {U : B ≃ₗᵢ[ℝ] B} {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hU : ∀ x y, U (wv e x y) = σ • wv e x y) (x y : ℝ) (φ : B) :
    ⟪wv e x y, U φ⟫ = σ * ⟪wv e x y, φ⟫ := by
  have h : wv e x y = σ • U (wv e x y) := by
    rw [hU, smul_smul, ← sq, hσ, one_smul]
  conv_lhs => rw [h]
  rw [real_inner_smul_left, U.inner_map_map]

/-- Fixed-`λ` lower bound: `D_f ≥ D_c/(1+θ) − |b| ‖R_c⁻¹ w‖²`. -/
theorem lower_fixed {lam : ℝ} (hlam : 0 < lam) {U : B ≃ₗᵢ[ℝ] B} {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hU : ∀ x y, U (wv e x y) = σ • wv e x y)
    {η a bl K : ℝ} (hη : 0 ≤ η) (ha : 0 ≤ a) (hK : ⟪gvec e, ntd C hlam (gvec e)⟫ +
      ⟪hvec e, ntd C hlam (hvec e)⟫ ≤ K)
    (hup : ∀ φ, ⟪F.R lam (U φ), U φ⟫ ≤ (1 + η) * ⟪C.R lam φ, φ⟫ +
      a * (⟪gvec e, φ⟫ ^ 2 + ⟪hvec e, φ⟫ ^ 2) + bl * ‖φ‖ ^ 2) (x y : ℝ) :
    ⟪wv e x y, ntd C hlam (wv e x y)⟫ / (1 + (η + a * K)) -
        |bl| * ‖ntd C hlam (wv e x y)‖ ^ 2 ≤ ⟪wv e x y, ntd F hlam (wv e x y)⟫ := by
  set w := wv e x y
  set ψ := ntd C hlam w
  set Dc := ⟪w, ψ⟫
  have hDc : 0 ≤ Dc := inner_ntd_nonneg C hlam w
  have hg0 := inner_ntd_nonneg C hlam (gvec e)
  have hh0 := inner_ntd_nonneg C hlam (hvec e)
  have hK0 : 0 ≤ K := by linarith
  set θ := η + a * K
  have hθ : 0 ≤ θ := by positivity
  set t := 1 / (1 + θ)
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have htθ : t * (1 + θ) = 1 := by simp only [t]; field_simp
  have hX : ⟪gvec e, ψ⟫ ^ 2 + ⟪hvec e, ψ⟫ ^ 2 ≤ K * Dc := by
    have h1 := inner_ntd_sq_le C hlam (gvec e) w
    have h2 := inner_ntd_sq_le C hlam (hvec e) w
    nlinarith
  have hvar := variational_ntd F hlam w (U ((σ * t) • ψ))
  rw [inner_wv_U hσ hU, inner_smul_right] at hvar
  have hσt : σ * ((σ * t) * ⟪w, ψ⟫) = t * Dc := by linear_combination (t * Dc) * hσ
  rw [hσt] at hvar
  have hu := hup ((σ * t) • ψ)
  have hRt : ⟪C.R lam ((σ * t) • ψ), (σ * t) • ψ⟫ = t * (t * Dc) := by
    rw [map_smul, inner_smul_left, inner_smul_right, inner_R_ntd]
    simp only [RCLike.conj_to_real]
    linear_combination (t * t * Dc) * hσ
  have hgt : ⟪gvec e, (σ * t) • ψ⟫ ^ 2 = (t * ⟪gvec e, ψ⟫) ^ 2 := by
    rw [inner_smul_right]; linear_combination (t * ⟪gvec e, ψ⟫) ^ 2 * hσ
  have hht : ⟪hvec e, (σ * t) • ψ⟫ ^ 2 = (t * ⟪hvec e, ψ⟫) ^ 2 := by
    rw [inner_smul_right]; linear_combination (t * ⟪hvec e, ψ⟫) ^ 2 * hσ
  have hnt : ‖(σ * t) • ψ‖ ^ 2 = t ^ 2 * ‖ψ‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    linear_combination (t ^ 2 * ‖ψ‖ ^ 2) * hσ
  rw [hRt, hgt, hht, hnt] at hu
  have hb : -(|bl| * ‖ψ‖ ^ 2) ≤ -(t ^ 2 * (bl * ‖ψ‖ ^ 2)) := by
    have : t ^ 2 * (bl * ‖ψ‖ ^ 2) ≤ |bl| * ‖ψ‖ ^ 2 := by
      have e1 : bl * ‖ψ‖ ^ 2 ≤ |bl| * ‖ψ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      have e2 : t ^ 2 ≤ 1 := by nlinarith
      have e3 : 0 ≤ |bl| * ‖ψ‖ ^ 2 := by positivity
      calc t ^ 2 * (bl * ‖ψ‖ ^ 2) ≤ t ^ 2 * (|bl| * ‖ψ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left e1 (sq_nonneg _)
        _ ≤ 1 * (|bl| * ‖ψ‖ ^ 2) := mul_le_mul_of_nonneg_right e2 e3
        _ = _ := one_mul _
    linarith
  have hmain : t * Dc - t ^ 2 * (bl * ‖ψ‖ ^ 2) ≤ ⟪w, ntd F hlam w⟫ := by
    have e1 : a * ((t * ⟪gvec e, ψ⟫) ^ 2 + (t * ⟪hvec e, ψ⟫) ^ 2) ≤ t ^ 2 * (a * K * Dc) := by
      have := mul_le_mul_of_nonneg_left hX ha
      have hre : a * ((t * ⟪gvec e, ψ⟫) ^ 2 + (t * ⟪hvec e, ψ⟫) ^ 2) =
          t ^ 2 * (a * (⟪gvec e, ψ⟫ ^ 2 + ⟪hvec e, ψ⟫ ^ 2)) := by ring
      rw [hre]
      have : t ^ 2 * (a * (⟪gvec e, ψ⟫ ^ 2 + ⟪hvec e, ψ⟫ ^ 2)) ≤ t ^ 2 * (a * (K * Dc)) :=
        mul_le_mul_of_nonneg_left this (sq_nonneg _)
      linarith [show a * (K * Dc) = a * K * Dc by ring]
    have e2 : t ^ 2 * ((1 + θ) * Dc) = t * Dc := by
      rw [show t ^ 2 * ((1 + θ) * Dc) = (t * (1 + θ)) * (t * Dc) by ring, htθ, one_mul]
    have e3 : (1 + η) * (t * (t * Dc)) + t ^ 2 * (a * K * Dc) = t ^ 2 * ((1 + θ) * Dc) := by
      simp only [θ]; ring
    linarith
  have hdiv : Dc / (1 + (η + a * K)) = t * Dc := by simp only [t, θ]; field_simp
  rw [hdiv]
  linarith

/-- Fixed-`λ` upper bound: `D_f ≤ D_c/(1−η) + |b| ‖R_f⁻¹ w‖²`. -/
theorem upper_fixed {lam : ℝ} (hlam : 0 < lam) {U : B ≃ₗᵢ[ℝ] B} {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hU : ∀ x y, U (wv e x y) = σ • wv e x y)
    {η bl : ℝ} (hη1 : η < 1)
    (hlo : ∀ φ, (1 - η) * ⟪C.R lam φ, φ⟫ - bl * ‖φ‖ ^ 2 ≤ ⟪F.R lam (U φ), U φ⟫) (x y : ℝ) :
    ⟪wv e x y, ntd F hlam (wv e x y)⟫ ≤ ⟪wv e x y, ntd C hlam (wv e x y)⟫ / (1 - η) +
        |bl| * ‖ntd F hlam (wv e x y)‖ ^ 2 := by
  set w := wv e x y
  set ψ := ntd F hlam w
  set Df := ⟪w, ψ⟫
  set s := 1 - η
  have hs : 0 < s := by simp only [s]; linarith
  set φ := U.symm ψ
  have hUφ : U φ = ψ := U.apply_symm_apply ψ
  have hnφ : ‖φ‖ = ‖ψ‖ := U.symm.norm_map ψ
  have hl := hlo φ
  rw [hUφ, inner_R_ntd, hnφ] at hl
  have hwφ : ⟪w, φ⟫ = σ * Df := by
    have h := inner_wv_U hσ hU x y φ
    rw [hUφ] at h
    change Df = σ * ⟪w, φ⟫ at h
    rw [h]; linear_combination (-⟪w, φ⟫) * hσ
  have hvar := variational_ntd C hlam w ((σ * s) • φ)
  rw [inner_smul_right, map_smul, inner_smul_left, inner_smul_right, hwφ] at hvar
  simp only [RCLike.conj_to_real] at hvar
  have e1 : σ * s * (σ * Df) = s * Df := by linear_combination (s * Df) * hσ
  have e2 : σ * s * (σ * s * ⟪C.R lam φ, φ⟫) = s * (s * ⟪C.R lam φ, φ⟫) := by
    linear_combination (s * s * ⟪C.R lam φ, φ⟫) * hσ
  rw [e1, e2] at hvar
  have h1 : s * Df ≤ ⟪w, ntd C hlam w⟫ + s * (bl * ‖ψ‖ ^ 2) := by nlinarith
  have h2 : s * (bl * ‖ψ‖ ^ 2) ≤ s * (|bl| * ‖ψ‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)) hs.le
  rw [div_add' _ _ _ hs.ne', le_div_iff₀ hs]
  linarith

variable (YF : ZeroModeData4 F e) (YC : ZeroModeData4 C e)

/-- `θ = η + a (D_g^c(0⁺) + D_h^c(0⁺))`. -/
def neckTheta (η a : ℝ) : ℝ := η + a * (YC.D0v (YC.ψ 1) + YC.D0v (YC.ψ 3))

/-- **The limiting quadratic forms are comparable.** -/
theorem qform_bounds (hTF : YF.T = T₀) (hTC : YC.T = T₀) {U : B ≃ₗᵢ[ℝ] B}
    {σ : ℝ} (hσ : σ ^ 2 = 1) (hU : ∀ x y, U (wv e x y) = σ • wv e x y) {η a : ℝ} (hη : 0 ≤ η)
    (hη1 : η < 1) (ha : 0 ≤ a) {b : ℝ → ℝ}
    (hb : Tendsto b (𝓝[>] 0) (𝓝 0))
    (hup : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ φ, ⟪F.R lam (U φ), U φ⟫ ≤ (1 + η) * ⟪C.R lam φ, φ⟫ +
      a * (⟪gvec e, φ⟫ ^ 2 + ⟪hvec e, φ⟫ ^ 2) + b lam * ‖φ‖ ^ 2)
    (hlo : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ φ,
      (1 - η) * ⟪C.R lam φ, φ⟫ - b lam * ‖φ‖ ^ 2 ≤ ⟪F.R lam (U φ), U φ⟫) (x y : ℝ) :
    qform YC x y / (1 + neckTheta YC η a) ≤ qform YF x y ∧
      qform YF x y ≤ qform YC x y / (1 - η) := by
  have hF := tendsto_ntd_wv YF hTF x y
  have hC := tendsto_ntd_wv YC hTC x y
  have hb0 : Tendsto (fun lam => |b lam|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hb.abs
  constructor
  · have hl : Tendsto (fun lam => (if h : 0 < lam then ⟪wv e x y, ntd C h (wv e x y)⟫ else 0) /
        (1 + neckTheta YC η a) - |b lam| * ntdBound YC x y ^ 2) (𝓝[>] 0)
        (𝓝 (qform YC x y / (1 + neckTheta YC η a) - 0 * ntdBound YC x y ^ 2)) :=
      (hC.div_const _).sub (hb0.mul_const _)
    rw [zero_mul, sub_zero] at hl
    refine le_of_tendsto_of_tendsto hl hF ?_
    filter_upwards [hup, self_mem_nhdsWithin] with lam hu (hlam : 0 < lam)
    rw [dif_pos hlam, dif_pos hlam]
    have hK := add_le_add (ntd_g_le YC hlam hTC) (ntd_h_le YC hlam hTC)
    have h := lower_fixed hlam hσ hU hη ha hK hu x y
    have hn := norm_ntd_wv_le YC hlam hTC x y
    have hn2 : ‖ntd C hlam (wv e x y)‖ ^ 2 ≤ ntdBound YC x y ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn 2
    have := mul_le_mul_of_nonneg_left hn2 (abs_nonneg (b lam))
    unfold neckTheta
    linarith
  · have hr : Tendsto (fun lam => (if h : 0 < lam then ⟪wv e x y, ntd C h (wv e x y)⟫ else 0) /
        (1 - η) + |b lam| * ntdBound YF x y ^ 2) (𝓝[>] 0)
        (𝓝 (qform YC x y / (1 - η) + 0 * ntdBound YF x y ^ 2)) :=
      (hC.div_const _).add (hb0.mul_const _)
    rw [zero_mul, add_zero] at hr
    refine le_of_tendsto_of_tendsto hF hr ?_
    filter_upwards [hlo, self_mem_nhdsWithin] with lam hl (hlam : 0 < lam)
    rw [dif_pos hlam, dif_pos hlam]
    have h := upper_fixed hlam hσ hU hη1 hl x y
    have hn := norm_ntd_wv_le YF hlam hTF x y
    have hn2 : ‖ntd F hlam (wv e x y)‖ ^ 2 ≤ ntdBound YF x y ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn 2
    have := mul_le_mul_of_nonneg_left hn2 (abs_nonneg (b lam))
    linarith

theorem Δ0_eq_qform : YF.Δ0 = YF.D0v (YF.ψ 1) * YF.D0v (YF.ψ 3) - YF.c0 ^ 2 := rfl

/-- **`Δ(0⁺)` comparison**: `Δ_c/(1+θ)² ≤ Δ_f ≤ Δ_c/(1−η)²`. -/
theorem Δ0_bounds (he : Orthonormal ℝ e) (hTF : YF.T = T₀) (hTC : YC.T = T₀)
    {U : B ≃ₗᵢ[ℝ] B} {σ : ℝ} (hσ : σ ^ 2 = 1) (hU : ∀ x y, U (wv e x y) = σ • wv e x y)
    {η a : ℝ} (hη : 0 ≤ η) (hη1 : η < 1)
    (ha : 0 ≤ a) {b : ℝ → ℝ} (hb : Tendsto b (𝓝[>] 0) (𝓝 0))
    (hup : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ φ, ⟪F.R lam (U φ), U φ⟫ ≤ (1 + η) * ⟪C.R lam φ, φ⟫ +
      a * (⟪gvec e, φ⟫ ^ 2 + ⟪hvec e, φ⟫ ^ 2) + b lam * ‖φ‖ ^ 2)
    (hlo : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ φ,
      (1 - η) * ⟪C.R lam φ, φ⟫ - b lam * ‖φ‖ ^ 2 ≤ ⟪F.R lam (U φ), U φ⟫) :
    YC.Δ0 / (1 + neckTheta YC η a) ^ 2 ≤ YF.Δ0 ∧ YF.Δ0 ≤ YC.Δ0 / (1 - η) ^ 2 := by
  have hB := qform_bounds YF YC hTF hTC hσ hU hη hη1 ha hb hup hlo
  have hgC := YC.D0v_ψ₁_pos he
  have hhC := D0v_ψ₃_pos YC he
  have hgF := YF.D0v_ψ₁_pos he
  have hhF := D0v_ψ₃_pos YF he
  have hΔC := YC.Δ0_pos he
  have hΔF := YF.Δ0_pos he
  have hθ : 0 ≤ neckTheta YC η a := by unfold neckTheta; positivity
  set k := 1 + neckTheta YC η a
  have hk : 0 < k := by simp only [k]; linarith
  set s := 1 - η
  have hs : 0 < s := by simp only [s]; linarith
  constructor
  · have h := det_le_of_qform_le (a := YC.D0v (YC.ψ 1) / k) (b := YC.c0 / k)
      (d := YC.D0v (YC.ψ 3) / k) (a' := YF.D0v (YF.ψ 1)) (b' := YF.c0) (d' := YF.D0v (YF.ψ 3))
      (by positivity) (by positivity) (by
        rw [div_pow, div_mul_div_comm, ← sq]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        rw [ZeroModeData4.Δ0] at hΔC; linarith)
      (fun x y => by
        have := (hB x y).1
        unfold qform at this
        calc x ^ 2 * (YC.D0v (YC.ψ 1) / k) + 2 * x * y * (YC.c0 / k) +
              y ^ 2 * (YC.D0v (YC.ψ 3) / k) =
            (x ^ 2 * YC.D0v (YC.ψ 1) + 2 * x * y * YC.c0 + y ^ 2 * YC.D0v (YC.ψ 3)) / k := by
              field_simp
          _ ≤ _ := this)
    have e1 : YC.D0v (YC.ψ 1) / k * (YC.D0v (YC.ψ 3) / k) - (YC.c0 / k) ^ 2 = YC.Δ0 / k ^ 2 := by
      rw [ZeroModeData4.Δ0]; field_simp
    rw [e1] at h
    exact h
  · have h := det_le_of_qform_le (a := YF.D0v (YF.ψ 1)) (b := YF.c0) (d := YF.D0v (YF.ψ 3))
      (a' := YC.D0v (YC.ψ 1) / s) (b' := YC.c0 / s) (d' := YC.D0v (YC.ψ 3) / s)
      hgF.le hhF.le (by rw [ZeroModeData4.Δ0] at hΔF; linarith)
      (fun x y => by
        have := (hB x y).2
        unfold qform at this
        calc _ ≤ _ := this
          _ = x ^ 2 * (YC.D0v (YC.ψ 1) / s) + 2 * x * y * (YC.c0 / s) +
              y ^ 2 * (YC.D0v (YC.ψ 3) / s) := by field_simp)
    have e1 : YC.D0v (YC.ψ 1) / s * (YC.D0v (YC.ψ 3) / s) - (YC.c0 / s) ^ 2 = YC.Δ0 / s ^ 2 := by
      rw [ZeroModeData4.Δ0]; field_simp
    rw [e1] at h
    exact h

end Cmp

/-! ### The relative error -/

/-- `ε(η, θ) = max ((1−η)⁻² − 1) (1 − (1+θ)⁻²)`. -/
def neckEps (η θ : ℝ) : ℝ := max (1 / (1 - η) ^ 2 - 1) (1 - 1 / (1 + θ) ^ 2)

theorem abs_sub_le_neckEps {x y η θ : ℝ} (hy : 0 < y) (h₁ : y / (1 + θ) ^ 2 ≤ x)
    (h₂ : x ≤ y / (1 - η) ^ 2) : |x - y| ≤ neckEps η θ * y := by
  rw [abs_le]
  constructor
  · have : (1 - 1 / (1 + θ) ^ 2) * y ≤ neckEps η θ * y :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hy.le
    have e : (1 - 1 / (1 + θ) ^ 2) * y = y - y / (1 + θ) ^ 2 := by ring
    linarith
  · have : (1 / (1 - η) ^ 2 - 1) * y ≤ neckEps η θ * y :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hy.le
    have e : (1 / (1 - η) ^ 2 - 1) * y = y / (1 - η) ^ 2 - y := by ring
    linarith

theorem tendsto_neckEps {η θ : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (hθ : Tendsto θ atTop (𝓝 0)) : Tendsto (fun m => neckEps (η m) (θ m)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun m => 1 / (1 - η m) ^ 2 - 1) atTop (𝓝 (1 / (1 - 0) ^ 2 - 1)) :=
    ((tendsto_const_nhds.div (((tendsto_const_nhds.sub hη).pow 2)) (by norm_num)).sub
      tendsto_const_nhds)
  have h2 : Tendsto (fun m => 1 - 1 / (1 + θ m) ^ 2) atTop (𝓝 (1 - 1 / (1 + 0) ^ 2)) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.div ((tendsto_const_nhds.add hθ).pow 2)
      (by norm_num)))
  have := h1.max h2
  simpa [neckEps] using this

section Cmp2

variable {F : ClosedForm V B W} {C : ClosedForm V' B W'} {e : Fin 4 → B}

/-- **The neck form comparison** of a fibre form `F` against a capped form `C` at the frame
`e`, with constants `η` (relative, all modes) and `a` (the neck conductance along `g, h`). -/
structure NeckFormCmp (F : ClosedForm V B W) (C : ClosedForm V' B W') (e : Fin 4 → B)
    (η a : ℝ) where
  U : B ≃ₗᵢ[ℝ] B
  σ : ℝ
  hσ : σ ^ 2 = 1
  hU : ∀ x y, U (wv e x y) = σ • wv e x y
  b : ℝ → ℝ
  hb : Tendsto b (𝓝[>] 0) (𝓝 0)
  hup : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ φ, ⟪F.R lam (U φ), U φ⟫ ≤ (1 + η) * ⟪C.R lam φ, φ⟫ +
    a * (⟪gvec e, φ⟫ ^ 2 + ⟪hvec e, φ⟫ ^ 2) + b lam * ‖φ‖ ^ 2
  hlo : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ∀ φ,
    (1 - η) * ⟪C.R lam φ, φ⟫ - b lam * ‖φ‖ ^ 2 ≤ ⟪F.R lam (U φ), U φ⟫

/-- **`|Δ_f(0⁺) − Δ_c(0⁺)| ≤ ε Δ_c(0⁺)`** from a neck form comparison. -/
theorem abs_Δ0_sub_le_of_cmp (YF : ZeroModeData4 F e) (YC : ZeroModeData4 C e)
    (he : Orthonormal ℝ e) (hTF : YF.T = T₀) (hTC : YC.T = T₀) {η a : ℝ} (hη : 0 ≤ η)
    (hη1 : η < 1) (ha : 0 ≤ a) (Z : NeckFormCmp F C e η a) :
    |YF.Δ0 - YC.Δ0| ≤ neckEps η (neckTheta YC η a) * YC.Δ0 := by
  obtain ⟨h1, h2⟩ := Δ0_bounds YF YC he hTF hTC Z.hσ Z.hU hη hη1 ha Z.hb Z.hup Z.hlo
  exact abs_sub_le_neckEps (YC.Δ0_pos he) h1 h2

end Cmp2

/-! ### The pair -/

section Pair

open ArithCoh.Jorgenson.JoLu.ScalarZero ArithCoh.Jorgenson.JoLu.ScalarAssembly
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.GeometricPair
open scoped ContDiff Manifold

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  {ι₁ ι₀ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₀] [DecidableEq ι₀]
  {p : GeometricOneNodePair X₁ X₀ ι₁ ι₀}
  (D : ScalarCutData p) [ConnectedSpace X₁] [ConnectedSpace X₀]

/-- **`ScalarConstNeckResidual D` from neck form comparisons**: for both members and every `m`,
a `NeckFormCmp` of the fibre form against the capped form at the four real constants with
constants `η m ∈ [0, 1)`, `a m ≥ 0`, where `η m → 0` and `a m (D_g^c(0⁺) + D_h^c(0⁺))(m) → 0`. -/
theorem scalarConstNeckResidual_of_cmp {η a₁ a₀ : ℕ → ℝ} (hη0 : ∀ m, 0 ≤ η m)
    (hη1 : ∀ m, η m < 1) (ha₁ : ∀ m, 0 ≤ a₁ m) (ha₀ : ∀ m, 0 ≤ a₀ m)
    (hη : Tendsto η atTop (𝓝 0))
    (hθ₁ : Tendsto (fun m => a₁ m * (((scalarConstZeroModes4 D).Y₁' m).D0v
      (((scalarConstZeroModes4 D).Y₁' m).ψ 1) + ((scalarConstZeroModes4 D).Y₁' m).D0v
      (((scalarConstZeroModes4 D).Y₁' m).ψ 3))) atTop (𝓝 0))
    (hθ₀ : Tendsto (fun m => a₀ m * (((scalarConstZeroModes4 D).Y₀' m).D0v
      (((scalarConstZeroModes4 D).Y₀' m).ψ 1) + ((scalarConstZeroModes4 D).Y₀' m).D0v
      (((scalarConstZeroModes4 D).Y₀' m).ψ 3))) atTop (𝓝 0))
    (Z₁ : ∀ m, NeckFormCmp (D.F₁ m) (D.C₁ m) constVec4 (η m) (a₁ m))
    (Z₀ : ∀ m, NeckFormCmp (D.F₀ m) (D.C₀ m) constVec4 (η m) (a₀ m)) :
    ScalarConstNeckResidual D where
  h₁ := by
    refine tendsto_log_sub_log_of_rel (fun m => ((scalarConstZeroModes4 D).Y₁ m).Δ0_pos
      orthonormal_constVec4) (fun m => ((scalarConstZeroModes4 D).Y₁' m).Δ0_pos
      orthonormal_constVec4) (tendsto_neckEps (θ := fun m => neckTheta ((scalarConstZeroModes4 D).Y₁' m) (η m) (a₁ m))
        hη (by simpa [neckTheta] using hη.add hθ₁)) fun m => ?_
    exact abs_Δ0_sub_le_of_cmp _ _ orthonormal_constVec4 (T_Y₁ D m) (T_Y₁' D m) (hη0 m)
      (hη1 m) (ha₁ m) (Z₁ m)
  h₀ := by
    refine tendsto_log_sub_log_of_rel (fun m => ((scalarConstZeroModes4 D).Y₀ m).Δ0_pos
      orthonormal_constVec4) (fun m => ((scalarConstZeroModes4 D).Y₀' m).Δ0_pos
      orthonormal_constVec4) (tendsto_neckEps (θ := fun m => neckTheta ((scalarConstZeroModes4 D).Y₀' m) (η m) (a₀ m))
        hη (by simpa [neckTheta] using hη.add hθ₀)) fun m => ?_
    exact abs_Δ0_sub_le_of_cmp _ _ orthonormal_constVec4 (T_Y₀ D m) (T_Y₀' D m) (hη0 m)
      (hη1 m) (ha₀ m) (Z₀ m)

end Pair

end ArithCoh.Jorgenson.JoLu.ScalarNeck
