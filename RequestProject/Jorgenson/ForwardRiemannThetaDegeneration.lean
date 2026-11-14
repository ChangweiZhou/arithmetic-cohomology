module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Topology.Instances.Matrix

/-!
# Riemann theta in genus g and Jorgenson's §2 (Corollary 2.3, Theorem 2.4)

Riemann's theta function θ(0, Ω) = Σ_{n ∈ ℤ^g} exp(πi nᵀΩn) and Jorgenson's
norm (1.2) ‖θ‖²(0, Ω) = (det Im Ω)^{1/2} |θ(0, Ω)|².

Input: Proposition 2.2 (Fay), for a one-node degeneration with irreducible
limit, in the weaker o(1) form (structure `OneNodePeriods`): the period matrix
of genus g+1, indexed by ι ⊕ Unit, has top block → Ω₀, off-diagonal column and
row → a, and corner entry (1/2πi) log τ + c + o(1).

Proved:
* `exists_uniform_of_pos`: a positive definite Im Ω₀ dominates a Gaussian;
* `eventually_uniform_lower`: the family Im Ω_τ eventually dominates a fixed
  Gaussian, uniformly in τ;
* `theta_tendsto`: θ(0, Ω_τ) → θ(0, Ω₀) (dominated convergence; the terms with
  nonzero last coordinate decay because Im(Ω_τ)_{corner} → +∞);
* `det_ratio_tendsto`: det Im Ω_τ / Im(Ω_τ)_{corner} → det Im Ω₀ (Schur);
* `corollary_2_3`: log det M_τ = log(2π/(-log|τ|²)) + log 2 + log det M₀ + o(1),
  with M = (Im Ω)⁻¹;
* `theorem_2_4`: -log‖θ‖²(0,Ω_τ) = ½ log(2π/(-log|τ|²)) + ½ log 2
  - log‖θ‖²(0,Ω₀) + o(1).

The printed Theorem 2.4 has "+ log 2". Since ‖θ‖² carries (det Im Ω)^{1/2} =
(det M)^{-1/2}, Corollary 2.3 (whose log 2 is correct) forces ½ log 2. The
constant cancels in the proof of Theorem 3.13.
-/

@[expose] public noncomputable section

open Complex Filter Topology Set
open scoped Real

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Theta

/-- Gaussian summability on ℤ. -/
theorem summable_gauss_int {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℤ => Real.exp (-c * (n : ℝ) ^ 2) := by
  have h := ((summable_jacobiTheta₂_term_iff 0 (((c / π : ℝ) : ℂ) * I)).mpr
    (by simp; positivity)).norm
  refine h.congr fun n => ?_
  rw [norm_jacobiTheta₂_term]
  congr 1
  simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero, zero_im]
  field_simp
  ring

/-- Gaussian summability on ℤ^k. -/
theorem summable_gauss_fin {c : ℝ} (hc : 0 < c) :
    ∀ k : ℕ, Summable fun n : Fin k → ℤ => Real.exp (-c * ∑ i, ((n i : ℤ) : ℝ) ^ 2)
  | 0 => Summable.of_finite
  | k + 1 => by
    have ih := summable_gauss_fin hc k
    rw [← (Fin.consEquiv fun _ : Fin (k + 1) => ℤ).summable_iff]
    have h := (summable_gauss_int hc).mul_of_nonneg ih (fun _ => (Real.exp_pos _).le)
      (fun _ => (Real.exp_pos _).le)
    refine h.congr fun p => ?_
    simp only [Function.comp_apply, Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ, ← Real.exp_add]
    ring_nf

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Gaussian summability on ℤ^ι. -/
theorem summable_gauss {c : ℝ} (hc : 0 < c) :
    Summable fun n : ι → ℤ => Real.exp (-c * ∑ i, ((n i : ℤ) : ℝ) ^ 2) := by
  let e : (ι → ℤ) ≃ (Fin (Fintype.card ι) → ℤ) :=
    (Fintype.equivFin ι).arrowCongr (Equiv.refl ℤ)
  rw [← e.symm.summable_iff]
  refine (summable_gauss_fin hc _).congr fun n => ?_
  simp only [Function.comp_apply, e, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply,
    Equiv.refl_symm, Equiv.coe_refl, id_eq, Equiv.symm_symm]
  congr 2
  exact (Equiv.sum_comp (Fintype.equivFin ι) (fun j => ((n j : ℤ) : ℝ) ^ 2)).symm

/-- The real quadratic form x ↦ xᵀ Y x. -/
def quad (Y : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := ∑ i, ∑ j, x i * Y i j * x j

/-- Imaginary part of a complex matrix. -/
def imMat (Ω : Matrix ι ι ℂ) : Matrix ι ι ℝ := fun i j => (Ω i j).im

/-- The summand exp(πi nᵀΩn) of the Riemann theta series at z = 0. -/
def thetaTerm (Ω : Matrix ι ι ℂ) (n : ι → ℤ) : ℂ :=
  cexp (π * I * ∑ i, ∑ j, (n i : ℂ) * Ω i j * n j)

/-- Riemann's theta function θ(0, Ω). -/
def riemannTheta (Ω : Matrix ι ι ℂ) : ℂ := ∑' n, thetaTerm Ω n

/-- Jorgenson's (1.2): ‖θ‖²(0, Ω) = (det Im Ω)^{1/2} |θ(0, Ω)|². -/
def thetaNormSq (Ω : Matrix ι ι ℂ) : ℝ := Real.sqrt (imMat Ω).det * ‖riemannTheta Ω‖ ^ 2

theorem norm_thetaTerm (Ω : Matrix ι ι ℂ) (n : ι → ℤ) :
    ‖thetaTerm Ω n‖ = Real.exp (-π * quad (imMat Ω) (fun i => (n i : ℝ))) := by
  rw [thetaTerm, Complex.norm_exp]
  congr 1
  have : (π * I * ∑ i, ∑ j, (n i : ℂ) * Ω i j * n j).re =
      -π * (∑ i, ∑ j, (n i : ℂ) * Ω i j * n j).im := by
    rw [mul_assoc, re_ofReal_mul, I_mul_re]; ring
  rw [this, quad]
  congr 1
  simp only [im_sum, imMat]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [mul_im, mul_re]

/-- If Im Ω dominates a Gaussian, the theta series converges absolutely. -/
theorem summable_thetaTerm_of_bound (Ω : Matrix ι ι ℂ) {c : ℝ} (hc : 0 < c)
    (h : ∀ x : ι → ℝ, c * ∑ i, x i ^ 2 ≤ quad (imMat Ω) x) :
    Summable fun n => ‖thetaTerm Ω n‖ := by
  refine (summable_gauss (ι := ι) (c := π * c) (by positivity)).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun n => ?_
  rw [norm_thetaTerm, Real.exp_le_exp]
  have := h fun i => (n i : ℝ)
  nlinarith [Real.pi_pos]

section split

variable (Y : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ) (x : ι ⊕ Unit → ℝ)

/-- Top-left block, cross vector and corner entry of a real block matrix. -/
def top : Matrix ι ι ℝ := fun i j => Y (.inl i) (.inl j)
def cross : ι → ℝ := fun i => Y (.inl i) (.inr ()) + Y (.inr ()) (.inl i)
def corner : ℝ := Y (.inr ()) (.inr ())

theorem quad_split :
    quad Y x = quad (top Y) (fun i => x (.inl i)) +
      (∑ i, x (.inl i) * cross Y i) * x (.inr ()) + corner Y * x (.inr ()) ^ 2 := by
  simp only [quad, top, cross, corner, Fintype.sum_sum_type, Finset.univ_unique,
    Finset.sum_singleton, PUnit.default_eq_unit, Finset.sum_add_distrib, Finset.sum_mul]
  have : ∀ i, x (.inl i) * (Y (.inl i) (.inr ()) + Y (.inr ()) (.inl i)) * x (.inr ()) =
      x (.inl i) * Y (.inl i) (.inr ()) * x (.inr ()) +
        x (.inr ()) * Y (.inr ()) (.inl i) * x (.inl i) := fun i => by ring
  simp only [this, Finset.sum_add_distrib]
  ring

end split

theorem quad_smul (Y : Matrix ι ι ℝ) (r : ℝ) (x : ι → ℝ) : quad Y (r • x) = r ^ 2 * quad Y x := by
  simp only [quad, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem continuous_quad (Y : Matrix ι ι ℝ) : Continuous (quad Y) := by
  unfold quad
  fun_prop

/-- A positive definite real form dominates a Gaussian (compactness of the sphere). -/
theorem exists_uniform_of_pos (Y : Matrix ι ι ℝ) (hY : ∀ x, x ≠ 0 → 0 < quad Y x) :
    ∃ lam > 0, ∀ x, lam * ∑ i, x i ^ 2 ≤ quad Y x := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun x => by simp [quad]⟩
  have hK : IsCompact (Metric.sphere (0 : ι → ℝ) 1) := isCompact_sphere _ _
  obtain ⟨u0, hu0⟩ : (Metric.sphere (0 : ι → ℝ) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨u, hu, hmin⟩ := hK.exists_isMinOn ⟨u0, hu0⟩ (continuous_quad Y).continuousOn
  have hu1 : ‖u‖ = 1 := by simpa using hu
  have hc : 0 < quad Y u := hY u (by rintro rfl; simp at hu1)
  refine ⟨quad Y u / Fintype.card ι, by positivity, fun x => ?_⟩
  by_cases hx : x = 0
  · subst hx; simp [quad]
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hv : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : ι → ℝ) 1 := by
    simp [norm_smul, hn.ne']
  have h1 := hmin hv
  simp only [mem_setOf_eq] at h1
  rw [quad_smul] at h1
  have h2 : quad Y u * ‖x‖ ^ 2 ≤ quad Y x := by
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖x‖)
    rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn.ne', one_pow, one_mul, mul_comm] at this
  have h3 : ∑ i, x i ^ 2 ≤ Fintype.card ι * ‖x‖ ^ 2 := by
    have : ∑ i, x i ^ 2 ≤ ∑ _i : ι, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using norm_le_pi_norm x i) 2
    simpa using this
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  calc quad Y u / Fintype.card ι * ∑ i, x i ^ 2
      ≤ quad Y u / Fintype.card ι * (Fintype.card ι * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = quad Y u * ‖x‖ ^ 2 := by field_simp
    _ ≤ quad Y x := h2

/-- AM–GM in the form used for the cross term. -/
theorem cross_amgm {lam B u m S : ℝ} (hl : 0 < lam) (hB : 0 < B) (hu : u ^ 2 ≤ B * S) :
    -(lam / 4) * S - B / lam * m ^ 2 ≤ u * m := by
  have e : (u * m + lam / 4 * S + B / lam * m ^ 2) * (lam * B) =
      lam * B * u * m + lam ^ 2 * (B * S) / 4 + B ^ 2 * m ^ 2 := by
    field_simp
  have h1 : 0 ≤ (u * m + lam / 4 * S + B / lam * m ^ 2) * (lam * B) := by
    rw [e]; nlinarith [sq_nonneg (lam * u / 2 + B * m), mul_le_mul_of_nonneg_left hu (sq_nonneg lam)]
  have h2 := nonneg_of_mul_nonneg_left h1 (by positivity)
  linarith

/-- Perturbation of a quadratic form by a small matrix. -/
theorem quad_sub_ge (Y Y0 : Matrix ι ι ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i j, |Y i j - Y0 i j| ≤ ε) (x : ι → ℝ) :
    quad Y0 x - ε * Fintype.card ι * ∑ i, x i ^ 2 ≤ quad Y x := by
  have hcs : (∑ i, |x i|) ^ 2 ≤ Fintype.card ι * ∑ i, x i ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |x i|) (fun _ => (1 : ℝ))
    simp only [mul_one, sq_abs, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    linarith
  have hterm : ∀ i j, x i * Y0 i j * x j - ε * (|x i| * |x j|) ≤ x i * Y i j * x j := by
    intro i j
    have h1 : |x i * (Y i j - Y0 i j) * x j| ≤ ε * (|x i| * |x j|) := by
      rw [abs_mul, abs_mul]
      nlinarith [h i j, abs_nonneg (x i), abs_nonneg (x j), mul_nonneg (abs_nonneg (x i)) (abs_nonneg (x j))]
    have h2 := neg_abs_le (x i * (Y i j - Y0 i j) * x j)
    nlinarith
  have hsum : quad Y0 x - ε * (∑ i, |x i|) ^ 2 ≤ quad Y x := by
    have : ε * (∑ i, |x i|) ^ 2 = ∑ i, ∑ j, ε * (|x i| * |x j|) := by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    rw [this, quad, quad, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun j _ => hterm i j
  nlinarith [mul_le_mul_of_nonneg_left hcs hε]

/-- The uniform Gaussian lower bound along a degenerating family: if the top
block converges to a uniformly positive Y₀, the cross terms converge and the
corner entry tends to +∞, then eventually Y_t dominates a fixed Gaussian. -/
theorem eventually_uniform_lower {α : Type*} {F : Filter α}
    (Y : α → Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ) (Y0 : Matrix ι ι ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hY0 : ∀ x, lam * ∑ i, x i ^ 2 ≤ quad Y0 x)
    (htop : ∀ i j, Tendsto (fun t => top (Y t) i j) F (𝓝 (Y0 i j)))
    (e : ι → ℝ) (hcross : ∀ i, Tendsto (fun t => cross (Y t) i) F (𝓝 (e i)))
    (hcorner : Tendsto (fun t => corner (Y t)) F atTop) :
    ∀ᶠ t in F, ∀ x, lam / 4 * ∑ k, x k ^ 2 ≤ quad (Y t) x := by
  set N : ℝ := Fintype.card ι + 1 with hN
  have hNpos : 0 < N := by positivity
  set ε : ℝ := lam / (4 * N)
  have hε : 0 < ε := by positivity
  set B : ℝ := ∑ i, (|e i| + 1) ^ 2 + 1
  have hB : 0 < B := by positivity
  have h1 : ∀ᶠ t in F, ∀ i j, |top (Y t) i j - Y0 i j| ≤ ε := by
    rw [eventually_all]; intro i; rw [eventually_all]; intro j
    filter_upwards [(htop i j).eventually (Metric.closedBall_mem_nhds _ hε)] with t ht
    simpa [Real.dist_eq] using ht
  have h2 : ∀ᶠ t in F, ∀ i, |cross (Y t) i| ≤ |e i| + 1 := by
    rw [eventually_all]; intro i
    filter_upwards [(hcross i).eventually (Metric.closedBall_mem_nhds _ one_pos)] with t ht
    have := abs_sub_abs_le_abs_sub (cross (Y t) i) (e i)
    rw [Real.dist_eq] at ht
    linarith
  have h3 := hcorner.eventually_ge_atTop (lam / 4 + B / lam)
  filter_upwards [h1, h2, h3] with t ht1 ht2 ht3 x
  set x' : ι → ℝ := fun i => x (.inl i)
  set m := x (.inr ())
  set S := ∑ i, x' i ^ 2
  have hq1 := quad_sub_ge (top (Y t)) Y0 hε.le ht1 x'
  have hq0 := hY0 x'
  have hεN : ε * Fintype.card ι ≤ lam / 4 := by
    have : ε * N = lam / 4 := by simp only [ε]; field_simp
    have hc : (Fintype.card ι : ℝ) ≤ N := by simp [hN]
    nlinarith
  have hS : 0 ≤ S := by positivity
  have hcs : (∑ i, x' i * cross (Y t) i) ^ 2 ≤ B * S := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x' (fun i => cross (Y t) i)
    have hb : ∑ i, cross (Y t) i ^ 2 ≤ B := by
      have : ∑ i, cross (Y t) i ^ 2 ≤ ∑ i, (|e i| + 1) ^ 2 :=
        Finset.sum_le_sum fun i _ => by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (ht2 i) 2
      simp only [B]; linarith
    nlinarith [mul_le_mul_of_nonneg_left hb hS]
  have ham := cross_amgm (m := m) hlam hB hcs
  have hsplit := quad_split (Y t) x
  have htot : ∑ k, x k ^ 2 = S + m ^ 2 := by
    simp [S, x', m, Fintype.sum_sum_type]
  rw [htot, hsplit]
  have hm2 : 0 ≤ m ^ 2 := sq_nonneg m
  nlinarith [mul_le_mul_of_nonneg_right ht3 hm2, mul_le_mul_of_nonneg_right hεN hS]

/-- Schur complement along the 1×1 corner. -/
theorem det_schur (Y : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ) (hd : corner Y ≠ 0) :
    Y.det = corner Y * (Matrix.of fun i j =>
      Y (.inl i) (.inl j) - Y (.inl i) (.inr ()) * Y (.inr ()) (.inl j) / corner Y).det := by
  have hdet : IsUnit Y.toBlocks₂₂.det := by
    rw [Matrix.det_unique]; exact (isUnit_iff_ne_zero).mpr hd
  letI : Invertible Y.toBlocks₂₂ := Matrix.invertibleOfIsUnitDet _ hdet
  have hinv : ⅟Y.toBlocks₂₂ = Matrix.of fun _ _ => (corner Y)⁻¹ := by
    apply invOf_eq_right_inv
    ext a b
    cases a; cases b
    simpa [Matrix.mul_apply, Matrix.toBlocks₂₂, corner] using mul_inv_cancel₀ hd
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks Y]
  rw [Matrix.det_fromBlocks₂₂, hinv, Matrix.det_unique]
  congr 1
  congr 1
  ext i j
  simp [Matrix.mul_apply, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, div_eq_mul_inv]
  ring

/-- θ-term of a matrix on ι ⊕ Unit at a lattice vector with vanishing last
coordinate only sees the top block. -/
theorem thetaTerm_of_last_zero (Ω : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ) (n : ι ⊕ Unit → ℤ)
    (hn : n (.inr ()) = 0) :
    thetaTerm Ω n = thetaTerm (fun i j => Ω (.inl i) (.inl j)) (fun i => n (.inl i)) := by
  simp [thetaTerm, Fintype.sum_sum_type, hn]

/-- Input from Proposition 2.2 (Fay): a one-node degeneration with irreducible
limit, in the weaker o(1) form. The period matrix of genus g+1 is indexed by
ι ⊕ Unit, the new cycle B_{g+1} being the `Unit` index. -/
structure OneNodePeriods (ι : Type*) [Fintype ι] where
  α : Type
  F : Filter α
  Ω : α → Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ
  τ : α → ℂ
  Ω0 : Matrix ι ι ℂ
  a : ι → ℂ
  c : ℂ
  tau : Tendsto τ F (𝓝[≠] 0)
  topLim : ∀ i j, Tendsto (fun t => Ω t (.inl i) (.inl j)) F (𝓝 (Ω0 i j))
  colLim : ∀ i, Tendsto (fun t => Ω t (.inl i) (.inr ())) F (𝓝 (a i))
  rowLim : ∀ i, Tendsto (fun t => Ω t (.inr ()) (.inl i)) F (𝓝 (a i))
  cornerLim : Tendsto (fun t => Ω t (.inr ()) (.inr ()) - Complex.log (τ t) / (2 * π * I)) F (𝓝 c)

namespace OneNodePeriods

variable (P : OneNodePeriods ι)

/-- L = -log|τ|/(2π) = -log|τ|²/(4π). -/
def L (t : P.α) : ℝ := -Real.log ‖P.τ t‖ / (2 * π)

theorem L_tendsto : Tendsto P.L P.F atTop := by
  have h1 : Tendsto (fun t => ‖P.τ t‖) P.F (𝓝[>] 0) := tendsto_norm_nhdsNE_zero.comp P.tau
  have h2 := Real.tendsto_log_nhdsGT_zero.comp h1
  have h3 := (tendsto_neg_atBot_atTop.comp h2).atTop_div_const (by positivity : (0:ℝ) < 2 * π)
  exact h3

/-- The imaginary part of the corner entry. -/
def D (t : P.α) : ℝ := (P.Ω t (.inr ()) (.inr ())).im

theorem D_sub_L : Tendsto (fun t => P.D t - P.L t) P.F (𝓝 P.c.im) := by
  have h := (Complex.continuous_im.tendsto _).comp P.cornerLim
  refine h.congr fun t => ?_
  simp only [Function.comp_apply, D, L]
  have : (Complex.log (P.τ t) / (2 * π * I)).im = -Real.log ‖P.τ t‖ / (2 * π) := by
    have e : Complex.log (P.τ t) / (2 * π * I) =
        ((-(1 / (2 * π)) : ℝ) : ℂ) * (I * Complex.log (P.τ t)) := by
      push_cast
      field_simp
      rw [I_sq]; ring
    rw [e, im_ofReal_mul, I_mul_im, Complex.log_re]
    ring
  rw [sub_im, this]

theorem D_tendsto : Tendsto P.D P.F atTop := by
  have := P.D_sub_L.add_atTop P.L_tendsto
  exact this.congr fun t => by ring

/-- The imaginary period matrices. -/
def Y (t : P.α) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ := imMat (P.Ω t)

theorem top_im (i j : ι) : Tendsto (fun t => top (P.Y t) i j) P.F (𝓝 (imMat P.Ω0 i j)) :=
  (Complex.continuous_im.tendsto _).comp (P.topLim i j)

theorem cross_im (i : ι) :
    Tendsto (fun t => cross (P.Y t) i) P.F (𝓝 ((P.a i).im + (P.a i).im)) :=
  ((Complex.continuous_im.tendsto _).comp (P.colLim i)).add
    ((Complex.continuous_im.tendsto _).comp (P.rowLim i))

theorem corner_im : Tendsto (fun t => corner (P.Y t)) P.F atTop := P.D_tendsto

variable {P}

/-- The θ-series converges to θ(0, Ω₀): the terms with nonzero last coordinate die. -/
theorem theta_tendsto {lam : ℝ} (hlam : 0 < lam)
    (hY0 : ∀ x, lam * ∑ i, x i ^ 2 ≤ quad (imMat P.Ω0) x) :
    Tendsto (fun t => riemannTheta (P.Ω t)) P.F (𝓝 (riemannTheta P.Ω0)) := by
  have hev := eventually_uniform_lower P.Y (imMat P.Ω0) hlam hY0 P.top_im _ P.cross_im P.corner_im
  let g : (ι ⊕ Unit → ℤ) → ℂ := fun n =>
    if n (.inr ()) = 0 then thetaTerm P.Ω0 (fun i => n (.inl i)) else 0
  have hg : ∑' n, g n = riemannTheta P.Ω0 := by
    let j : (ι → ℤ) → (ι ⊕ Unit → ℤ) := fun n' => Sum.elim n' (fun _ => 0)
    have hj : Function.Injective j := fun a b h => by
      funext i; simpa [j] using congrFun h (.inl i)
    have hsupp : Function.support g ⊆ Set.range j := by
      intro n hn
      by_cases h0 : n (.inr ()) = 0
      · refine ⟨fun i => n (.inl i), funext fun k => ?_⟩
        rcases k with k | ⟨⟩
        · rfl
        · simp [j, h0]
      · exact absurd (by simp [g, h0]) hn
    rw [← hj.tsum_eq hsupp]
    refine tsum_congr fun n' => ?_
    simp [g, j]
  rw [← hg]
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun n => Real.exp (-(π * (lam / 4)) * ∑ k, ((n k : ℤ) : ℝ) ^ 2))
    (summable_gauss (by positivity)) (fun n => ?_) ?_
  · by_cases h0 : n (.inr ()) = 0
    · simp only [g, h0, if_true]
      have : (fun t => thetaTerm (P.Ω t) n) =
          fun t => thetaTerm (fun i j => P.Ω t (.inl i) (.inl j)) (fun i => n (.inl i)) :=
        funext fun t => thetaTerm_of_last_zero _ n h0
      rw [this]
      unfold thetaTerm
      refine (Tendsto.const_mul _ (tendsto_finset_sum _ fun i _ =>
        tendsto_finset_sum _ fun j _ => ?_)).cexp
      exact ((tendsto_const_nhds.mul (P.topLim i j)).mul tendsto_const_nhds)
    · simp only [g, h0, if_false]
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [norm_thetaTerm]
      have hm : (1 : ℝ) ≤ ((n (.inr ()) : ℤ) : ℝ) ^ 2 := by
        have : (1 : ℤ) ≤ n (.inr ()) ^ 2 := by
          rcases Int.lt_or_lt_of_ne h0 with h | h <;> nlinarith
        exact_mod_cast this
      have hq : Tendsto (fun t => quad (P.Y t) (fun k => (n k : ℝ))) P.F atTop := by
        have hc : Tendsto (fun t => quad (top (P.Y t)) (fun i => (n (.inl i) : ℝ)) +
            (∑ i, (n (.inl i) : ℝ) * cross (P.Y t) i) * (n (.inr ()) : ℝ)) P.F
            (𝓝 (quad (imMat P.Ω0) (fun i => (n (.inl i) : ℝ)) +
              (∑ i, (n (.inl i) : ℝ) * ((P.a i).im + (P.a i).im)) * (n (.inr ()) : ℝ))) := by
          refine Tendsto.add ?_ ((tendsto_finset_sum _ fun i _ =>
            tendsto_const_nhds.mul (P.cross_im i)).mul tendsto_const_nhds)
          unfold quad
          exact tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ =>
            (tendsto_const_nhds.mul (P.top_im i j)).mul tendsto_const_nhds
        have hd : Tendsto (fun t => corner (P.Y t) * ((n (.inr ()) : ℤ) : ℝ) ^ 2) P.F atTop :=
          P.corner_im.atTop_mul_const (by linarith)
        refine (hc.add_atTop hd).congr fun t => ?_
        rw [quad_split]
      have := (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (hq.const_mul_atTop Real.pi_pos)))
      refine this.congr fun t => ?_
      simp only [Function.comp_apply, Y, neg_mul]
  · filter_upwards [hev] with t ht n
    rw [norm_thetaTerm, Real.exp_le_exp]
    have := ht fun k => (n k : ℝ)
    have hp := Real.pi_pos
    change -π * quad (P.Y t) _ ≤ _
    nlinarith

/-- det Im Ω_τ ~ Im(Ω_τ)_{g+1,g+1} · det Im Ω₀ (Schur complement). -/
theorem det_ratio_tendsto :
    Tendsto (fun t => (P.Y t).det / P.D t) P.F (𝓝 (imMat P.Ω0).det) := by
  let S : P.α → Matrix ι ι ℝ := fun t => Matrix.of fun i j =>
    P.Y t (.inl i) (.inl j) - P.Y t (.inl i) (.inr ()) * P.Y t (.inr ()) (.inl j) / P.D t
  have hS : Tendsto S P.F (𝓝 (imMat P.Ω0)) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    have h1 : Tendsto (fun t => P.Y t (.inl i) (.inl j)) P.F (𝓝 (imMat P.Ω0 i j)) :=
      P.top_im i j
    have h2 : Tendsto (fun t => P.Y t (.inl i) (.inr ()) * P.Y t (.inr ()) (.inl j) / P.D t)
        P.F (𝓝 0) :=
      (((Complex.continuous_im.tendsto _).comp (P.colLim i)).mul
        ((Complex.continuous_im.tendsto _).comp (P.rowLim j))).div_atTop P.D_tendsto
    simpa [S] using h1.sub h2
  have hdet := ((continuous_id.matrix_det).tendsto _).comp hS
  refine hdet.congr' ?_
  filter_upwards [P.D_tendsto.eventually_gt_atTop 0] with t ht
  have hc : corner (P.Y t) ≠ 0 := ht.ne'
  simp only [Function.comp_apply, id]
  rw [det_schur (P.Y t) hc]
  change _ = corner (P.Y t) * _ / P.D t
  rw [show corner (P.Y t) = P.D t from rfl, mul_div_cancel_left₀ _ ht.ne']

/-- log Im(Ω_τ)_{g+1,g+1} - log L → 0. -/
theorem log_D_sub_log_L : Tendsto (fun t => Real.log (P.D t / P.L t)) P.F (𝓝 0) := by
  have h : Tendsto (fun t => (P.D t - P.L t) / P.L t) P.F (𝓝 0) :=
    P.D_sub_L.div_atTop P.L_tendsto
  have h1 : Tendsto (fun t => P.D t / P.L t) P.F (𝓝 1) := by
    have := h.const_add 1
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [P.L_tendsto.eventually_gt_atTop 0] with t ht
    field_simp; ring
  have := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
  rwa [Real.log_one] at this

/-- **Corollary 2.3**, with M = (Im Ω)⁻¹, so log det M = -log det Im Ω:
log det M_τ = log(2π/(-log|τ|²)) + log 2 + log det M₀ + o(1). -/
theorem corollary_2_3 (hd0 : 0 < (imMat P.Ω0).det) :
    Tendsto (fun t => -Real.log (P.Y t).det -
      (Real.log (2 * π / -Real.log (‖P.τ t‖ ^ 2)) + Real.log 2 - Real.log (imMat P.Ω0).det))
      P.F (𝓝 0) := by
  have hA := (Real.continuousAt_log hd0.ne').tendsto.comp det_ratio_tendsto
  have hC := log_D_sub_log_L (P := P)
  have hlim := ((hA.sub_const (Real.log (imMat P.Ω0).det)).neg).sub hC
  simp only [sub_self, neg_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [P.D_tendsto.eventually_gt_atTop 0, P.L_tendsto.eventually_gt_atTop 0,
    det_ratio_tendsto.eventually (lt_mem_nhds hd0)] with t hD hL hr
  simp only [Function.comp_apply] at hr ⊢
  have hτ : -Real.log (‖P.τ t‖ ^ 2) = 2 * (2 * π) * P.L t := by
    rw [Real.log_pow]; simp only [L]; field_simp; ring
  have hx : 2 * π / (2 * (2 * π) * P.L t) = (2 * P.L t)⁻¹ := by field_simp
  have hdet : (P.Y t).det = (P.Y t).det / P.D t * P.D t := by field_simp
  conv_rhs => rw [hdet]
  rw [Real.log_mul hr.ne' hD.ne', hτ, hx, Real.log_inv, Real.log_mul two_ne_zero hL.ne',
    Real.log_div hD.ne' hL.ne']
  ring

/-- **Theorem 2.4** (one node, irreducible limit), with the corrected constant
½ log 2:

  -log‖θ‖²(0,Ω_τ) = ½ log(2π/(-log|τ|²)) + ½ log 2 - log‖θ‖²(0,Ω₀) + o(1).

Hypotheses: Prop 2.2 (the `OneNodePeriods` datum), Im Ω₀ positive definite,
and ‖θ‖(0,Ω₀) ≠ 0. -/
theorem theorem_2_4 (hY0pos : ∀ x, x ≠ 0 → 0 < quad (imMat P.Ω0) x)
    (h0 : 0 < thetaNormSq P.Ω0) :
    Tendsto (fun t => -Real.log (thetaNormSq (P.Ω t)) -
      (Real.log (2 * π / -Real.log (‖P.τ t‖ ^ 2)) / 2 + Real.log 2 / 2 -
        Real.log (thetaNormSq P.Ω0))) P.F (𝓝 0) := by
  obtain ⟨lam, hlam, hY0⟩ := exists_uniform_of_pos _ hY0pos
  have hsq : 0 < Real.sqrt (imMat P.Ω0).det := by
    by_contra h
    have : Real.sqrt (imMat P.Ω0).det = 0 := le_antisymm (not_lt.mp h) (Real.sqrt_nonneg _)
    simp [thetaNormSq, this] at h0
  have hd0 : 0 < (imMat P.Ω0).det := Real.sqrt_pos.mp hsq
  have hθ0 : 0 < ‖riemannTheta P.Ω0‖ := by
    by_contra h
    have : ‖riemannTheta P.Ω0‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg _)
    simp [thetaNormSq, this] at h0
  have hθ := (continuous_norm.tendsto _).comp (theta_tendsto hlam hY0)
  have hA := (Real.continuousAt_log hd0.ne').tendsto.comp det_ratio_tendsto
  have hB := (Real.continuousAt_log hθ0.ne').tendsto.comp hθ
  have hC := log_D_sub_log_L (P := P)
  have hlim := ((hA.sub_const (Real.log (imMat P.Ω0).det)).const_mul (-(1 / 2) : ℝ)).sub
    (hC.const_mul (1 / 2 : ℝ)) |>.sub
    ((hB.sub_const (Real.log ‖riemannTheta P.Ω0‖)).const_mul 2)
  simp only [sub_self, mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [P.D_tendsto.eventually_gt_atTop 0, P.L_tendsto.eventually_gt_atTop 0,
    det_ratio_tendsto.eventually (lt_mem_nhds hd0), hθ.eventually (lt_mem_nhds hθ0)]
    with t hD hL hr hn
  simp only [Function.comp_apply] at hr hn ⊢
  have hdet : (P.Y t).det = (P.Y t).det / P.D t * P.D t := by field_simp
  have hτ : -Real.log (‖P.τ t‖ ^ 2) = 2 * (2 * π) * P.L t := by
    rw [Real.log_pow]; simp only [L]; field_simp; ring
  have hx : 2 * π / (2 * (2 * π) * P.L t) = (2 * P.L t)⁻¹ := by field_simp
  have hlogt : Real.log (thetaNormSq (P.Ω t)) =
      (Real.log ((P.Y t).det / P.D t) + Real.log (P.D t)) / 2 +
        2 * Real.log ‖riemannTheta (P.Ω t)‖ := by
    unfold thetaNormSq
    rw [show imMat (P.Ω t) = P.Y t from rfl]
    conv_lhs => rw [hdet]
    rw [Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' (by positivity), Real.log_sqrt
      (by positivity), Real.log_mul hr.ne' hD.ne', Real.log_pow]
    push_cast; ring
  have hlog0 : Real.log (thetaNormSq P.Ω0) =
      Real.log (imMat P.Ω0).det / 2 + 2 * Real.log ‖riemannTheta P.Ω0‖ := by
    unfold thetaNormSq
    rw [Real.log_mul hsq.ne' (by positivity), Real.log_sqrt hd0.le, Real.log_pow]
    push_cast; ring
  rw [hlogt, hlog0, hτ, hx, Real.log_inv, Real.log_mul two_ne_zero hL.ne',
    Real.log_div hD.ne' hL.ne']
  ring

end OneNodePeriods

end ArithCoh.Jorgenson.Theta
