module

public import RequestProject.FiniteHermitian.DeterminantLine
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Variation of the L² determinant metric: Jacobi's formula for Gram determinants

The L² metric on `det H⁰ ⊗ (det H¹)⁻¹` is computed, for fixed (non-orthonormal) bases
`β` of `H⁰` and `γ` of `H¹`, by Gram determinants:

  `‖detLineVector β γ‖² = det Gram(β) / det Gram(γ)` (`detLineNorm_detLineVector_sq`),

with `|det_e β|² = det Gram(β)` for an orthonormal basis `e` (`normSq_det_eq_det_gram`).
When the metric moves (`H_u = e^{uf} H`) and the bases stay fixed (`H⁰` = holomorphic sections
and `H¹` = Dolbeault classes do not depend on `H`), Jacobi's formula

  `d/du det G(u) = det G(u) · tr(G(u)⁻¹ G'(u))` (`hasDerivAt_det`)

gives `d/du log ‖t‖²_{L²} = tr(G⁰⁻¹G⁰') − tr(G¹⁻¹G¹')` (`hasDerivAt_log_detLineNorm_sq`).
At a `u`-orthonormal basis this is `∑⟨e_i, f e_i⟩_u − ∑⟨h_j, f h_j⟩_u = Tr(f P_{H⁰}) −
Tr(f P_{H¹})` — the zero-mode traces `Z⁰ − Z¹` of `ForwardDeligneLineAnomalyCore`.
-/

@[expose] public noncomputable section

open Matrix Finset
open scoped InnerProductSpace ComplexConjugate

namespace ArithCoh.Jorgenson.DeligneLineAnomaly

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Jacobi's formula -/

theorem prod_erase_one_perm_eq_zero (σ : Equiv.Perm n) (hσ : σ ≠ 1) (k : n) :
    ∏ i ∈ univ.erase k, (1 : Matrix n n ℂ) (σ i) i = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, σ j ≠ j := by
    by_contra h
    push_neg at h
    exact hσ (Equiv.ext h)
  by_cases hjk : j = k
  · subst hjk
    refine Finset.prod_eq_zero (i := σ j) (Finset.mem_erase.mpr ⟨hj, mem_univ _⟩) ?_
    refine Matrix.one_apply_ne fun h => hj (σ.injective h)
  · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjk, mem_univ _⟩) (Matrix.one_apply_ne hj)

/-- Derivative of the determinant at the identity: `d/du det K = tr K'` when `K(u) = 1`. -/
theorem hasDerivAt_det_of_eq_one {K : ℝ → Matrix n n ℂ} {K' : Matrix n n ℂ} {u : ℝ}
    (hK : ∀ i j, HasDerivAt (fun v => K v i j) (K' i j) u) (h1 : K u = 1) :
    HasDerivAt (fun v => (K v).det) K'.trace u := by
  have hdet : (fun v => (K v).det) =
      fun v => ∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : ℂ) * ∏ i, K v (σ i) i := by
    funext v; rw [Matrix.det_apply']
  rw [hdet]
  have h := HasDerivAt.fun_sum (u := univ) (fun σ _ =>
    (HasDerivAt.fun_finset_prod (u := univ) (fun i _ => hK (σ i) i)).const_mul
      (Equiv.Perm.sign σ : ℂ))
  convert h using 1
  rw [Finset.sum_eq_single (1 : Equiv.Perm n)]
  · simp [h1, Matrix.trace]
  · intro σ _ hσ
    rw [h1]
    simp [prod_erase_one_perm_eq_zero σ hσ]
  · simp

/-- **Jacobi's formula**: `d/du det G = det G · tr(G⁻¹ G')` at an invertible `G(u)`. -/
theorem hasDerivAt_det {G : ℝ → Matrix n n ℂ} {G' : Matrix n n ℂ} {u : ℝ}
    (hG : ∀ i j, HasDerivAt (fun v => G v i j) (G' i j) u) (hu : IsUnit (G u).det) :
    HasDerivAt (fun v => (G v).det) ((G u).det * ((G u)⁻¹ * G').trace) u := by
  set K : ℝ → Matrix n n ℂ := fun v => (G u)⁻¹ * G v
  have hK : ∀ i j, HasDerivAt (fun v => K v i j) (((G u)⁻¹ * G') i j) u := by
    intro i j
    simp only [K, Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun l _ => (hG l j).const_mul _
  have h1 : K u = 1 := Matrix.nonsing_inv_mul _ hu
  have hd := (hasDerivAt_det_of_eq_one hK h1).const_mul (G u).det
  have heq : (fun v => (G u).det * (K v).det) = fun v => (G v).det := by
    funext v
    simp only [K]
    rw [← Matrix.det_mul, Matrix.mul_nonsing_inv_cancel_left _ _ hu]
  rwa [heq] at hd

/-! ### Gram determinants -/

section Gram

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The Gram matrix `⟨v_i, v_j⟩`. -/
def gram (v : n → V) : Matrix n n ℂ := Matrix.of fun i j => ⟪v i, v j⟫_ℂ

omit [DecidableEq n] in
/-- `Gram(v) = Bᴴ B` for the coordinate matrix `B` of `v` in an orthonormal basis. -/
theorem gram_eq_conjTranspose_mul (e : OrthonormalBasis n ℂ V) (v : n → V) :
    gram v = (e.toBasis.toMatrix v)ᴴ * e.toBasis.toMatrix v := by
  ext i j
  simp only [gram, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, RCLike.star_def, inner_conj_symm]
  exact (e.sum_inner_mul_inner (v i) (v j)).symm

/-- `det Gram(v) = |det_e v|²` for an orthonormal basis `e`. -/
theorem det_gram_eq_normSq (e : OrthonormalBasis n ℂ V) (v : n → V) :
    (gram v).det = ((Complex.normSq (e.toBasis.det v) : ℝ) : ℂ) := by
  rw [gram_eq_conjTranspose_mul e, Matrix.det_mul, Matrix.det_conjTranspose,
    Module.Basis.det_apply, Complex.normSq_eq_conj_mul_self]
  rfl

theorem det_gram_re (e : OrthonormalBasis n ℂ V) (v : n → V) :
    (gram v).det.re = ‖e.toBasis.det v‖ ^ 2 := by
  rw [det_gram_eq_normSq e, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem det_gram_ofReal (e : OrthonormalBasis n ℂ V) (v : n → V) :
    (gram v).det = (((gram v).det.re : ℝ) : ℂ) := by
  rw [det_gram_eq_normSq e, Complex.ofReal_re]

theorem det_gram_basis_pos (e : OrthonormalBasis n ℂ V) (b : Module.Basis n ℂ V) :
    0 < (gram b).det.re := by
  rw [det_gram_re e]
  exact pow_pos (norm_pos_iff.mpr (e.toBasis.isUnit_det b).ne_zero) 2

end Gram

/-! ### The determinant-line norm of fixed bases -/

section DetLine

open ArithCoh.FiniteHermitian

variable {k m : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- **The L² determinant norm in fixed bases**:
`‖detLineVector β γ‖² = det Gram(β) / det Gram(γ)` (any orthonormal `e`, `f`). -/
theorem detLineNorm_detLineVector_sq (e : OrthonormalBasis (Fin k) ℂ V)
    (f : OrthonormalBasis (Fin m) ℂ W) (β : Module.Basis (Fin k) ℂ V)
    (γ : Module.Basis (Fin m) ℂ W) :
    detLineNorm e f (detLineVector β γ) ^ 2 = (gram β).det.re / (gram γ).det.re := by
  unfold detLineNorm
  rw [detLineCoordinate_change β e.toBasis γ f.toBasis, detLineCoordinate_detLineVector, mul_one,
    det_gram_re e, det_gram_re f, norm_mul, mul_pow]
  have h1 : γ.det f.toBasis * f.toBasis.det γ = 1 := by
    rw [Module.Basis.det_mul_det, Module.Basis.det_self]
  have h2 : ‖γ.det f.toBasis‖ ^ 2 * ‖f.toBasis.det γ‖ ^ 2 = 1 := by
    rw [← mul_pow, ← norm_mul, h1, norm_one, one_pow]
  have h3 : ‖f.toBasis.det γ‖ ^ 2 ≠ 0 := by
    intro h; rw [h, mul_zero] at h2; exact zero_ne_one h2
  have h4 : ‖γ.det f.toBasis‖ ^ 2 = 1 / ‖f.toBasis.det γ‖ ^ 2 := (eq_div_iff h3).mpr h2
  rw [h4]; ring

end DetLine

/-! ### Logarithmic derivative -/

/-- Logarithmic Jacobi formula for a family of Gram matrices with real positive determinant. -/
theorem hasDerivAt_log_det_re {G : ℝ → Matrix n n ℂ} {G' : Matrix n n ℂ} {u : ℝ}
    (hG : ∀ i j, HasDerivAt (fun v => G v i j) (G' i j) u)
    (hreal : (G u).det = (((G u).det.re : ℝ) : ℂ)) (hpos : 0 < (G u).det.re) :
    HasDerivAt (fun v => Real.log (G v).det.re) (((G u)⁻¹ * G').trace.re) u := by
  have hu : IsUnit (G u).det := by
    rw [hreal]
    exact isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hpos.ne')
  have hd := hasDerivAt_det hG hu
  have hre : HasDerivAt (fun v => (G v).det.re) ((G u).det * ((G u)⁻¹ * G').trace).re u := by
    have := (Complex.reCLM.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u hd
    simpa using this
  have hlog := hre.log hpos.ne'
  convert hlog using 1
  have hr : ((G u).det * ((G u)⁻¹ * G').trace).re = (G u).det.re * ((G u)⁻¹ * G').trace.re := by
    conv_lhs => rw [hreal]
    exact Complex.re_ofReal_mul _ _
  rw [hr]
  field_simp

/-- **Variation of the L² determinant metric.** For fixed bases `β` (of `H⁰`) and `γ` (of
`H¹`) and families of Gram matrices `G⁰(u)`, `G¹(u)` of these bases in the metrics `H_u`
(real positive determinants), `log (det G⁰ / det G¹)` — the log squared L² norm of
`detLineVector β γ` — has derivative `Re tr(G⁰⁻¹G⁰') − Re tr(G¹⁻¹G¹')`. -/
theorem hasDerivAt_log_gram_ratio {k m : ℕ} {G0 : ℝ → Matrix (Fin k) (Fin k) ℂ}
    {G1 : ℝ → Matrix (Fin m) (Fin m) ℂ} {G0' : Matrix (Fin k) (Fin k) ℂ}
    {G1' : Matrix (Fin m) (Fin m) ℂ} {u : ℝ}
    (hG0 : ∀ i j, HasDerivAt (fun v => G0 v i j) (G0' i j) u)
    (hG1 : ∀ i j, HasDerivAt (fun v => G1 v i j) (G1' i j) u)
    (hr0 : (G0 u).det = (((G0 u).det.re : ℝ) : ℂ)) (hp0 : 0 < (G0 u).det.re)
    (hr1 : (G1 u).det = (((G1 u).det.re : ℝ) : ℂ)) (hp1 : 0 < (G1 u).det.re) :
    HasDerivAt (fun v => Real.log ((G0 v).det.re / (G1 v).det.re))
      (((G0 u)⁻¹ * G0').trace.re - ((G1 u)⁻¹ * G1').trace.re) u := by
  have h0 := hasDerivAt_log_det_re hG0 hr0 hp0
  have h1 := hasDerivAt_log_det_re hG1 hr1 hp1
  have hu0 : IsUnit (G0 u).det := by
    rw [hr0]; exact isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hp0.ne')
  have hu1 : IsUnit (G1 u).det := by
    rw [hr1]; exact isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hp1.ne')
  have hc0 : ContinuousAt (fun v => (G0 v).det.re) u :=
    Complex.continuous_re.continuousAt.comp (hasDerivAt_det hG0 hu0).continuousAt
  have hc1 : ContinuousAt (fun v => (G1 v).det.re) u :=
    Complex.continuous_re.continuousAt.comp (hasDerivAt_det hG1 hu1).continuousAt
  refine (h0.sub h1).congr_of_eventuallyEq ?_
  filter_upwards [hc0.eventually (lt_mem_nhds hp0), hc1.eventually (lt_mem_nhds hp1)]
    with v hv0 hv1
  rw [Real.log_div hv0.ne' hv1.ne']
  rfl

/-- At a basis that is orthonormal for the metric at `u` (`G(u) = 1`) the logarithmic
derivative is the diagonal trace `∑ Re G'_{ii}` (= `Tr(f P)` for `G' = ⟨e_i, f e_j⟩`). -/
theorem trace_inv_mul_of_eq_one {G : Matrix n n ℂ} (G' : Matrix n n ℂ) (h : G = 1) :
    (G⁻¹ * G').trace.re = ∑ i, (G' i i).re := by
  rw [h, inv_one, one_mul, Matrix.trace, Complex.re_sum]
  rfl

end ArithCoh.Jorgenson.DeligneLineAnomaly
