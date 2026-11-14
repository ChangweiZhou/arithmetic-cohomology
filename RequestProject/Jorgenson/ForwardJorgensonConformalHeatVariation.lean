module

public import RequestProject.Jorgenson.ForwardJorgensonConformalDuhamel
public import RequestProject.Archimedean.ComplexFibreIntegratedHeatSpectralSummability
public import RequestProject.Archimedean.ComplexFibreIntegratedHeatSpectralGrowth
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The conformal heat variation on the actual complex fibre (Polyakov input)

For a smooth bounded weight `Φ` on `X_σ` and the conformal family `A_u = e^{uΦ}A`, let
`θ_u(t) = ∑_i e^{-tλ_i(u)}` be the heat trace of the actual metric `A_u` (repo eigenbasis, zero
modes included). We prove, for every `t > 0`:

* `heatTrace_hasDerivAt`: `d/du θ_u(t) = t ∑_i λ_i(u) e^{-tλ_i(u)} ⟨e_i(u), M_Φ e_i(u)⟩_{A_u}`
  for every `u ∈ ℝ` (an honest derivative, no a.e.);
* `heatTrace_sub_eq_integral`: `θ_1(t) - θ_0(t) = ∫₀¹ (that) du`.

Method (no sorting of eigenvalues, no Kato theory):
* `TraceTaylor.trace_taylor`: for symmetric `A, B` with eigen-Hilbert bases and a function with a
  uniform second-order Taylor bound, `|∑g(b_j) - ∑g(a_i) - ∑g'(a_i)⟨e_i,(B-A)e_i⟩| ≤
  L ∑‖(B-A)e_i‖²` (double-sum over the overlap matrix `|⟨f_j, e_i⟩|²`);
  `TraceTaylor.trace_hasDerivAt` turns it into differentiability of spectral traces along an
  operator-norm differentiable family with Hilbert–Schmidt-small increments.
* The family: `T_u = B_u Y_u B_u` on the fixed space `E_A`, `B_u = M_{e^{uΦ/2}}`,
  `Y_u = (M_u + s∂̄*∂̄)⁻¹` (`s = t/2`), whose eigenbasis is the actual eigenbasis of `A_u`
  transported by the unitary `U_u = B_u ι_u⁻¹` with eigenvalues `ν = (1 + sλ)⁻¹`; the heat
  function in this variable is `g(ν) = e^{2-2/ν}` (`g(ν_i) = e^{-tλ_i}`), whose `g''` is bounded
  on `(0,1]`. The second resolvent identity gives operator-norm differentiability of `T_u` and
  Hilbert–Schmidt control of `T_{u+h} - T_u`; `∑ν_i² < ∞` follows from the repo's heat bound
  `∑e^{-τλ} ≤ C/τ` by a Laplace-transform argument; Hellmann–Feynman for `T_u` gives the
  integrand.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace ArithCoh.Archimedean.TraceTaylor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ι κ : Type*}

/-- Squared overlaps of two Hilbert bases. -/
def overlap (e : HilbertBasis ι ℂ E) (f : HilbertBasis κ ℂ E) (i : ι) (j : κ) : ℝ :=
  ‖⟪f j, e i⟫_ℂ‖ ^ 2

theorem hasSum_norm_inner_sq (f : HilbertBasis κ ℂ E) (x : E) :
    HasSum (fun j => ‖⟪f j, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have h := f.hasSum_inner_mul_inner x x
  have h2 := (Complex.reCLM.hasSum h)
  simp only [Complex.reCLM_apply] at h2
  convert h2 using 1
  · funext j
    rw [← inner_conj_symm, Complex.norm_conj, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  · rw [inner_self_eq_norm_sq_to_K]; norm_cast

theorem overlap_row (e : HilbertBasis ι ℂ E) (f : HilbertBasis κ ℂ E) (i : ι) :
    HasSum (fun j => overlap e f i j) 1 := by
  have h := hasSum_norm_inner_sq f (e i)
  rwa [e.orthonormal.norm_eq_one, one_pow] at h

theorem overlap_col (e : HilbertBasis ι ℂ E) (f : HilbertBasis κ ℂ E) (j : κ) :
    HasSum (fun i => overlap e f i j) 1 := by
  have h := hasSum_norm_inner_sq e (f j)
  rw [f.orthonormal.norm_eq_one, one_pow] at h
  convert h using 1
  funext i
  rw [overlap, ← inner_conj_symm, Complex.norm_conj]

theorem overlap_nonneg (e : HilbertBasis ι ℂ E) (f : HilbertBasis κ ℂ E) (i : ι) (j : κ) :
    0 ≤ overlap e f i j := sq_nonneg _

/-- `⟨f_j, B x - a x⟩ = (b_j - a) ⟨f_j, x⟩` for an eigenbasis `f` of a symmetric `B`. -/
theorem inner_eigen (f : HilbertBasis κ ℂ E) (B : E →L[ℂ] E) (b : κ → ℝ)
    (hBs : ∀ x y, ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ) (hB : ∀ j, B (f j) = (b j : ℂ) • f j)
    (j : κ) (x : E) (a : ℝ) :
    ⟪f j, B x - (a : ℂ) • x⟫_ℂ = ((b j - a : ℝ) : ℂ) * ⟪f j, x⟫_ℂ := by
  rw [inner_sub_right, ← hBs, hB, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  push_cast; ring

theorem overlap_row_eigen (e : HilbertBasis ι ℂ E) (f : HilbertBasis κ ℂ E)
    (B : E →L[ℂ] E) (b : κ → ℝ)
    (hBs : ∀ x y, ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ) (hB : ∀ j, B (f j) = (b j : ℂ) • f j) (i : ι) :
    HasSum (fun j => overlap e f i j * b j) ((⟪e i, B (e i)⟫_ℂ).re) := by
  have h := Complex.reCLM.hasSum (f.hasSum_inner_mul_inner (e i) (B (e i)))
  simp only [Complex.reCLM_apply] at h
  convert h using 1
  funext j
  have h1 : ⟪f j, B (e i)⟫_ℂ = (b j : ℂ) * ⟪f j, e i⟫_ℂ := by
    rw [← hBs, hB, inner_smul_left, Complex.conj_ofReal]
  rw [h1, ← inner_conj_symm (e i) (f j), mul_left_comm, Complex.conj_mul',
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, overlap, mul_comm]

theorem overlap_row_sq (e : HilbertBasis ι ℂ E) (f : HilbertBasis κ ℂ E)
    (A B : E →L[ℂ] E) (a : ι → ℝ) (b : κ → ℝ) (hA : ∀ i, A (e i) = (a i : ℂ) • e i)
    (hBs : ∀ x y, ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ) (hB : ∀ j, B (f j) = (b j : ℂ) • f j) (i : ι) :
    HasSum (fun j => overlap e f i j * (b j - a i) ^ 2) (‖(B - A) (e i)‖ ^ 2) := by
  have h := hasSum_norm_inner_sq f ((B - A) (e i))
  convert h using 1
  funext j
  have hx : (B - A) (e i) = B (e i) - (a i : ℂ) • e i := by
    rw [ContinuousLinearMap.sub_apply, hA]
  rw [hx, inner_eigen f B b hBs hB j (e i) (a i), norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, overlap, mul_comm]

theorem summable_overlap_mul (e : HilbertBasis ι ℂ E) (f : HilbertBasis κ ℂ E)
    (c : κ → ℝ) (hc : Summable (fun j => |c j|)) :
    Summable (Function.uncurry fun (i : ι) (j : κ) => overlap e f i j * c j) := by
  have hswap : Summable (fun p : κ × ι => overlap e f p.2 p.1 * |c p.1|) := by
    have hnn : (0 : κ × ι → ℝ) ≤ fun p : κ × ι => overlap e f p.2 p.1 * |c p.1| :=
      fun p => mul_nonneg (overlap_nonneg e f _ _) (abs_nonneg _)
    refine (summable_prod_of_nonneg hnn).2
      ⟨fun j => ((overlap_col e f j).mul_right |c j|).summable, ?_⟩
    have : (fun j => ∑' i, overlap e f i j * |c j|) = fun j => |c j| := by
      funext j; rw [((overlap_col e f j).mul_right _).tsum_eq, one_mul]
    rw [this]; exact hc
  have habs : Summable (fun p : ι × κ => overlap e f p.1 p.2 * |c p.2|) :=
    hswap.prod_symm
  refine habs.of_norm_bounded (fun p => ?_)
  change ‖overlap e f p.1 p.2 * c p.2‖ ≤ overlap e f p.1 p.2 * |c p.2|
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (overlap_nonneg e f _ _)]

theorem tsum_eq_tsum_overlap (e : HilbertBasis ι ℂ E) (f : HilbertBasis κ ℂ E)
    (c : κ → ℝ) (hc : Summable (fun j => |c j|)) :
    (∑' j, c j) = ∑' i, ∑' j, overlap e f i j * c j := by
  have hF := summable_overlap_mul e f c hc
  rw [← hF.tsum_comm]
  congr 1; funext j
  rw [((overlap_col e f j).mul_right (c j)).tsum_eq, one_mul]

/-- Per-row Taylor remainder. -/
theorem row_remainder (e : HilbertBasis ι ℂ E) (f : HilbertBasis κ ℂ E)
    (A B : E →L[ℂ] E) (a : ι → ℝ) (b : κ → ℝ) (hA : ∀ i, A (e i) = (a i : ℂ) • e i)
    (hBs : ∀ x y, ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ) (hB : ∀ j, B (f j) = (b j : ℂ) • f j)
    (g g' : ℝ → ℝ) (Lc : ℝ) (Dom : Set ℝ) (ha : ∀ i, a i ∈ Dom) (hb : ∀ j, b j ∈ Dom)
    (htaylor : ∀ x ∈ Dom, ∀ y ∈ Dom, |g y - g x - g' x * (y - x)| ≤ Lc * (y - x) ^ 2)
    (i : ι) (hrow : Summable (fun j => overlap e f i j * g (b j))) :
    |(∑' j, overlap e f i j * g (b j)) - g (a i) -
        g' (a i) * (⟪e i, (B - A) (e i)⟫_ℂ).re| ≤ Lc * ‖(B - A) (e i)‖ ^ 2 := by
  have hrow1 := overlap_row e f i
  have hrowB := overlap_row_eigen e f B b hBs hB i
  have hs : HasSum (fun j => overlap e f i j * (Lc * (b j - a i) ^ 2))
      (Lc * ‖(B - A) (e i)‖ ^ 2) := by
    have := (overlap_row_sq e f A B a b hA hBs hB i).mul_left Lc
    convert this using 1; funext j; ring
  have hle (j : κ) : ‖overlap e f i j * (g (b j) - g (a i) - g' (a i) * (b j - a i))‖ ≤
      overlap e f i j * (Lc * (b j - a i) ^ 2) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (overlap_nonneg e f _ _)]
    exact mul_le_mul_of_nonneg_left (htaylor _ (ha i) _ (hb j)) (overlap_nonneg e f _ _)
  have h := ((hrow.hasSum.sub (hrow1.mul_right (g (a i)))).sub
    ((hrowB.sub (hrow1.mul_right (a i))).mul_left (g' (a i))))
  have hre : (⟪e i, (B - A) (e i)⟫_ℂ).re = (⟪e i, B (e i)⟫_ℂ).re - 1 * a i := by
    rw [ContinuousLinearMap.sub_apply, inner_sub_right, hA, inner_smul_right,
      inner_self_eq_norm_sq_to_K, e.orthonormal.norm_eq_one]
    simp
  have heq : (∑' j, overlap e f i j * g (b j)) - g (a i) -
      g' (a i) * (⟪e i, (B - A) (e i)⟫_ℂ).re =
      ∑' j, overlap e f i j * (g (b j) - g (a i) - g' (a i) * (b j - a i)) := by
    rw [hre]
    have h2 := h.tsum_eq
    calc _ = (∑' j, overlap e f i j * g (b j)) - 1 * g (a i) -
          g' (a i) * ((⟪e i, B (e i)⟫_ℂ).re - 1 * a i) := by ring
      _ = _ := h2.symm
      _ = _ := by congr 1; funext j; ring
  rw [heq, ← Real.norm_eq_abs]
  exact (tsum_of_norm_bounded hs hle).trans_eq rfl

/-- **Second-order trace Taylor bound (eigenbasis form, no sorting of eigenvalues).**
For symmetric `A`, `B` with orthonormal eigen-Hilbert bases `(e_i, a_i)`, `(f_j, b_j)` and a
function with `|g y - g x - g' x (y - x)| ≤ L (y - x)²` on a set containing the spectra,
`|∑ g(b_j) - ∑ g(a_i) - ∑ g'(a_i) ⟨e_i, (B - A) e_i⟩| ≤ L ∑ ‖(B - A) e_i‖²`. -/
theorem trace_taylor (e : HilbertBasis ι ℂ E) (f : HilbertBasis κ ℂ E)
    (A B : E →L[ℂ] E) (a : ι → ℝ) (b : κ → ℝ)
    (hA : ∀ i, A (e i) = (a i : ℂ) • e i)
    (hBs : ∀ x y, ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ) (hB : ∀ j, B (f j) = (b j : ℂ) • f j)
    (g g' : ℝ → ℝ) (Lc : ℝ) (Dom : Set ℝ) (ha : ∀ i, a i ∈ Dom) (hb : ∀ j, b j ∈ Dom)
    (htaylor : ∀ x ∈ Dom, ∀ y ∈ Dom, |g y - g x - g' x * (y - x)| ≤ Lc * (y - x) ^ 2)
    (hgb : Summable (fun j => |g (b j)|)) (hga : Summable (fun i => g (a i)))
    (hg'a : Summable (fun i => |g' (a i)|))
    (hsq : Summable (fun i => ‖(B - A) (e i)‖ ^ 2)) :
    |(∑' j, g (b j)) - (∑' i, g (a i)) -
        ∑' i, g' (a i) * (⟪e i, (B - A) (e i)⟫_ℂ).re| ≤
      Lc * ∑' i, ‖(B - A) (e i)‖ ^ 2 := by
  have hF := summable_overlap_mul e f (fun j => g (b j)) hgb
  have hrows : Summable (fun i => ∑' j, overlap e f i j * g (b j)) := hF.prod
  have hD : Summable (fun i => g' (a i) * (⟪e i, (B - A) (e i)⟫_ℂ).re) := by
    refine Summable.of_norm_bounded (hg'a.mul_right ‖B - A‖) (fun i => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |(⟪e i, (B - A) (e i)⟫_ℂ).re| ≤ ‖⟪e i, (B - A) (e i)⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖e i‖ * ‖(B - A) (e i)‖ := norm_inner_le_norm _ _
      _ ≤ ‖e i‖ * (‖B - A‖ * ‖e i‖) := by gcongr; exact (B - A).le_opNorm _
      _ = ‖B - A‖ := by rw [e.orthonormal.norm_eq_one]; ring
  have heq : (∑' j, g (b j)) - (∑' i, g (a i)) -
      ∑' i, g' (a i) * (⟪e i, (B - A) (e i)⟫_ℂ).re =
      ∑' i, ((∑' j, overlap e f i j * g (b j)) - g (a i) -
        g' (a i) * (⟪e i, (B - A) (e i)⟫_ℂ).re) := by
    rw [tsum_eq_tsum_overlap e f (fun j => g (b j)) hgb, ← hrows.tsum_sub hga,
      ← (hrows.sub hga).tsum_sub hD]
  rw [heq, ← Real.norm_eq_abs]
  refine (tsum_of_norm_bounded (hsq.mul_left Lc).hasSum (fun i => ?_)).trans_eq
    (hsq.tsum_mul_left Lc)
  rw [Real.norm_eq_abs]
  exact row_remainder e f A B a b hA hBs hB g g' Lc Dom ha hb htaylor i (hF.prod_factor i)

/-- The first-order trace functional `X ↦ ∑ g'(a_i) Re⟨e_i, X e_i⟩`. -/
def traceDeriv (e : HilbertBasis ι ℂ E) (c : ι → ℝ) (X : E →L[ℂ] E) : ℝ :=
  ∑' i, c i * (⟪e i, X (e i)⟫_ℂ).re

theorem summable_traceDeriv (e : HilbertBasis ι ℂ E) (c : ι → ℝ) (hc : Summable (fun i => |c i|))
    (X : E →L[ℂ] E) : Summable (fun i => c i * (⟪e i, X (e i)⟫_ℂ).re) := by
  refine Summable.of_norm_bounded (hc.mul_right ‖X‖) (fun i => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc |(⟪e i, X (e i)⟫_ℂ).re| ≤ ‖⟪e i, X (e i)⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖e i‖ * ‖X (e i)‖ := norm_inner_le_norm _ _
    _ ≤ ‖e i‖ * (‖X‖ * ‖e i‖) := by gcongr; exact X.le_opNorm _
    _ = ‖X‖ := by rw [e.orthonormal.norm_eq_one]; ring

theorem abs_traceDeriv_le (e : HilbertBasis ι ℂ E) (c : ι → ℝ) (hc : Summable (fun i => |c i|))
    (X : E →L[ℂ] E) : |traceDeriv e c X| ≤ (∑' i, |c i|) * ‖X‖ := by
  rw [← Real.norm_eq_abs, ← tsum_mul_right]
  refine tsum_of_norm_bounded (hc.mul_right ‖X‖).hasSum (fun i => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc |(⟪e i, X (e i)⟫_ℂ).re| ≤ ‖⟪e i, X (e i)⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖e i‖ * ‖X (e i)‖ := norm_inner_le_norm _ _
    _ ≤ ‖e i‖ * (‖X‖ * ‖e i‖) := by gcongr; exact X.le_opNorm _
    _ = ‖X‖ := by rw [e.orthonormal.norm_eq_one]; ring

theorem traceDeriv_sub_smul (e : HilbertBasis ι ℂ E) (c : ι → ℝ) (hc : Summable (fun i => |c i|))
    (X Y : E →L[ℂ] E) (h : ℝ) :
    traceDeriv e c (X - (h : ℂ) • Y) = traceDeriv e c X - h * traceDeriv e c Y := by
  unfold traceDeriv
  rw [← tsum_mul_left, ← (summable_traceDeriv e c hc X).tsum_sub
    ((summable_traceDeriv e c hc Y).mul_left h)]
  congr 1; funext i
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, inner_sub_right,
    inner_smul_right, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  ring

/-- **Differentiability of a spectral trace along a family of symmetric operators.**
If `T` is differentiable at `u` in operator norm (`o(h)` form), `T(u)` has eigenbasis `(e, a)`,
every nearby `T(u+h)` has an eigenbasis with `Θ(u+h) = ∑ g(b_j)`, the differences are
Hilbert–Schmidt-small (`∑ ‖ΔT e_i‖² ≤ K h²`) and `g` has a uniform second-order Taylor
bound, then `Θ' (u) = ∑ g'(a_i) ⟨e_i, T' e_i⟩`. -/
theorem trace_hasDerivAt (T : ℝ → E →L[ℂ] E) (T' : E →L[ℂ] E) (u : ℝ) (Θ : ℝ → ℝ)
    (e : HilbertBasis ι ℂ E) (a : ι → ℝ) (hA : ∀ i, T u (e i) = (a i : ℂ) • e i)
    (g g' : ℝ → ℝ) (Lc K : ℝ) (Dom : Set ℝ) (ha : ∀ i, a i ∈ Dom)
    (htaylor : ∀ x ∈ Dom, ∀ y ∈ Dom, |g y - g x - g' x * (y - x)| ≤ Lc * (y - x) ^ 2)
    (hga : Summable (fun i => g (a i))) (hg'a : Summable (fun i => |g' (a i)|))
    (hΘu : Θ u = ∑' i, g (a i))
    (hnear : ∀ᶠ h in 𝓝 (0 : ℝ), ∃ (κ : Type) (f : HilbertBasis κ ℂ E) (b : κ → ℝ),
      (∀ x y, ⟪T (u + h) x, y⟫_ℂ = ⟪x, T (u + h) y⟫_ℂ) ∧
      (∀ j, T (u + h) (f j) = (b j : ℂ) • f j) ∧ (∀ j, b j ∈ Dom) ∧
      Summable (fun j => |g (b j)|) ∧ Θ (u + h) = ∑' j, g (b j))
    (hsq : ∀ᶠ h in 𝓝 (0 : ℝ), Summable (fun i => ‖(T (u + h) - T u) (e i)‖ ^ 2) ∧
      ∑' i, ‖(T (u + h) - T u) (e i)‖ ^ 2 ≤ K * h ^ 2)
    (hT : (fun h : ℝ => T (u + h) - T u - (h : ℂ) • T') =o[𝓝 0] (fun h : ℝ => h)) :
    HasDerivAt Θ (traceDeriv e (fun i => g' (a i)) T') u := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  set Dc := traceDeriv e (fun i => g' (a i))
  have h1 : (fun h : ℝ => Θ (u + h) - Θ u - Dc (T (u + h) - T u)) =O[𝓝 0]
      (fun h : ℝ => h ^ 2) := by
    refine Asymptotics.IsBigO.of_bound (|Lc| * |K|) ?_
    filter_upwards [hnear, hsq] with h hn hs
    obtain ⟨κ, f, b, hBs, hB, hb, hgb, hΘ⟩ := hn
    have ht := trace_taylor e f (T u) (T (u + h)) a b hA hBs hB g g' Lc Dom ha hb htaylor hgb
      hga hg'a hs.1
    rw [hΘ, hΘu, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)]
    refine ht.trans ?_
    calc Lc * ∑' i, ‖(T (u + h) - T u) (e i)‖ ^ 2
        ≤ |Lc| * ∑' i, ‖(T (u + h) - T u) (e i)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (tsum_nonneg fun _ => sq_nonneg _)
      _ ≤ |Lc| * (|K| * h ^ 2) :=
          mul_le_mul_of_nonneg_left (hs.2.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
            (sq_nonneg _))) (abs_nonneg _)
      _ = _ := by ring
  have h2 : (fun h : ℝ => Dc (T (u + h) - T u) - h * Dc T') =o[𝓝 0] (fun h : ℝ => h) := by
    have hb : (fun h : ℝ => Dc (T (u + h) - T u) - h * Dc T') =O[𝓝 0]
        (fun h : ℝ => T (u + h) - T u - (h : ℂ) • T') := by
      refine Asymptotics.IsBigO.of_bound (∑' i, |g' (a i)|) (Eventually.of_forall fun h => ?_)
      rw [← traceDeriv_sub_smul e _ hg'a, Real.norm_eq_abs]
      exact abs_traceDeriv_le e _ hg'a _
    exact hb.trans_isLittleO hT
  have h3 := (h1.trans_isLittleO (Asymptotics.isLittleO_pow_id one_lt_two)).add h2
  refine h3.congr_left (fun h => ?_)
  simp only [smul_eq_mul, Dc]
  ring

end ArithCoh.Archimedean.TraceTaylor

namespace ArithCoh.Archimedean.ConformalHeat

/-- The heat function in the resolvent variable `ν = (1 + (t/2) λ)⁻¹`: `g(ν) = e^{2 - 2/ν}`. -/
def heatG (ν : ℝ) : ℝ := Real.exp (2 - 2 / ν)
def heatG' (ν : ℝ) : ℝ := 2 / ν ^ 2 * Real.exp (2 - 2 / ν)
def heatG'' (ν : ℝ) : ℝ := (4 / ν ^ 4 - 4 / ν ^ 3) * Real.exp (2 - 2 / ν)

theorem hasDerivAt_heatG {x : ℝ} (hx : 0 < x) : HasDerivAt heatG (heatG' x) x := by
  have h1 : HasDerivAt (fun y : ℝ => 2 - 2 / y) (2 / x ^ 2) x := by
    have := ((hasDerivAt_id x).inv hx.ne').const_mul 2
    have h := (hasDerivAt_const x (2 : ℝ)).sub this
    convert h using 1
    simp only [id]; field_simp; ring
  have := h1.exp
  unfold heatG heatG'
  convert this using 1; ring

theorem hasDerivAt_heatG' {x : ℝ} (hx : 0 < x) : HasDerivAt heatG' (heatG'' x) x := by
  have h1 : HasDerivAt (fun y : ℝ => 2 - 2 / y) (2 / x ^ 2) x := by
    have := ((hasDerivAt_id x).inv hx.ne').const_mul 2
    have h := (hasDerivAt_const x (2 : ℝ)).sub this
    convert h using 1
    simp only [id]; field_simp; ring
  have h2 : HasDerivAt (fun y : ℝ => 2 / y ^ 2) (-(4 / x ^ 3)) x := by
    have := ((hasDerivAt_pow 2 x).inv (pow_ne_zero 2 hx.ne')).const_mul 2
    convert this using 1
    field_simp; ring
  have := h2.mul h1.exp
  unfold heatG' heatG''
  convert this using 1
  field_simp
  ring

theorem pow_four_mul_exp_neg_le {y : ℝ} (hy : 0 ≤ y) : y ^ 4 * Real.exp (-(2 * y)) ≤ 3 / 2 := by
  have h := Real.pow_div_factorial_le_exp (2 * y) (by positivity) 4
  have hf : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hf] at h
  have he := Real.exp_pos (2 * y)
  rw [Real.exp_neg]
  rw [mul_inv_le_iff₀ he]
  nlinarith

theorem exp_two_le : Real.exp 2 ≤ 8 := by
  have h := Real.exp_one_lt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [this]; nlinarith [Real.exp_pos 1]

theorem abs_heatG''_le {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) : |heatG'' x| ≤ 48 := by
  obtain ⟨hx0, hx1⟩ := hx
  set y := x⁻¹ with hy
  have hy1 : 1 ≤ y := one_le_inv₀ hx0 |>.mpr hx1
  have hxy : x = y⁻¹ := by rw [hy, inv_inv]
  have hval : heatG'' x = 4 * (y ^ 3 * (y - 1)) * Real.exp 2 * Real.exp (-(2 * y)) := by
    unfold heatG''
    rw [hxy, show (2 : ℝ) - 2 / y⁻¹ = 2 + -(2 * y) by field_simp; ring, Real.exp_add]
    field_simp
    try ring
  have hnn : 0 ≤ 4 * (y ^ 3 * (y - 1)) * Real.exp 2 * Real.exp (-(2 * y)) := by
    have : 0 ≤ y - 1 := by linarith
    positivity
  rw [hval, abs_of_nonneg hnn]
  have h1 : y ^ 3 * (y - 1) ≤ y ^ 4 := by nlinarith [pow_pos (by linarith : (0:ℝ) < y) 3]
  have h2 := pow_four_mul_exp_neg_le (by linarith : (0 : ℝ) ≤ y)
  have h3 := exp_two_le
  have hep := Real.exp_pos (-(2 * y))
  have h4 : y ^ 3 * (y - 1) * Real.exp (-(2 * y)) ≤ 3 / 2 :=
    (mul_le_mul_of_nonneg_right h1 hep.le).trans h2
  have h5 : 0 ≤ y ^ 3 * (y - 1) * Real.exp (-(2 * y)) := by
    have : 0 ≤ y - 1 := by linarith
    positivity
  nlinarith [Real.exp_pos 2]

theorem heatG'_le {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) : 0 ≤ heatG' x ∧ heatG' x ≤ 24 * x ^ 2 := by
  obtain ⟨hx0, hx1⟩ := hx
  refine ⟨by unfold heatG'; positivity, ?_⟩
  set y := x⁻¹ with hy
  have hy1 : 1 ≤ y := one_le_inv₀ hx0 |>.mpr hx1
  have hxy : x = y⁻¹ := by rw [hy, inv_inv]
  have hval : heatG' x = 2 * y ^ 2 * Real.exp 2 * Real.exp (-(2 * y)) := by
    unfold heatG'
    rw [hxy, show (2 : ℝ) - 2 / y⁻¹ = 2 + -(2 * y) by field_simp; ring, Real.exp_add]
    field_simp
  have h2 := pow_four_mul_exp_neg_le (by linarith : (0 : ℝ) ≤ y)
  have h3 := exp_two_le
  have hy0 : 0 < y := by linarith
  have hx2 : x ^ 2 = (y ^ 2)⁻¹ := by rw [hxy, inv_pow]
  rw [hval, hx2, le_mul_inv_iff₀ (by positivity)]
  have hep := Real.exp_pos (-(2 * y))
  calc 2 * y ^ 2 * Real.exp 2 * Real.exp (-(2 * y)) * y ^ 2
      = 2 * Real.exp 2 * (y ^ 4 * Real.exp (-(2 * y))) := by ring
    _ ≤ 2 * 8 * (3 / 2) := by
        gcongr
    _ ≤ 24 := by norm_num

/-- Uniform second-order Taylor bound for `heatG` on `(0, 1]`. -/
theorem heatG_taylor : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Ioc (0 : ℝ) 1,
    |heatG y - heatG x - heatG' x * (y - x)| ≤ 48 * (y - x) ^ 2 := by
  intro x hx y hy
  have hconv : Convex ℝ (Ioc (0 : ℝ) 1) := convex_Ioc 0 1
  -- `heatG'` is 48-Lipschitz on `(0,1]`
  have hlip : ∀ z ∈ Ioc (0 : ℝ) 1, |heatG' z - heatG' x| ≤ 48 * |z - x| := by
    intro z hz
    have := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := heatG') (f' := heatG'') (C := 48)
      (fun w hw => (hasDerivAt_heatG' hw.1).hasDerivWithinAt)
      (fun w hw => by rw [Real.norm_eq_abs]; exact abs_heatG''_le hw) hx hz
    simpa [Real.norm_eq_abs] using this
  -- apply the mean value bound to `φ z = g z - g x - g' x (z - x)` on `uIcc x y`
  have hsub : uIcc x y ⊆ Ioc (0 : ℝ) 1 := Set.ordConnected_Ioc.uIcc_subset hx hy
  have hφ := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => heatG z - heatG x - heatG' x * (z - x))
    (f' := fun z => heatG' z - heatG' x) (C := 48 * |y - x|)
    (fun w hw => by
      have hw' := hsub hw
      have := ((hasDerivAt_heatG hw'.1).sub_const (heatG x)).sub
        (((hasDerivAt_id w).sub_const x).const_mul (heatG' x))
      simpa using this.hasDerivWithinAt)
    (fun w hw => by
      rw [Real.norm_eq_abs]
      refine (hlip w (hsub hw)).trans ?_
      exact mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hw) (by norm_num))
    left_mem_uIcc right_mem_uIcc
  simp only [sub_self, mul_zero, sub_zero, Real.norm_eq_abs] at hφ
  calc _ ≤ 48 * |y - x| * |y - x| := hφ
    _ = 48 * (y - x) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- The resolvent variable: `heatG ((1 + (t/2) λ)⁻¹) = e^{-tλ}`. -/
theorem heatG_resolvent (t lam : ℝ) (h : 0 < 1 + t / 2 * lam) :
    heatG (1 + t / 2 * lam)⁻¹ = Real.exp (-t * lam) := by
  unfold heatG
  congr 1
  field_simp
  ring

theorem heatG'_resolvent (t lam : ℝ) (h : 0 < 1 + t / 2 * lam) :
    heatG' (1 + t / 2 * lam)⁻¹ * ((1 + t / 2 * lam)⁻¹ * (1 - (1 + t / 2 * lam)⁻¹)) =
      t * lam * Real.exp (-t * lam) := by
  have he : (2 : ℝ) - 2 / (1 + t / 2 * lam)⁻¹ = -t * lam := by
    rw [div_inv_eq_mul]; ring
  unfold heatG'
  rw [he]
  have ha : (1 + t / 2 * lam) ≠ 0 := h.ne'
  have ha2 : (2 + t * lam) ≠ 0 := by
    have : 0 < 2 + t * lam := by linarith
    exact this.ne'
  rw [inv_pow, div_inv_eq_mul]
  field_simp
  ring

open MeasureTheory in
theorem integrableOn_mul_exp_neg : IntegrableOn (fun r : ℝ => r * Real.exp (-r)) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := 2) (by norm_num)
  refine h.congr_fun (fun r hr => ?_) measurableSet_Ioi
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  ring

open MeasureTheory in
/-- `(1 + a)⁻² = ∫₀^∞ r e^{-(1+a) r} dr`. -/
theorem inv_sq_eq_integral {a : ℝ} (ha : 0 ≤ a) :
    ((1 + a) ^ 2)⁻¹ = ∫ r in Ioi (0 : ℝ), r * Real.exp (-r) * Real.exp (-(r * a)) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 1 + a) (by norm_num)
    (by linarith)
  rw [Real.Gamma_two, mul_one] at h
  rw [show ((1 + a) ^ 2)⁻¹ = (1 / (1 + a)) ^ (2 : ℝ) by
    rw [Real.rpow_two, one_div, inv_pow], ← h]
  refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  rw [mul_assoc, ← Real.exp_add]
  congr 2; ring

open MeasureTheory in
/-- **Polynomial summability from a heat bound**: if `∑ e^{-τ λ_i} ≤ C/τ` for small `τ`, then
`∑ (1 + c λ_i)⁻² < ∞`. -/
theorem summable_inv_sq_of_heat {ι : Type*} (lam : ι → ℝ) (hl : ∀ i, 0 ≤ lam i) (C τ₀ : ℝ)
    (hτ₀ : 0 < τ₀) (hsum : ∀ τ > 0, Summable (fun i => Real.exp (-τ * lam i)))
    (hbound : ∀ τ > 0, τ ≤ τ₀ → ∑' i, Real.exp (-τ * lam i) ≤ C / τ) {c : ℝ} (hc : 0 < c) :
    Summable (fun i => ((1 + c * lam i) ^ 2)⁻¹) := by
  have hC : 0 ≤ C := by
    have h := hbound τ₀ hτ₀ le_rfl
    have : 0 ≤ ∑' i, Real.exp (-τ₀ * lam i) := tsum_nonneg fun _ => (Real.exp_pos _).le
    have h2 := this.trans h
    rwa [le_div_iff₀ hτ₀, zero_mul] at h2
  -- a uniform majorant `θ(τ) ≤ C/τ + C/τ₀`
  have hθ : ∀ τ > 0, ∑' i, Real.exp (-τ * lam i) ≤ C / τ + C / τ₀ := by
    intro τ hτ
    by_cases h : τ ≤ τ₀
    · have := hbound τ hτ h
      have : 0 ≤ C / τ₀ := div_nonneg hC hτ₀.le
      linarith
    · push_neg at h
      have hmono : ∑' i, Real.exp (-τ * lam i) ≤ ∑' i, Real.exp (-τ₀ * lam i) :=
        (hsum τ hτ).tsum_le_tsum (fun i => by
          rw [Real.exp_le_exp]; nlinarith [hl i]) (hsum τ₀ hτ₀)
      have := hbound τ₀ hτ₀ le_rfl
      have : 0 ≤ C / τ := div_nonneg hC hτ.le
      linarith
  refine summable_of_sum_le (fun i => by positivity) (c := C / c + C / τ₀) (fun F => ?_)
  have hint (i : ι) : IntegrableOn (fun r : ℝ => r * Real.exp (-r) * Real.exp (-(r * (c * lam i))))
      (Ioi 0) := by
    refine integrableOn_mul_exp_neg.mono' ?_ ?_
    · exact ((continuous_id.mul (Real.continuous_exp.comp continuous_neg)).mul
        (Real.continuous_exp.comp (continuous_neg.comp (continuous_id.mul continuous_const))))
        |>.aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun r hr => ?_)
      have hr0 : 0 ≤ r := le_of_lt hr
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have : Real.exp (-(r * (c * lam i))) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_nonpos]; exact mul_nonneg hr0 (mul_nonneg hc.le (hl i))
      calc r * Real.exp (-r) * Real.exp (-(r * (c * lam i))) ≤ r * Real.exp (-r) * 1 :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := mul_one _
  calc ∑ i ∈ F, ((1 + c * lam i) ^ 2)⁻¹
      = ∑ i ∈ F, ∫ r in Ioi (0 : ℝ), r * Real.exp (-r) * Real.exp (-(r * (c * lam i))) := by
        refine Finset.sum_congr rfl fun i _ => inv_sq_eq_integral (mul_nonneg hc.le (hl i))
    _ = ∫ r in Ioi (0 : ℝ), ∑ i ∈ F, r * Real.exp (-r) * Real.exp (-(r * (c * lam i))) :=
        (integral_finset_sum F (fun i _ => hint i)).symm
    _ ≤ ∫ r in Ioi (0 : ℝ), (C / c * Real.exp (-r) + C / τ₀ * (r * Real.exp (-r))) := by
        refine setIntegral_mono_on (integrable_finset_sum F (fun i _ => hint i))
          (((integrableOn_exp_neg_Ioi 0).const_mul (C / c)).add
            (integrableOn_mul_exp_neg.const_mul (C / τ₀))) measurableSet_Ioi (fun r hr => ?_)
        have hr0 : 0 < r := hr
        rw [← Finset.mul_sum]
        have hF : ∑ i ∈ F, Real.exp (-(r * (c * lam i))) ≤ C / (r * c) + C / τ₀ := by
          have h1 : ∑ i ∈ F, Real.exp (-(r * (c * lam i))) ≤ ∑' i, Real.exp (-(r * c) * lam i) := by
            have := (hsum (r * c) (mul_pos hr0 hc)).sum_le_tsum F (fun i _ => (Real.exp_pos _).le)
            refine le_trans (le_of_eq ?_) this
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 1; ring
          exact h1.trans (hθ (r * c) (mul_pos hr0 hc))
        calc r * Real.exp (-r) * ∑ i ∈ F, Real.exp (-(r * (c * lam i)))
            ≤ r * Real.exp (-r) * (C / (r * c) + C / τ₀) :=
              mul_le_mul_of_nonneg_left hF (by positivity)
          _ = C / c * Real.exp (-r) + C / τ₀ * (r * Real.exp (-r)) := by
              field_simp
    _ = C / c + C / τ₀ := by
        rw [integral_add ((integrableOn_exp_neg_Ioi 0).const_mul (C / c))
          (integrableOn_mul_exp_neg.const_mul (C / τ₀)), integral_const_mul, integral_const_mul,
          integral_exp_neg_Ioi_zero]
        have h2 := inv_sq_eq_integral (a := 0) le_rfl
        simp only [add_zero, one_pow, inv_one, mul_zero, neg_zero, Real.exp_zero, mul_one] at h2
        rw [← h2]
        ring

end ArithCoh.Archimedean.ConformalHeat

namespace ArithCoh.Archimedean.ConformalHeat

section SquareSums
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ι : Type*} (e : HilbertBasis ι ℂ E)

/-- Basis square sum `∑ ‖X e_i‖²`. -/
def sqSum (X : E →L[ℂ] E) : ℝ := ∑' i, ‖X (e i)‖ ^ 2

theorem sqSum_comp_left (P Z : E →L[ℂ] E) (hZ : Summable (fun i => ‖Z (e i)‖ ^ 2)) :
    Summable (fun i => ‖(P.comp Z) (e i)‖ ^ 2) ∧ sqSum e (P.comp Z) ≤ ‖P‖ ^ 2 * sqSum e Z :=
  summable_norm_sq_continuousLinearMap_apply P (fun i => Z (e i)) hZ

theorem sqSum_comp_right (Z Q : E →L[ℂ] E) (hZ : Summable (fun i => ‖Z (e i)‖ ^ 2)) :
    Summable (fun i => ‖(Z.comp Q) (e i)‖ ^ 2) ∧ sqSum e (Z.comp Q) ≤ ‖Q‖ ^ 2 * sqSum e Z :=
  complexHilbertBasis_comp_right_square_sum e e e Z Q hZ

theorem sqSum_add (X Y : E →L[ℂ] E) (hX : Summable (fun i => ‖X (e i)‖ ^ 2))
    (hY : Summable (fun i => ‖Y (e i)‖ ^ 2)) :
    Summable (fun i => ‖(X + Y) (e i)‖ ^ 2) ∧ sqSum e (X + Y) ≤ 2 * sqSum e X + 2 * sqSum e Y := by
  have hb (i : ι) : ‖(X + Y) (e i)‖ ^ 2 ≤ 2 * ‖X (e i)‖ ^ 2 + 2 * ‖Y (e i)‖ ^ 2 := by
    rw [ContinuousLinearMap.add_apply]
    nlinarith [norm_add_le (X (e i)) (Y (e i)), norm_nonneg (X (e i) + Y (e i)),
      norm_nonneg (X (e i)), norm_nonneg (Y (e i)), sq_nonneg (‖X (e i)‖ - ‖Y (e i)‖)]
  have hs : Summable (fun i => 2 * ‖X (e i)‖ ^ 2 + 2 * ‖Y (e i)‖ ^ 2) :=
    (hX.mul_left 2).add (hY.mul_left 2)
  have hsum := Summable.of_nonneg_of_le (fun i => sq_nonneg _) hb hs
  refine ⟨hsum, ?_⟩
  unfold sqSum
  calc _ ≤ ∑' i, (2 * ‖X (e i)‖ ^ 2 + 2 * ‖Y (e i)‖ ^ 2) := hsum.tsum_le_tsum hb hs
    _ = _ := by
      rw [(hX.mul_left 2).tsum_add (hY.mul_left 2), tsum_mul_left, tsum_mul_left]
end SquareSums

section Scaled
variable {E G F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (J : G →L[ℂ] E) (D : G →L[ℂ] F)

/-- The graph operator of the form `⟨M J w, J v⟩ + s ⟨D w, D v⟩`. -/
def aS (M : E →L[ℂ] E) (s : ℝ) : G →L[ℂ] G :=
  (J.adjoint).comp (M.comp J) + (s : ℂ) • ((D.adjoint).comp D)

/-- `Y = J (aS M s)⁻¹ J†`, the scaled weak Green operator, i.e. `(M + s ∂̄*∂̄)⁻¹`. -/
def yS (M : E →L[ℂ] E) (s : ℝ) : E →L[ℂ] E :=
  J.comp ((Ring.inverse (aS J D M s)).comp J.adjoint)

theorem inner_aS (M : E →L[ℂ] E) (s : ℝ) (w v : G) :
    ⟪aS J D M s w, v⟫_ℂ = ⟪M (J w), J v⟫_ℂ + (s : ℂ) * ⟪D w, D v⟫_ℂ := by
  simp only [aS, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
    inner_smul_left, Complex.conj_ofReal]

theorem aS_symm (M : E →L[ℂ] E) (hM : ∀ x y, ⟪M x, y⟫_ℂ = ⟪x, M y⟫_ℂ) (s : ℝ) (w v : G) :
    ⟪aS J D M s w, v⟫_ℂ = ⟪w, aS J D M s v⟫_ℂ := by
  rw [← inner_conj_symm w, inner_aS, inner_aS, map_add, map_mul, inner_conj_symm,
    inner_conj_symm, Complex.conj_ofReal, hM]

variable {J D}

theorem aS_lower (hG : ∀ w v : G, ⟪w, v⟫_ℂ = ⟪J w, J v⟫_ℂ + ⟪D w, D v⟫_ℂ)
    (M : E →L[ℂ] E) {c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hlow : ∀ x, c * ‖x‖ ^ 2 ≤ (⟪M x, x⟫_ℂ).re) (w : G) :
    min c s * ‖w‖ ^ 2 ≤ (⟪aS J D M s w, w⟫_ℂ).re := by
  have hx : ‖w‖ ^ 2 = ‖J w‖ ^ 2 + ‖D w‖ ^ 2 := by
    have h := congrArg Complex.re (hG w w)
    simp only [inner_self_eq_norm_sq_to_K, Complex.add_re] at h
    exact_mod_cast h
  have h1 := hlow (J w)
  have h2 : ((s : ℂ) * ⟪D w, D w⟫_ℂ).re = s * ‖D w‖ ^ 2 := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    exact inner_self_eq_norm_sq (𝕜 := ℂ) (D w)
  rw [inner_aS, Complex.add_re, h2, hx]
  have hm1 : min c s ≤ c := min_le_left _ _
  have hm2 : min c s ≤ s := min_le_right _ _
  nlinarith [sq_nonneg ‖J w‖, sq_nonneg ‖D w‖]

theorem isUnit_aS (hG : ∀ w v : G, ⟪w, v⟫_ℂ = ⟪J w, J v⟫_ℂ + ⟪D w, D v⟫_ℂ)
    (M : E →L[ℂ] E) {c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hlow : ∀ x, c * ‖x‖ ^ 2 ≤ (⟪M x, x⟫_ℂ).re) : IsUnit (aS J D M s) := by
  have hk : 0 < min c s := lt_min hc hs
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map (aS J D M s)
    (c := ⟨min c s, hk.le⟩) (by exact_mod_cast hk) fun x => ?_
  calc ‖x‖ ^ 2 * (⟨min c s, hk.le⟩ : NNReal) = min c s * ‖x‖ ^ 2 := by
        push_cast; ring
    _ ≤ (⟪aS J D M s x, x⟫_ℂ).re := aS_lower hG M hc hs hlow x
    _ ≤ ‖⟪aS J D M s x, x⟫_ℂ‖ := Complex.re_le_norm _

theorem norm_inverse_aS_le (hG : ∀ w v : G, ⟪w, v⟫_ℂ = ⟪J w, J v⟫_ℂ + ⟪D w, D v⟫_ℂ)
    (M : E →L[ℂ] E) {c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hlow : ∀ x, c * ‖x‖ ^ 2 ≤ (⟪M x, x⟫_ℂ).re) :
    ‖Ring.inverse (aS J D M s)‖ ≤ (min c s)⁻¹ := by
  have hk : 0 < min c s := lt_min hc hs
  have hunit := isUnit_aS hG M hc hs hlow
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hk.le) fun y => ?_
  set w := Ring.inverse (aS J D M s) y
  have hy : aS J D M s w = y :=
    congrArg (fun T : G →L[ℂ] G => T y) (Ring.mul_inverse_cancel _ hunit)
  have h1 := aS_lower hG M hc hs hlow w
  rw [hy] at h1
  have h2 : (⟪y, w⟫_ℂ).re ≤ ‖y‖ * ‖w‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  rw [le_inv_mul_iff₀ hk]
  by_cases hw : ‖w‖ = 0
  · rw [hw, mul_zero]; exact norm_nonneg _
  · have hwpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw)
    have : min c s * ‖w‖ ^ 2 ≤ ‖y‖ * ‖w‖ := h1.trans h2
    nlinarith

/-- The scaled Green operator is symmetric. -/
theorem yS_symm (hG : ∀ w v : G, ⟪w, v⟫_ℂ = ⟪J w, J v⟫_ℂ + ⟪D w, D v⟫_ℂ)
    (M : E →L[ℂ] E) (hM : ∀ x y, ⟪M x, y⟫_ℂ = ⟪x, M y⟫_ℂ) (s : ℝ)
    (hunit : IsUnit (aS J D M s)) (a b : E) :
    ⟪yS J D M s a, b⟫_ℂ = ⟪a, yS J D M s b⟫_ℂ := by
  set X := Ring.inverse (aS J D M s)
  have hAX (p : G) : aS J D M s (X p) = p :=
    congrArg (fun T : G →L[ℂ] G => T p) (Ring.mul_inverse_cancel _ hunit)
  have hXs (p q : G) : ⟪X p, q⟫_ℂ = ⟪p, X q⟫_ℂ := by
    conv_lhs => rw [← hAX q]
    rw [← aS_symm J D M hM s, hAX]
  change ⟪J (X (J.adjoint a)), b⟫_ℂ = ⟪a, J (X (J.adjoint b))⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right, hXs, ContinuousLinearMap.adjoint_inner_left]

theorem norm_yS_le (hG : ∀ w v : G, ⟪w, v⟫_ℂ = ⟪J w, J v⟫_ℂ + ⟪D w, D v⟫_ℂ)
    (M : E →L[ℂ] E) {c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hlow : ∀ x, c * ‖x‖ ^ 2 ≤ (⟪M x, x⟫_ℂ).re) :
    ‖yS J D M s‖ ≤ ‖J‖ * ((min c s)⁻¹ * ‖J.adjoint‖) := by
  unfold yS
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  gcongr
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  gcongr
  exact norm_inverse_aS_le hG M hc hs hlow

/-- **Second resolvent identity** `Y₂ - Y₁ = -Y₂ (M₂ - M₁) Y₁`. -/
theorem yS_sub (M₁ M₂ : E →L[ℂ] E) (s : ℝ) (h₁ : IsUnit (aS J D M₁ s))
    (h₂ : IsUnit (aS J D M₂ s)) :
    yS J D M₂ s - yS J D M₁ s = -((yS J D M₂ s).comp ((M₂ - M₁).comp (yS J D M₁ s))) := by
  have hX : Ring.inverse (aS J D M₂ s) - Ring.inverse (aS J D M₁ s) =
      -(Ring.inverse (aS J D M₂ s) * (aS J D M₂ s - aS J D M₁ s) *
        Ring.inverse (aS J D M₁ s)) := by
    rw [mul_sub, sub_mul, Ring.inverse_mul_cancel _ h₂, one_mul, mul_assoc,
      Ring.mul_inverse_cancel _ h₁, mul_one]
    abel
  have hA : aS J D M₂ s - aS J D M₁ s = (J.adjoint).comp ((M₂ - M₁).comp J) := by
    simp only [aS]
    rw [add_sub_add_right_eq_sub, ← ContinuousLinearMap.comp_sub,
      ← ContinuousLinearMap.sub_comp]
  apply ContinuousLinearMap.ext
  intro x
  have := congrArg (fun T : G →L[ℂ] G => J (T (J.adjoint x))) hX
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.mul_apply, hA, ContinuousLinearMap.comp_apply, map_sub, map_neg] at this
  simp only [yS, ContinuousLinearMap.sub_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.comp_apply]
  rw [this]
  simp only [map_sub]

/-- From a weak eigen-solution of the unit-`s` problem to an eigenvector of the scaled
Green operator: if `J w = μ x` and `⟨M J w, J v⟩ + ⟨D w, D v⟩ = ⟨M x, J v⟩`, then
`Y_s M x = μ/(μ + s(1-μ)) x`. -/
theorem yS_eigen (M : E →L[ℂ] E) (s : ℝ) (hunit : IsUnit (aS J D M s)) (x : E) (w : G) (μ : ℝ)
    (hpos : 0 < μ + s * (1 - μ)) (hJw : J w = (μ : ℂ) • x)
    (hweak : ∀ v, ⟪M (J w), J v⟫_ℂ + ⟪D w, D v⟫_ℂ = ⟪M x, J v⟫_ℂ) :
    yS J D M s (M x) = ((μ / (μ + s * (1 - μ)) : ℝ) : ℂ) • x := by
  set c : ℝ := (μ + s * (1 - μ))⁻¹
  have hMJ (v : G) : ⟪M (J w), J v⟫_ℂ = (μ : ℂ) * ⟪M x, J v⟫_ℂ := by
    rw [hJw, map_smul, inner_smul_left, Complex.conj_ofReal]
  have hD (v : G) : ⟪D w, D v⟫_ℂ = ((1 - μ : ℝ) : ℂ) * ⟪M x, J v⟫_ℂ := by
    have := hweak v
    rw [hMJ] at this
    push_cast
    linear_combination this
  have heq : aS J D M s ((c : ℂ) • w) = J.adjoint (M x) := by
    apply ext_inner_right ℂ
    intro v
    rw [map_smul, inner_smul_left, inner_aS, hMJ, hD, ContinuousLinearMap.adjoint_inner_left,
      Complex.conj_ofReal]
    have hc : (c : ℂ) * ((μ : ℂ) + (s : ℂ) * ((1 - μ : ℝ) : ℂ)) = 1 := by
      have : ((μ + s * (1 - μ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      simp only [c]
      push_cast at this ⊢
      field_simp
    linear_combination (⟪M x, J v⟫_ℂ) * hc
  have hw : (c : ℂ) • w = Ring.inverse (aS J D M s) (J.adjoint (M x)) := by
    rw [← heq]
    exact (congrArg (fun T : G →L[ℂ] G => T ((c : ℂ) • w))
      (Ring.inverse_mul_cancel _ hunit)).symm
  change J (Ring.inverse (aS J D M s) (J.adjoint (M x))) = _
  rw [← hw, map_smul, hJw, smul_smul]
  congr 1
  simp only [c]
  push_cast
  field_simp

end Scaled

section Family
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Differentiability of a resolvent-type family from the second resolvent identity. -/
theorem hasDerivAt_of_resolvent_identity (Mf Y : ℝ → E →L[ℂ] E) (M' : E →L[ℂ] E) (u K : ℝ)
    (hM : HasDerivAt Mf M' u)
    (hYid : ∀ v, Y v - Y u = -(Y v * (Mf v - Mf u) * Y u))
    (hYb : ∀ᶠ v in 𝓝 u, ‖Y v‖ ≤ K) :
    HasDerivAt Y (-(Y u * M' * Y u)) u := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hMo := hasDerivAt_iff_isLittleO_nhds_zero.mp hM
  have hYb' : ∀ᶠ h in 𝓝 (0 : ℝ), ‖Y (u + h)‖ ≤ K := by
    have ht : Tendsto (fun h : ℝ => u + h) (𝓝 0) (𝓝 u) := by
      simpa using (tendsto_const_nhds (x := u)).add (tendsto_id (x := 𝓝 (0 : ℝ)))
    exact ht.eventually hYb
  have hMc : Tendsto (fun h : ℝ => Mf (u + h) - Mf u) (𝓝 0) (𝓝 0) := by
    have hc := hM.continuousAt.tendsto
    have ht : Tendsto (fun h : ℝ => u + h) (𝓝 0) (𝓝 u) := by
      simpa using (tendsto_const_nhds (x := u)).add (tendsto_id (x := 𝓝 (0 : ℝ)))
    simpa using (hc.comp ht).sub_const (Mf u)
  have hYc : Tendsto (fun h : ℝ => Y (u + h) - Y u) (𝓝 0) (𝓝 0) := by
    have hbound : ∀ᶠ h in 𝓝 (0 : ℝ), ‖Y (u + h) - Y u‖ ≤ K * ‖Mf (u + h) - Mf u‖ * ‖Y u‖ := by
      filter_upwards [hYb'] with h hh
      rw [hYid, norm_neg]
      calc ‖Y (u + h) * (Mf (u + h) - Mf u) * Y u‖
          ≤ ‖Y (u + h)‖ * ‖Mf (u + h) - Mf u‖ * ‖Y u‖ := by
            refine (norm_mul_le _ _).trans ?_
            gcongr
            exact norm_mul_le _ _
        _ ≤ K * ‖Mf (u + h) - Mf u‖ * ‖Y u‖ := by gcongr
    have hlim : Tendsto (fun h : ℝ => K * ‖Mf (u + h) - Mf u‖ * ‖Y u‖) (𝓝 0) (𝓝 0) := by
      have := ((hMc.norm).const_mul K).mul_const ‖Y u‖
      simpa using this
    exact squeeze_zero_norm' hbound hlim
  have h1 : (fun h : ℝ => Y (u + h) * (Mf (u + h) - Mf u - h • M') * Y u) =o[𝓝 0]
      (fun h : ℝ => h) := by
    refine (Asymptotics.IsBigO.trans_isLittleO ?_ hMo)
    refine Asymptotics.IsBigO.of_bound (K * ‖Y u‖) ?_
    filter_upwards [hYb'] with h hh
    calc ‖Y (u + h) * (Mf (u + h) - Mf u - h • M') * Y u‖
        ≤ ‖Y (u + h)‖ * ‖Mf (u + h) - Mf u - h • M'‖ * ‖Y u‖ := by
          refine (norm_mul_le _ _).trans ?_
          gcongr
          exact norm_mul_le _ _
      _ ≤ K * ‖Mf (u + h) - Mf u - h • M'‖ * ‖Y u‖ := by gcongr
      _ = K * ‖Y u‖ * ‖Mf (u + h) - Mf u - h • M'‖ := by ring
  have h2 : (fun h : ℝ => h • ((Y (u + h) - Y u) * M' * Y u)) =o[𝓝 0] (fun h : ℝ => h) := by
    have hX : (fun h : ℝ => (Y (u + h) - Y u) * M' * Y u) =o[𝓝 0] (fun _ : ℝ => (1 : ℝ)) := by
      rw [Asymptotics.isLittleO_one_iff]
      have := (hYc.mul_const M').mul_const (Y u)
      simpa using this
    have := (Asymptotics.isBigO_refl (fun h : ℝ => h) (𝓝 0)).smul_isLittleO hX
    simpa using this
  refine ((h1.neg_left).sub h2).congr_left (fun h => ?_)
  have hid := hYid (u + h)
  simp only [smul_sub, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_neg]
  rw [show Y (u + h) - Y u = -(Y (u + h) * (Mf (u + h) - Mf u) * Y u) from hid]
  simp only [mul_sub, sub_mul, neg_mul, smul_mul_assoc]
  abel

/-- Hellmann–Feynman for the symmetrized family `T = B Y B` with `M = B²`, `B' = Ψ B`,
`M' = 2 Ψ M`: at an eigenvector `T f = ν f`, `⟨f, T' f⟩ = 2 ν (1 - ν) ⟨f, Ψ f⟩`. -/
theorem inner_conj_deriv_eigen (B Y Ψ : E →L[ℂ] E)
    (hY : ∀ x y, ⟪Y x, y⟫_ℂ = ⟪x, Y y⟫_ℂ) (hB : ∀ x y, ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ)
    (hΨB : Ψ * B = B * Ψ) (f : E) (ν : ℝ) (hf : (B * Y * B) f = (ν : ℂ) • f) :
    ⟪f, ((Ψ * B) * Y * B + B * (-(Y * ((2 : ℂ) • (Ψ * (B * B))) * Y)) * B +
        B * Y * (Ψ * B)) f⟫_ℂ = ((2 * ν * (1 - ν) : ℝ) : ℂ) * ⟪f, Ψ f⟫_ℂ := by
  have hT (x y : E) : ⟪(B * Y * B) x, y⟫_ℂ = ⟪x, (B * Y * B) y⟫_ℂ := by
    simp only [ContinuousLinearMap.mul_apply]
    rw [hB, hY, hB]
  have e1 : ((Ψ * B) * Y * B) f = Ψ ((B * Y * B) f) := by
    simp only [ContinuousLinearMap.mul_apply]
  have e3 : (B * Y * (Ψ * B)) f = (B * Y * B) (Ψ f) := by
    simp only [ContinuousLinearMap.mul_apply]
    have := congrArg (fun T : E →L[ℂ] E => T f) hΨB
    simp only [ContinuousLinearMap.mul_apply] at this
    rw [this]
  have e2 : (B * (-(Y * ((2 : ℂ) • (Ψ * (B * B))) * Y)) * B) f =
      -((2 : ℂ) • (B * Y * B) (Ψ ((B * Y * B) f))) := by
    have hc := congrArg (fun T : E →L[ℂ] E => T (B (Y (B f)))) hΨB
    simp only [ContinuousLinearMap.mul_apply] at hc
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.smul_apply, map_neg, map_smul, hc]
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, e1, e2, e3, hf,
    inner_add_right, inner_add_right, inner_neg_right, ← hT f (Ψ f), hf]
  simp only [map_smul, inner_smul_right, inner_smul_left, Complex.conj_ofReal]
  rw [← hT f (Ψ _), hf, inner_smul_left, Complex.conj_ofReal]
  push_cast
  ring

end Family

section HSDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ι : Type*} (e : HilbertBasis ι ℂ E)

theorem sqSum_nonneg (X : E →L[ℂ] E) : 0 ≤ sqSum e X := tsum_nonneg fun _ => sq_nonneg _

/-- Hilbert–Schmidt control of `B_v Y_v B_v - B_u Y_u B_u` via the resolvent identity. -/
theorem sqSum_conj_diff (Bu Bv Yu Yv dM : E →L[ℂ] E)
    (hYid : Yv - Yu = -(Yv.comp (dM.comp Yu)))
    (hY : Summable (fun i => ‖Yu (e i)‖ ^ 2)) {K δ : ℝ} (hK : 0 ≤ K)
    (hBu : ‖Bu‖ ≤ K) (hBv : ‖Bv‖ ≤ K) (hYv : ‖Yv‖ ≤ K)
    (hdB : ‖Bv - Bu‖ ≤ δ) (hdM : ‖dM‖ ≤ δ) :
    Summable (fun i => ‖(Bv.comp (Yv.comp Bv) - Bu.comp (Yu.comp Bu)) (e i)‖ ^ 2) ∧
      sqSum e (Bv.comp (Yv.comp Bv) - Bu.comp (Yu.comp Bu)) ≤
        δ ^ 2 * sqSum e Yu * (8 * K ^ 2 * (1 + K ^ 2 * δ ^ 2) + 4 * K ^ 6 + 2 * K ^ 2) := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hdM
  have hS0 := sqSum_nonneg e Yu
  -- `Y_v = Y_u - Y_v dM Y_u`
  have hYv_eq : Yv = Yu + (-(Yv.comp dM)).comp Yu := by
    rw [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_assoc, ← hYid]; abel
  have hYvdM : ‖-(Yv.comp dM)‖ ≤ K * δ := by
    rw [norm_neg]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hYv hdM (norm_nonneg _) hK)
  obtain ⟨hR, hRb⟩ := sqSum_comp_left e (-(Yv.comp dM)) Yu hY
  obtain ⟨hYvs, hYvb⟩ := sqSum_add e Yu ((-(Yv.comp dM)).comp Yu) hY hR
  rw [← hYv_eq] at hYvs hYvb
  have hSYv : sqSum e Yv ≤ 2 * (1 + K ^ 2 * δ ^ 2) * sqSum e Yu := by
    have : ‖-(Yv.comp dM)‖ ^ 2 ≤ (K * δ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hYvdM 2
    nlinarith [mul_le_mul_of_nonneg_right this hS0]
  -- the three pieces
  have hdecomp : Bv.comp (Yv.comp Bv) - Bu.comp (Yu.comp Bu) =
      (Bv - Bu).comp (Yv.comp Bv) + Bu.comp ((-(Yv.comp (dM.comp Yu))).comp Bv) +
        Bu.comp (Yu.comp (Bv - Bu)) := by
    rw [← hYid]
    simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    abel
  obtain ⟨h1a, h1b⟩ := sqSum_comp_right e Yv Bv hYvs
  obtain ⟨h1c, h1d⟩ := sqSum_comp_left e (Bv - Bu) (Yv.comp Bv) h1a
  obtain ⟨h2a, h2b⟩ := sqSum_comp_left e (-(Yv.comp dM)) Yu hY
  have hneg : -(Yv.comp (dM.comp Yu)) = (-(Yv.comp dM)).comp Yu := by
    rw [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_assoc]
  rw [← hneg] at h2a h2b
  obtain ⟨h2c, h2d⟩ := sqSum_comp_right e _ Bv h2a
  obtain ⟨h2e, h2f⟩ := sqSum_comp_left e Bu _ h2c
  obtain ⟨h3a, h3b⟩ := sqSum_comp_right e Yu (Bv - Bu) hY
  obtain ⟨h3c, h3d⟩ := sqSum_comp_left e Bu _ h3a
  obtain ⟨h12a, h12b⟩ := sqSum_add e _ _ h1c h2e
  obtain ⟨hTa, hTb⟩ := sqSum_add e _ _ h12a h3c
  rw [hdecomp]
  refine ⟨hTa, ?_⟩
  have hK2 : ‖Bu‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hBu 2
  have hK2' : ‖Bv‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hBv 2
  have hd2 : ‖Bv - Bu‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdB 2
  have hYd2 : ‖-(Yv.comp dM)‖ ^ 2 ≤ K ^ 2 * δ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hYvdM 2; nlinarith
  have n1 := sqSum_nonneg e Yv
  have n2 := sqSum_nonneg e (-(Yv.comp (dM.comp Yu)))
  have n3 := sqSum_nonneg e (Yv.comp Bv)
  have n4 := sqSum_nonneg e ((-(Yv.comp (dM.comp Yu))).comp Bv)
  have n5 := sqSum_nonneg e (Yu.comp (Bv - Bu))
  have hS1 : sqSum e ((Bv - Bu).comp (Yv.comp Bv)) ≤
      δ ^ 2 * (K ^ 2 * (2 * (1 + K ^ 2 * δ ^ 2) * sqSum e Yu)) := by
    have a1 : sqSum e (Yv.comp Bv) ≤ K ^ 2 * (2 * (1 + K ^ 2 * δ ^ 2) * sqSum e Yu) :=
      h1b.trans (mul_le_mul hK2' hSYv n1 (sq_nonneg _))
    exact h1d.trans (mul_le_mul hd2 a1 n3 (sq_nonneg _))
  have hS2 : sqSum e (Bu.comp ((-(Yv.comp (dM.comp Yu))).comp Bv)) ≤
      K ^ 2 * (K ^ 2 * (K ^ 2 * δ ^ 2 * sqSum e Yu)) := by
    have a1 : sqSum e (-(Yv.comp (dM.comp Yu))) ≤ K ^ 2 * δ ^ 2 * sqSum e Yu :=
      h2b.trans (mul_le_mul_of_nonneg_right hYd2 hS0)
    have a2 : sqSum e ((-(Yv.comp (dM.comp Yu))).comp Bv) ≤
        K ^ 2 * (K ^ 2 * δ ^ 2 * sqSum e Yu) :=
      h2d.trans (mul_le_mul hK2' a1 n2 (sq_nonneg _))
    exact h2f.trans (mul_le_mul hK2 a2 n4 (sq_nonneg _))
  have hS3 : sqSum e (Bu.comp (Yu.comp (Bv - Bu))) ≤ K ^ 2 * (δ ^ 2 * sqSum e Yu) := by
    have a1 : sqSum e (Yu.comp (Bv - Bu)) ≤ δ ^ 2 * sqSum e Yu :=
      h3b.trans (mul_le_mul_of_nonneg_right hd2 hS0)
    exact h3d.trans (mul_le_mul hK2 a1 n5 (sq_nonneg _))
  have m1 := sqSum_nonneg e ((Bv - Bu).comp (Yv.comp Bv))
  have m2 := sqSum_nonneg e (Bu.comp ((-(Yv.comp (dM.comp Yu))).comp Bv))
  have m3 := sqSum_nonneg e (Bu.comp (Yu.comp (Bv - Bu)))
  calc _ ≤ 2 * sqSum e ((Bv - Bu).comp (Yv.comp Bv) +
          Bu.comp ((-(Yv.comp (dM.comp Yu))).comp Bv)) +
        2 * sqSum e (Bu.comp (Yu.comp (Bv - Bu))) := hTb
    _ ≤ 2 * (2 * sqSum e ((Bv - Bu).comp (Yv.comp Bv)) +
          2 * sqSum e (Bu.comp ((-(Yv.comp (dM.comp Yu))).comp Bv))) +
        2 * sqSum e (Bu.comp (Yu.comp (Bv - Bu))) := by linarith
    _ ≤ _ := by nlinarith

end HSDiff

section ConjFamily
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Little-o differentiability of `T = B Y B` from `O(h²)` expansions of `B`, `M` and the
second resolvent identity for `Y` (complex scalars in the interface only). -/
theorem conj_isLittleO (B Mf Y : ℝ → E →L[ℂ] E) (B' M' : E →L[ℂ] E) (u K : ℝ)
    (hB : (fun h : ℝ => B (u + h) - B u - (h : ℂ) • B') =O[𝓝 0] (fun h : ℝ => h ^ 2))
    (hM : (fun h : ℝ => Mf (u + h) - Mf u - (h : ℂ) • M') =O[𝓝 0] (fun h : ℝ => h ^ 2))
    (hYid : ∀ v, Y v - Y u = -((Y v).comp ((Mf v - Mf u).comp (Y u))))
    (hYb : ∀ᶠ v in 𝓝 u, ‖Y v‖ ≤ K) :
    (fun h : ℝ => (B (u + h)).comp ((Y (u + h)).comp (B (u + h))) - (B u).comp ((Y u).comp (B u)) -
      (h : ℂ) • (B' * Y u * B u + B u * (-(Y u * M' * Y u)) * B u + B u * Y u * B')) =o[𝓝 0]
      (fun h : ℝ => h) := by
  have hBd := ConformalResolvent.hasDerivAt_of_isBigO_sq hB
  have hMd := ConformalResolvent.hasDerivAt_of_isBigO_sq hM
  have hYd := hasDerivAt_of_resolvent_identity Mf Y M' u K hMd (fun v => hYid v) hYb
  have hT := (hBd.mul hYd).mul hBd
  exact ConformalResolvent.isLittleO_of_hasDerivAt hT

end ConjFamily

end ArithCoh.Archimedean.ConformalHeat

namespace ArithCoh.Archimedean

open ConformalHeat

set_option synthInstance.maxHeartbeats 400000

variable {K : Type} [Field K] [NumberField K]
  {C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (genericFibreMap C)} {L : C.X.Modules}

local instance conformalHeatPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The weight `c Φ`. -/
def ComplexFibreSmoothWeight.scale (W : ComplexFibreSmoothWeight C σ hSmooth L) (c : ℝ) :
    ComplexFibreSmoothWeight C σ hSmooth L where
  fn p := c * W.fn p
  smooth i := by
    have h := W.smooth i
    exact contDiffOn_const.mul h
  bound := |c| * W.bound
  bound_nonneg := mul_nonneg (abs_nonneg c) W.bound_nonneg
  abs_le p := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (W.abs_le p) (abs_nonneg c)

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "E" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "Jg" => complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H
local notation "Dg" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H

/-- `M_u = M_{e^{uΦ}}`. -/
def ComplexFibreSmoothWeight.mOp (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ) :
    E →L[ℂ] E := (W.expWeight u).l2Mul P A H

/-- `B_u = M_{e^{uΦ/2}} = M_u^{1/2}`. -/
def ComplexFibreSmoothWeight.bOp (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ) :
    E →L[ℂ] E := ((W.scale (1 / 2)).expWeight u).l2Mul P A H

/-- `Ψ = M_{Φ/2}`. -/
def ComplexFibreSmoothWeight.psiOp (W : ComplexFibreSmoothWeight C σ hSmooth L) : E →L[ℂ] E :=
  (W.scale (1 / 2)).l2Mul P A H

theorem ComplexFibreSmoothWeight.bOp_mul_bOp (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ) :
    W.bOp P A H u * W.bOp P A H u = W.mOp P A H u :=
  ((W.expWeight u).l2Mul_mul P A H ((W.scale (1 / 2)).expWeight u)
    ((W.scale (1 / 2)).expWeight u) (fun p => by
      simp only [ComplexFibreSmoothWeight.expWeight, ComplexFibreSmoothWeight.scale]
      rw [← Real.exp_add]; congr 1; ring)).symm

theorem ComplexFibreSmoothWeight.bOp_mul_bOp_neg (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) : W.bOp P A H (-u) * W.bOp P A H u = 1 := by
  have h := complexFibreOneWeight.l2Mul_mul P A H ((W.scale (1 / 2)).expWeight (-u))
    ((W.scale (1 / 2)).expWeight u) (fun p => by
      simp only [ComplexFibreSmoothWeight.expWeight, ComplexFibreSmoothWeight.scale,
        complexFibreOneWeight]
      rw [← Real.exp_add]; simp)
  rw [complexFibreOneWeight_l2Mul] at h
  exact h.symm

theorem ComplexFibreSmoothWeight.bOp_neg_mul_bOp (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) : W.bOp P A H u * W.bOp P A H (-u) = 1 := by
  have := W.bOp_mul_bOp_neg P A H (-u)
  rwa [neg_neg] at this

theorem ComplexFibreSmoothWeight.psiOp_comm_bOp (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) : W.psiOp P A H * W.bOp P A H u = W.bOp P A H u * W.psiOp P A H := by
  have h1 := ((W.scale (1 / 2)).derivWeight u).l2Mul_mul P A H (W.scale (1 / 2))
    ((W.scale (1 / 2)).expWeight u) (fun _ => rfl)
  have h2 := ((W.scale (1 / 2)).derivWeight u).l2Mul_mul P A H
    ((W.scale (1 / 2)).expWeight u) (W.scale (1 / 2)) (fun _ => mul_comm _ _)
  exact h1.symm.trans h2

theorem ComplexFibreSmoothWeight.l2Mul_eq_two_psiOp (W : ComplexFibreSmoothWeight C σ hSmooth L) :
    W.l2Mul P A H = (2 : ℂ) • W.psiOp P A H := by
  have h := W.l2Mul_combination P A H (W.scale (1 / 2)) complexFibreOneWeight complexFibreOneWeight
    2 0 0 (fun p => by simp [ComplexFibreSmoothWeight.scale, complexFibreOneWeight])
  rw [h]
  simp only [Complex.ofReal_zero, zero_smul, add_zero, ComplexFibreSmoothWeight.psiOp]
  norm_num

theorem ComplexFibreSmoothWeight.bOp_zero (W : ComplexFibreSmoothWeight C σ hSmooth L) :
    W.bOp P A H 0 = 1 := (W.scale (1 / 2)).expWeight_zero_l2Mul P A H

theorem ComplexFibreSmoothWeight.mOp_zero (W : ComplexFibreSmoothWeight C σ hSmooth L) :
    W.mOp P A H 0 = 1 := W.expWeight_zero_l2Mul P A H

/-- Transport of a Hilbert basis along a linear isometric equivalence. -/
def hilbertBasisMap {ι 𝕜 E' F' : Type*} [RCLike 𝕜] [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E']
    [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] (b : HilbertBasis ι 𝕜 E')
    (U : E' ≃ₗᵢ[𝕜] F') : HilbertBasis ι 𝕜 F' :=
  HilbertBasis.ofRepr (U.symm.trans b.repr)

theorem hilbertBasisMap_apply {ι 𝕜 E' F' : Type*} [RCLike 𝕜] [NormedAddCommGroup E']
    [InnerProductSpace 𝕜 E'] [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F']
    (b : HilbertBasis ι 𝕜 E') (U : E' ≃ₗᵢ[𝕜] F') (i : ι) :
    hilbertBasisMap b U i = U (b i) := by
  classical
  rw [← (hilbertBasisMap b U).repr_symm_single, ← b.repr_symm_single]
  rfl

/-- The scaled Green operator `Y_u = (M_u + s ∂̄*∂̄)⁻¹` on the fixed completion `E_A`. -/
def ComplexFibreSmoothWeight.yOp (W : ComplexFibreSmoothWeight C σ hSmooth L) (s u : ℝ) :
    E →L[ℂ] E := yS Jg Dg (W.mOp P A H u) s

/-- The symmetrized operator `T_u = B_u Y_u B_u`, unitarily equivalent to
`(1 + s Δ_{A_u})⁻¹` on `E_{A_u}`. -/
def ComplexFibreSmoothWeight.tOp (W : ComplexFibreSmoothWeight C σ hSmooth L) (s u : ℝ) :
    E →L[ℂ] E := W.bOp P A H u * W.yOp P A H s u * W.bOp P A H u

theorem ComplexFibreSmoothWeight.mOp_symm (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ)
    (x y : E) : ⟪W.mOp P A H u x, y⟫_ℂ = ⟪x, W.mOp P A H u y⟫_ℂ :=
  (W.expWeight u).inner_l2Mul_symm P A H x y

theorem ComplexFibreSmoothWeight.bOp_symm (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ)
    (x y : E) : ⟪W.bOp P A H u x, y⟫_ℂ = ⟪x, W.bOp P A H u y⟫_ℂ :=
  ((W.scale (1 / 2)).expWeight u).inner_l2Mul_symm P A H x y

theorem ComplexFibreSmoothWeight.psiOp_symm (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (x y : E) : ⟪W.psiOp P A H x, y⟫_ℂ = ⟪x, W.psiOp P A H y⟫_ℂ :=
  (W.scale (1 / 2)).inner_l2Mul_symm P A H x y

theorem ComplexFibreSmoothWeight.isUnit_aS_mOp (W : ComplexFibreSmoothWeight C σ hSmooth L)
    {s : ℝ} (hs : 0 < s) (u : ℝ) : IsUnit (aS Jg Dg (W.mOp P A H u) s) :=
  isUnit_aS (complexFibreGraph_inner P A H) _ (Real.exp_pos _) hs (W.l2Mul_exp_lower P A H u)

/-- The transport `U_u = B_u ∘ ι_u⁻¹ : E_{A_u} → E_A`. -/
def ComplexFibreSmoothWeight.unitaryTransportCLM (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) : ComplexFibreLineL2 C σ hSmooth L P (W.conformalArea A u) H →L[ℂ] E :=
  (W.bOp P A H u).comp (W.conformalTransportInv P A H u)

theorem ComplexFibreSmoothWeight.inner_unitaryTransport
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ)
    (y z : ComplexFibreLineL2 C σ hSmooth L P (W.conformalArea A u) H) :
    ⟪W.unitaryTransportCLM P A H u y, W.unitaryTransportCLM P A H u z⟫_ℂ = ⟪y, z⟫_ℂ := by
  simp only [ComplexFibreSmoothWeight.unitaryTransportCLM, ContinuousLinearMap.comp_apply]
  rw [W.bOp_symm, ← ContinuousLinearMap.mul_apply, W.bOp_mul_bOp,
    ComplexFibreSmoothWeight.mOp, ← W.inner_conformalTransport,
    W.conformalTransport_transportInv, W.conformalTransport_transportInv]

/-- `U_u` as a linear isometric equivalence. -/
def ComplexFibreSmoothWeight.unitaryTransport (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) : ComplexFibreLineL2 C σ hSmooth L P (W.conformalArea A u) H ≃ₗᵢ[ℂ] E :=
  LinearIsometryEquiv.ofSurjective
    ((W.unitaryTransportCLM P A H u).toLinearMap.isometryOfInner
      (W.inner_unitaryTransport P A H u))
    (fun z => ⟨W.conformalTransport P A H u (W.bOp P A H (-u) z), by
      change W.bOp P A H u (W.conformalTransportInv P A H u
        (W.conformalTransport P A H u (W.bOp P A H (-u) z))) = z
      rw [W.conformalTransportInv_transport, ← ContinuousLinearMap.mul_apply,
        W.bOp_neg_mul_bOp, ContinuousLinearMap.one_apply]⟩)

theorem ComplexFibreSmoothWeight.unitaryTransport_apply
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ)
    (y : ComplexFibreLineL2 C σ hSmooth L P (W.conformalArea A u) H) :
    W.unitaryTransport P A H u y = W.bOp P A H u (W.conformalTransportInv P A H u y) := rfl

/-- The eigenbasis of `T_u`: the actual Hilbert eigenbasis of `A_u` transported to `E_A`. -/
def ComplexFibreSmoothWeight.tBasis (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ) :
    HilbertBasis (ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P (W.conformalArea A u) H)
      ℂ E :=
  hilbertBasisMap (complexFibreIntegratedResolventHilbertBasis C σ hSmooth L P (W.conformalArea A u) H)
    (W.unitaryTransport P A H u)

theorem ComplexFibreSmoothWeight.tBasis_apply (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ)
    (i : ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P (W.conformalArea A u) H) :
    W.tBasis P A H u i = W.bOp P A H u (W.conformalTransportInv P A H u
      (complexFibreIntegratedResolventHilbertBasis C σ hSmooth L P (W.conformalArea A u) H i)) := by
  rw [ComplexFibreSmoothWeight.tBasis, hilbertBasisMap_apply]; rfl

/-- The Laplacian eigenvalue `λ_i(u)` of the actual metric `e^{uΦ}A`. -/
abbrev ComplexFibreSmoothWeight.lam (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ)
    (i : ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P (W.conformalArea A u) H) : ℝ :=
  complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P (W.conformalArea A u) H i

/-- The resolvent eigenvalue `ν_i(u) = (1 + s λ_i(u))⁻¹`. -/
def ComplexFibreSmoothWeight.nu (W : ComplexFibreSmoothWeight C σ hSmooth L) (s u : ℝ)
    (i : ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P (W.conformalArea A u) H) : ℝ :=
  (1 + s * W.lam P A H u i)⁻¹

theorem ComplexFibreSmoothWeight.nu_mem (W : ComplexFibreSmoothWeight C σ hSmooth L) {s : ℝ}
    (hs : 0 < s) (u : ℝ)
    (i : ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P (W.conformalArea A u) H) :
    W.nu P A H s u i ∈ Ioc (0 : ℝ) 1 := by
  have hl := complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg C σ hSmooth L P
    (W.conformalArea A u) H i
  have h1 : 1 ≤ 1 + s * W.lam P A H u i := by
    have := mul_nonneg hs.le hl; linarith
  exact ⟨inv_pos.mpr (by linarith), inv_le_one_of_one_le₀ h1⟩

/-- `T_u e_i = ν_i(u) e_i` on the transported actual eigenbasis. -/
theorem ComplexFibreSmoothWeight.tOp_tBasis (W : ComplexFibreSmoothWeight C σ hSmooth L) {s : ℝ}
    (hs : 0 < s) (u : ℝ)
    (i : ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P (W.conformalArea A u) H) :
    W.tOp P A H s u (W.tBasis P A H u i) = (W.nu P A H s u i : ℂ) • W.tBasis P A H u i := by
  obtain ⟨b, hb⟩ : ∃ b, b =
      complexFibreIntegratedResolventHilbertBasis C σ hSmooth L P (W.conformalArea A u) H i :=
    ⟨_, rfl⟩
  have hev := complexFibreIntegratedResolventHilbertBasis_hasEigenvector C σ hSmooth L P
    (W.conformalArea A u) H i
  have hreal : (starRingEnd ℂ) i.1 = i.1 :=
    (complexFibreIntegratedWeakResolvent_isSelfAdjoint C σ hSmooth L P (W.conformalArea A u) H).isSymmetric.conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector hev)
  have hμ : i.1 = ((i.1.re : ℝ) : ℂ) := (Complex.conj_eq_iff_re.mp hreal).symm
  have hRb : complexFibreIntegratedWeakResolvent C σ hSmooth L P (W.conformalArea A u) H b =
      ((i.1.re : ℝ) : ℂ) • b := by
    rw [hb, ← hμ]
    exact hev.apply_eq_smul
  obtain ⟨x, hx⟩ : ∃ x, x = W.conformalTransportInv P A H u b := ⟨_, rfl⟩
  have hιx : W.conformalTransport P A H u x = b := by
    rw [hx]; exact W.conformalTransport_transportInv P A H u b
  have hRx : W.conformalResolvent P A H u x = ((i.1.re : ℝ) : ℂ) • x := by
    rw [W.conformalResolvent_eq_conj, hιx, hRb, map_smul, ← hx]
  have hμpos := complexFibreIntegratedResolventHilbertBasis_eigenvalue_pos C σ hSmooth L P
    (W.conformalArea A u) H i
  have hμle := complexFibreIntegratedResolventHilbertBasis_eigenvalue_le_one C σ hSmooth L P
    (W.conformalArea A u) H i
  have hpos : 0 < i.1.re + s * (1 - i.1.re) := by
    have := mul_nonneg hs.le (sub_nonneg.mpr hμle); linarith
  obtain ⟨w, hw⟩ : ∃ w : complexFibreIntegratedGlobalGraph C σ hSmooth L P A H,
      w = Ring.inverse (ConformalResolvent.aOp Jg ((W.expWeight u).l2Mul P A H))
        ((Jg).adjoint ((W.expWeight u).l2Mul P A H x)) := ⟨_, rfl⟩
  have hRw : W.conformalResolvent P A H u x = Jg w := by rw [hw]; rfl
  have hJw : Jg w = ((i.1.re : ℝ) : ℂ) • x := by rw [← hRw, hRx]
  have hweak : ∀ v, ⟪W.mOp P A H u (Jg w), Jg v⟫_ℂ + ⟪Dg w, Dg v⟫_ℂ =
      ⟪W.mOp P A H u x, Jg v⟫_ℂ := by
    intro v
    have h := W.conformalResolvent_weak P A H u x v
    rw [← hw, hRw] at h
    exact h
  have hY := yS_eigen (J := Jg) (D := Dg) (W.mOp P A H u) s (W.isUnit_aS_mOp P A H hs u) x
    w i.1.re hpos hJw hweak
  have hnu : W.nu P A H s u i = i.1.re / (i.1.re + s * (1 - i.1.re)) := by
    unfold ComplexFibreSmoothWeight.nu ComplexFibreSmoothWeight.lam
      complexFibreIntegratedResolventBasisLaplacianEigenvalue
    field_simp
  have hBB : W.bOp P A H u (W.bOp P A H u x) = W.mOp P A H u x := by
    rw [← ContinuousLinearMap.mul_apply, W.bOp_mul_bOp]
  rw [W.tBasis_apply, ← hb, ← hx, ComplexFibreSmoothWeight.tOp]
  simp only [ContinuousLinearMap.mul_apply]
  rw [hBB, ComplexFibreSmoothWeight.yOp, hY, map_smul, hnu]

theorem ComplexFibreSmoothWeight.heat_summable (W : ComplexFibreSmoothWeight C σ hSmooth L)
    {t : ℝ} (ht : 0 < t) (u : ℝ) :
    Summable (fun i => Real.exp (-t * W.lam P A H u i)) :=
  (complexFibreIntegratedHeatReal_spectral_summable_and_bound C σ hSmooth L P
    (W.conformalArea A u) H ht).1

theorem ComplexFibreSmoothWeight.nu_sq_summable (W : ComplexFibreSmoothWeight C σ hSmooth L)
    {s : ℝ} (hs : 0 < s) (u : ℝ) :
    Summable (fun i => W.nu P A H s u i ^ 2) := by
  have hτ := complexFibreFrozenResidualResolventTime_pos C σ hSmooth L P (W.conformalArea A u) H
  have h := summable_inv_sq_of_heat (W.lam P A H u)
    (fun i => complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg C σ hSmooth L P
      (W.conformalArea A u) H i)
    (complexFibreIntegratedHeatSpectralGrowthConstant C σ hSmooth L P (W.conformalArea A u) H)
    (2 * complexFibreFrozenResidualResolventTime C σ hSmooth L P (W.conformalArea A u) H)
    (by positivity) (fun τ hτ => W.heat_summable P A H hτ u)
    (fun τ hτ hτle => complexFibreIntegratedHeatReal_spectral_sum_le_inverseTime C σ hSmooth L P
      (W.conformalArea A u) H hτ hτle) hs
  refine h.congr (fun i => ?_)
  simp only [ComplexFibreSmoothWeight.nu, inv_pow]

theorem ComplexFibreSmoothWeight.yOp_symm (W : ComplexFibreSmoothWeight C σ hSmooth L)
    {s : ℝ} (hs : 0 < s) (u : ℝ) (x y : E) :
    ⟪W.yOp P A H s u x, y⟫_ℂ = ⟪x, W.yOp P A H s u y⟫_ℂ :=
  yS_symm (complexFibreGraph_inner P A H) _ (W.mOp_symm P A H u) s (W.isUnit_aS_mOp P A H hs u) x y

theorem ComplexFibreSmoothWeight.tOp_symm (W : ComplexFibreSmoothWeight C σ hSmooth L)
    {s : ℝ} (hs : 0 < s) (u : ℝ) (x y : E) :
    ⟪W.tOp P A H s u x, y⟫_ℂ = ⟪x, W.tOp P A H s u y⟫_ℂ := by
  simp only [ComplexFibreSmoothWeight.tOp, ContinuousLinearMap.mul_apply]
  rw [W.bOp_symm, W.yOp_symm P A H hs, W.bOp_symm]

theorem ComplexFibreSmoothWeight.bOp_neg_bOp_apply (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) (x : E) : W.bOp P A H (-u) (W.bOp P A H u x) = x := by
  rw [← ContinuousLinearMap.mul_apply, W.bOp_mul_bOp_neg, ContinuousLinearMap.one_apply]

theorem ComplexFibreSmoothWeight.bOp_bOp_neg_apply (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) (x : E) : W.bOp P A H u (W.bOp P A H (-u) x) = x := by
  rw [← ContinuousLinearMap.mul_apply, W.bOp_neg_mul_bOp, ContinuousLinearMap.one_apply]

theorem ComplexFibreSmoothWeight.yOp_eq_conj (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (s u : ℝ) :
    W.yOp P A H s u = (W.bOp P A H (-u)).comp ((W.tOp P A H s u).comp (W.bOp P A H (-u))) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [ComplexFibreSmoothWeight.tOp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mul_apply]
  rw [W.bOp_bOp_neg_apply, W.bOp_neg_bOp_apply]

theorem ComplexFibreSmoothWeight.tOp_sq_summable (W : ComplexFibreSmoothWeight C σ hSmooth L)
    {s : ℝ} (hs : 0 < s) (u : ℝ) :
    Summable (fun i => ‖W.tOp P A H s u (W.tBasis P A H u i)‖ ^ 2) := by
  refine (W.nu_sq_summable P A H hs u).congr (fun i => ?_)
  rw [W.tOp_tBasis P A H hs, norm_smul, (W.tBasis P A H u).orthonormal.norm_eq_one, mul_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem ComplexFibreSmoothWeight.yOp_sq_summable (W : ComplexFibreSmoothWeight C σ hSmooth L)
    {s : ℝ} (hs : 0 < s) (u : ℝ) :
    Summable (fun i => ‖W.yOp P A H s u (W.tBasis P A H u i)‖ ^ 2) := by
  have h1 := (sqSum_comp_right (W.tBasis P A H u) (W.tOp P A H s u) (W.bOp P A H (-u))
    (W.tOp_sq_summable P A H hs u)).1
  have h2 := (sqSum_comp_left (W.tBasis P A H u) (W.bOp P A H (-u)) _ h1).1
  have hc := W.yOp_eq_conj P A H s u
  refine h2.congr (fun i => ?_)
  rw [hc]

theorem ComplexFibreSmoothWeight.tOp_eq_comp (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (s u : ℝ) : W.tOp P A H s u =
      (W.bOp P A H u).comp ((W.yOp P A H s u).comp (W.bOp P A H u)) := by
  apply ContinuousLinearMap.ext; intro x; rfl

theorem ComplexFibreSmoothWeight.norm_bOp_le (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) {v : ℝ} (hv : |v - u| ≤ 1) :
    ‖W.bOp P A H v‖ ≤ Real.exp ((|u| + 1) * W.bound) := by
  refine ((W.scale (1 / 2)).expWeight v |>.l2Mul_norm_le P A H).trans ?_
  change Real.exp (|v| * (|1 / 2| * W.bound)) ≤ _
  rw [Real.exp_le_exp]
  have h1 : |v| ≤ |u| + 1 := by
    have := abs_sub_abs_le_abs_sub v u; linarith
  have h2 : |(1 : ℝ) / 2| * W.bound ≤ W.bound := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith [W.bound_nonneg]
  calc |v| * (|1 / 2| * W.bound) ≤ (|u| + 1) * (|1 / 2| * W.bound) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg (abs_nonneg _) W.bound_nonneg)
    _ ≤ (|u| + 1) * W.bound := mul_le_mul_of_nonneg_left h2 (by positivity)

theorem ComplexFibreSmoothWeight.norm_yOp_le (W : ComplexFibreSmoothWeight C σ hSmooth L)
    {s : ℝ} (hs : 0 < s) (u : ℝ) {v : ℝ} (hv : |v - u| ≤ 1) :
    ‖W.yOp P A H s v‖ ≤ ‖Jg‖ * ((min (Real.exp (-((|u| + 1) * W.bound))) s)⁻¹ * ‖(Jg).adjoint‖) := by
  refine (norm_yS_le (complexFibreGraph_inner P A H) _ (Real.exp_pos _) hs
    (W.l2Mul_exp_lower P A H v)).trans ?_
  have h1 : |v| ≤ |u| + 1 := by
    have := abs_sub_abs_le_abs_sub v u; linarith
  have hmin : min (Real.exp (-((|u| + 1) * W.bound))) s ≤ min (Real.exp (-(|v| * W.bound))) s := by
    refine min_le_min_right _ ?_
    rw [Real.exp_le_exp, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right h1 W.bound_nonneg
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (inv_anti₀ (lt_min (Real.exp_pos _) hs) hmin) (norm_nonneg _)) (norm_nonneg _)

theorem ComplexFibreSmoothWeight.yOp_sub (W : ComplexFibreSmoothWeight C σ hSmooth L)
    {s : ℝ} (hs : 0 < s) (u v : ℝ) :
    W.yOp P A H s v - W.yOp P A H s u = -((W.yOp P A H s v).comp
      ((W.mOp P A H v - W.mOp P A H u).comp (W.yOp P A H s u))) :=
  yS_sub (W.mOp P A H u) (W.mOp P A H v) s (W.isUnit_aS_mOp P A H hs u)
    (W.isUnit_aS_mOp P A H hs v)

theorem ComplexFibreSmoothWeight.norm_sub_le_of_isBigO {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (F : ℝ → V) (F' : V) (u : ℝ)
    (hO : (fun h : ℝ => F (u + h) - F u - (h : ℂ) • F') =O[𝓝 0] (fun h : ℝ => h ^ 2)) :
    ∃ D ≥ 0, ∀ᶠ h in 𝓝 (0 : ℝ), ‖F (u + h) - F u‖ ≤ D * |h| := by
  obtain ⟨c, hc⟩ := hO.bound
  have h1 : ∀ᶠ h in 𝓝 (0 : ℝ), |h| ≤ 1 := by
    have := (continuous_abs.tendsto (0 : ℝ))
    simp only [abs_zero] at this
    exact this.eventually (Iic_mem_nhds zero_lt_one)
  refine ⟨‖F'‖ + |c|, by positivity, ?_⟩
  filter_upwards [hc, h1] with h hh h1
  have hsq : ‖h ^ 2‖ ≤ |h| := by
    rw [Real.norm_eq_abs, abs_pow, sq]
    exact mul_le_of_le_one_left (abs_nonneg _) h1
  calc ‖F (u + h) - F u‖ = ‖(F (u + h) - F u - (h : ℂ) • F') + (h : ℂ) • F'‖ := by
        rw [sub_add_cancel]
    _ ≤ ‖F (u + h) - F u - (h : ℂ) • F'‖ + ‖(h : ℂ) • F'‖ := norm_add_le _ _
    _ ≤ c * ‖h ^ 2‖ + |h| * ‖F'‖ := by
        refine add_le_add hh (le_of_eq ?_)
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ |c| * |h| + |h| * ‖F'‖ := by
        refine add_le_add ?_ le_rfl
        calc c * ‖h ^ 2‖ ≤ |c| * ‖h ^ 2‖ :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
          _ ≤ |c| * |h| := mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
    _ = (‖F'‖ + |c|) * |h| := by ring

/-- Hilbert–Schmidt smallness of `T_{u+h} - T_u` in the eigenbasis of `T_u`. -/
theorem ComplexFibreSmoothWeight.tOp_sq_diff (W : ComplexFibreSmoothWeight C σ hSmooth L)
    {s : ℝ} (hs : 0 < s) (u : ℝ) :
    ∃ Kc : ℝ, ∀ᶠ h in 𝓝 (0 : ℝ),
      Summable (fun i => ‖(W.tOp P A H s (u + h) - W.tOp P A H s u) (W.tBasis P A H u i)‖ ^ 2) ∧
      ∑' i, ‖(W.tOp P A H s (u + h) - W.tOp P A H s u) (W.tBasis P A H u i)‖ ^ 2 ≤ Kc * h ^ 2 := by
  obtain ⟨DB, hDB, hB⟩ := ComplexFibreSmoothWeight.norm_sub_le_of_isBigO (W.bOp P A H) _ u
    ((W.scale (1 / 2)).l2Mul_exp_isBigO P A H u)
  obtain ⟨DM, hDM, hM⟩ := ComplexFibreSmoothWeight.norm_sub_le_of_isBigO (W.mOp P A H) _ u
    (W.l2Mul_exp_isBigO P A H u)
  obtain ⟨KY, hKYdef⟩ : ∃ KY : ℝ, KY = ‖Jg‖ * ((min (Real.exp (-((|u| + 1) * W.bound))) s)⁻¹ *
      ‖(Jg).adjoint‖) := ⟨_, rfl⟩
  have hKY : 0 ≤ KY := by
    have : 0 < min (Real.exp (-((|u| + 1) * W.bound))) s := lt_min (Real.exp_pos _) hs
    rw [hKYdef]; positivity
  obtain ⟨Kt, hKtdef⟩ : ∃ Kt : ℝ, Kt = Real.exp ((|u| + 1) * W.bound) + KY := ⟨_, rfl⟩
  have hKt : 0 ≤ Kt := by rw [hKtdef]; exact add_nonneg (Real.exp_pos _).le hKY
  obtain ⟨Dt, hDtdef⟩ : ∃ Dt : ℝ, Dt = DB + DM := ⟨_, rfl⟩
  have hDt : 0 ≤ Dt := by rw [hDtdef]; exact add_nonneg hDB hDM
  obtain ⟨S0, hS0def⟩ : ∃ S0 : ℝ, S0 = sqSum (W.tBasis P A H u) (W.yOp P A H s u) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S0 := by rw [hS0def]; exact sqSum_nonneg _ _
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = 8 * Kt ^ 2 * (1 + Kt ^ 2 * Dt ^ 2) + 4 * Kt ^ 6 + 2 * Kt ^ 2 :=
    ⟨_, rfl⟩
  refine ⟨Dt ^ 2 * S0 * Q, ?_⟩
  have h1 : ∀ᶠ h in 𝓝 (0 : ℝ), |h| ≤ 1 := by
    have := (continuous_abs.tendsto (0 : ℝ))
    simp only [abs_zero] at this
    exact this.eventually (Iic_mem_nhds zero_lt_one)
  filter_upwards [hB, hM, h1] with h hBh hMh hh
  have hv : |u + h - u| ≤ 1 := by rwa [add_sub_cancel_left]
  have hv0 : |u - u| ≤ 1 := by simp
  have hKB : Real.exp ((|u| + 1) * W.bound) ≤ Kt := by rw [hKtdef]; linarith
  have hKYt : KY ≤ Kt := by rw [hKtdef]; linarith [Real.exp_pos ((|u| + 1) * W.bound)]
  have hBu : ‖W.bOp P A H u‖ ≤ Kt := (W.norm_bOp_le P A H u hv0).trans hKB
  have hBv : ‖W.bOp P A H (u + h)‖ ≤ Kt := (W.norm_bOp_le P A H u hv).trans hKB
  have hYv : ‖W.yOp P A H s (u + h)‖ ≤ Kt := by
    have := W.norm_yOp_le P A H hs u hv
    rw [← hKYdef] at this
    exact this.trans hKYt
  have hdB : ‖W.bOp P A H (u + h) - W.bOp P A H u‖ ≤ Dt * |h| := by
    refine hBh.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    rw [hDtdef]; linarith
  have hdM : ‖W.mOp P A H (u + h) - W.mOp P A H u‖ ≤ Dt * |h| := by
    refine hMh.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    rw [hDtdef]; linarith
  obtain ⟨hsum, hle⟩ := sqSum_conj_diff (W.tBasis P A H u) (W.bOp P A H u)
    (W.bOp P A H (u + h)) (W.yOp P A H s u) (W.yOp P A H s (u + h))
    (W.mOp P A H (u + h) - W.mOp P A H u)
    (W.yOp_sub P A H hs u (u + h)) (W.yOp_sq_summable P A H hs u) hKt hBu hBv hYv hdB hdM
  rw [W.tOp_eq_comp, W.tOp_eq_comp]
  refine ⟨hsum, hle.trans ?_⟩
  rw [← hS0def]
  have hh2 : (Dt * |h|) ^ 2 = Dt ^ 2 * h ^ 2 := by rw [mul_pow, sq_abs]
  have hh3 : h ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hh
  have hKD : Kt ^ 2 * (Dt ^ 2 * h ^ 2) ≤ Kt ^ 2 * Dt ^ 2 := by
    have := mul_le_mul_of_nonneg_left hh3 (mul_nonneg (sq_nonneg Kt) (sq_nonneg Dt))
    linarith
  have hfac : 8 * Kt ^ 2 * (1 + Kt ^ 2 * (Dt * |h|) ^ 2) + 4 * Kt ^ 6 + 2 * Kt ^ 2 ≤ Q := by
    rw [hh2, hQdef]
    have : 8 * Kt ^ 2 * (Kt ^ 2 * (Dt ^ 2 * h ^ 2)) ≤ 8 * Kt ^ 2 * (Kt ^ 2 * Dt ^ 2) :=
      mul_le_mul_of_nonneg_left hKD (by positivity)
    linarith
  have hpos : 0 ≤ (Dt * |h|) ^ 2 * S0 := by positivity
  calc (Dt * |h|) ^ 2 * S0 * (8 * Kt ^ 2 * (1 + Kt ^ 2 * (Dt * |h|) ^ 2) + 4 * Kt ^ 6 + 2 * Kt ^ 2)
      ≤ (Dt * |h|) ^ 2 * S0 * Q := mul_le_mul_of_nonneg_left hfac hpos
    _ = Dt ^ 2 * h ^ 2 * S0 * Q := by rw [hh2]
    _ = Dt ^ 2 * S0 * Q * h ^ 2 := by ring

/-- The operator-norm derivative `T'_u = B'YB - B Y M' Y B + B Y B'`. -/
def ComplexFibreSmoothWeight.tDeriv (W : ComplexFibreSmoothWeight C σ hSmooth L) (s u : ℝ) :
    E →L[ℂ] E :=
  ((W.scale (1 / 2)).derivWeight u).l2Mul P A H * W.yOp P A H s u * W.bOp P A H u +
    W.bOp P A H u * (-(W.yOp P A H s u * (W.derivWeight u).l2Mul P A H * W.yOp P A H s u)) *
      W.bOp P A H u +
    W.bOp P A H u * W.yOp P A H s u * ((W.scale (1 / 2)).derivWeight u).l2Mul P A H

theorem ComplexFibreSmoothWeight.tOp_isLittleO (W : ComplexFibreSmoothWeight C σ hSmooth L)
    {s : ℝ} (hs : 0 < s) (u : ℝ) :
    (fun h : ℝ => W.tOp P A H s (u + h) - W.tOp P A H s u -
      (h : ℂ) • W.tDeriv P A H s u) =o[𝓝 0] (fun h : ℝ => h) := by
  have hYb : ∀ᶠ v in 𝓝 u, ‖W.yOp P A H s v‖ ≤
      ‖Jg‖ * ((min (Real.exp (-((|u| + 1) * W.bound))) s)⁻¹ * ‖(Jg).adjoint‖) := by
    filter_upwards [Metric.closedBall_mem_nhds u one_pos] with v hv
    rw [Metric.mem_closedBall, Real.dist_eq] at hv
    exact W.norm_yOp_le P A H hs u hv
  have h := conj_isLittleO (W.bOp P A H) (W.mOp P A H) (W.yOp P A H s)
    (((W.scale (1 / 2)).derivWeight u).l2Mul P A H) ((W.derivWeight u).l2Mul P A H) u _
    ((W.scale (1 / 2)).l2Mul_exp_isBigO P A H u) (W.l2Mul_exp_isBigO P A H u)
    (fun v => W.yOp_sub P A H hs u v) hYb
  refine h.congr_left (fun h => ?_)
  rw [W.tOp_eq_comp, W.tOp_eq_comp]
  rfl

theorem ComplexFibreSmoothWeight.psiOp_comm_mOp (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) : W.psiOp P A H * W.mOp P A H u = W.mOp P A H u * W.psiOp P A H := by
  rw [← W.bOp_mul_bOp, ← mul_assoc, W.psiOp_comm_bOp, mul_assoc, W.psiOp_comm_bOp, mul_assoc]

theorem ComplexFibreSmoothWeight.inner_tBasis_psiOp (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ)
    (i : ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P (W.conformalArea A u) H) :
    ⟪W.tBasis P A H u i, W.psiOp P A H (W.tBasis P A H u i)⟫_ℂ =
      ⟪complexFibreIntegratedResolventHilbertBasis C σ hSmooth L P (W.conformalArea A u) H i,
        (W.scale (1 / 2)).l2Mul P (W.conformalArea A u) H
          (complexFibreIntegratedResolventHilbertBasis C σ hSmooth L P (W.conformalArea A u) H i)⟫_ℂ := by
  obtain ⟨b, hb⟩ : ∃ b, b =
      complexFibreIntegratedResolventHilbertBasis C σ hSmooth L P (W.conformalArea A u) H i :=
    ⟨_, rfl⟩
  rw [W.tBasis_apply, ← hb]
  obtain ⟨x, hx⟩ : ∃ x, x = W.conformalTransportInv P A H u b := ⟨_, rfl⟩
  have hιx : W.conformalTransport P A H u x = b := by
    rw [hx]; exact W.conformalTransport_transportInv P A H u b
  rw [← hx]
  have h1 : W.bOp P A H u (W.psiOp P A H (W.bOp P A H u x)) =
      W.mOp P A H u (W.psiOp P A H x) := by
    have hc := congrArg (fun T : E →L[ℂ] E => T (W.bOp P A H u x)) (W.psiOp_comm_bOp P A H u)
    simp only [ContinuousLinearMap.mul_apply] at hc
    rw [← hc]
    have hc2 := congrArg (fun T : E →L[ℂ] E => T x) (W.psiOp_comm_mOp P A H u)
    simp only [ContinuousLinearMap.mul_apply] at hc2
    rw [← hc2, ← W.bOp_mul_bOp, ContinuousLinearMap.mul_apply]
  rw [W.bOp_symm, h1, ComplexFibreSmoothWeight.mOp, ← W.inner_conformalTransport, hιx,
    ComplexFibreSmoothWeight.psiOp, W.conformalTransport_l2Mul, hιx]

/-- The heat trace `θ_u(t) = ∑ e^{-t λ_i(u)}` of the actual metric `e^{uΦ}A`
(the repo's spectral sum, zero modes included). -/
def ComplexFibreSmoothWeight.heatTrace (W : ComplexFibreSmoothWeight C σ hSmooth L) (t u : ℝ) : ℝ :=
  ∑' i, Real.exp (-t * W.lam P A H u i)

/-- `t ∑ λ_i e^{-tλ_i} ⟨e_i, M_Φ e_i⟩_{A_u}`, i.e. `-t ∂_t W_u(t)` for the weighted trace. -/
def ComplexFibreSmoothWeight.heatVariation (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (t u : ℝ) : ℝ :=
  ∑' i, t * W.lam P A H u i * Real.exp (-t * W.lam P A H u i) *
    (⟪complexFibreIntegratedResolventHilbertBasis C σ hSmooth L P (W.conformalArea A u) H i,
      W.l2Mul P (W.conformalArea A u) H
        (complexFibreIntegratedResolventHilbertBasis C σ hSmooth L P (W.conformalArea A u) H i)⟫_ℂ).re

theorem ComplexFibreSmoothWeight.nu_eq (W : ComplexFibreSmoothWeight C σ hSmooth L) (t u : ℝ)
    (i : ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P (W.conformalArea A u) H) :
    W.nu P A H (t / 2) u i = (1 + t / 2 * W.lam P A H u i)⁻¹ := rfl

theorem ComplexFibreSmoothWeight.one_add_pos (W : ComplexFibreSmoothWeight C σ hSmooth L)
    {t : ℝ} (ht : 0 < t) (u : ℝ)
    (i : ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P (W.conformalArea A u) H) :
    0 < 1 + t / 2 * W.lam P A H u i := by
  have hl := complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg C σ hSmooth L P
    (W.conformalArea A u) H i
  have := mul_nonneg (div_pos ht two_pos).le hl
  linarith

/-- The trace-derivative form of the heat variation (Hellmann–Feynman for `T_u`). -/
theorem ComplexFibreSmoothWeight.heatVariation_eq (W : ComplexFibreSmoothWeight C σ hSmooth L)
    {t : ℝ} (ht : 0 < t) (u : ℝ) :
    W.heatVariation P A H t u = TraceTaylor.traceDeriv (W.tBasis P A H u)
      (fun i => heatG' (W.nu P A H (t / 2) u i)) (W.tDeriv P A H (t / 2) u) := by
  have hs : 0 < t / 2 := div_pos ht two_pos
  symm
  unfold TraceTaylor.traceDeriv ComplexFibreSmoothWeight.heatVariation
  congr 1
  funext i
  -- the Hellmann–Feynman identity for `T_u`
  have hB' : ((W.scale (1 / 2)).derivWeight u).l2Mul P A H = W.psiOp P A H * W.bOp P A H u :=
    (W.scale (1 / 2)).derivWeight_l2Mul P A H u
  have hM' : (W.derivWeight u).l2Mul P A H =
      (2 : ℂ) • (W.psiOp P A H * (W.bOp P A H u * W.bOp P A H u)) := by
    rw [W.derivWeight_l2Mul P A H u, W.bOp_mul_bOp, W.l2Mul_eq_two_psiOp,
      ContinuousLinearMap.smul_comp]
    rfl
  have hT' : W.tDeriv P A H (t / 2) u =
      (W.psiOp P A H * W.bOp P A H u) * W.yOp P A H (t / 2) u * W.bOp P A H u +
      W.bOp P A H u * (-(W.yOp P A H (t / 2) u * ((2 : ℂ) • (W.psiOp P A H *
        (W.bOp P A H u * W.bOp P A H u))) * W.yOp P A H (t / 2) u)) * W.bOp P A H u +
      W.bOp P A H u * W.yOp P A H (t / 2) u * (W.psiOp P A H * W.bOp P A H u) := by
    rw [ComplexFibreSmoothWeight.tDeriv, hB', hM']
  have hHF := inner_conj_deriv_eigen (W.bOp P A H u) (W.yOp P A H (t / 2) u) (W.psiOp P A H)
    (W.yOp_symm P A H hs u) (W.bOp_symm P A H u) (W.psiOp_comm_bOp P A H u)
    (W.tBasis P A H u i) (W.nu P A H (t / 2) u i) (W.tOp_tBasis P A H hs u i)
  rw [hT', hHF, W.inner_tBasis_psiOp, W.l2Mul_eq_two_psiOp P (W.conformalArea A u) H,
    ContinuousLinearMap.smul_apply, inner_smul_right]
  have hrel := heatG'_resolvent t (W.lam P A H u i) (W.one_add_pos P A H ht u i)
  rw [← W.nu_eq] at hrel
  simp only [Complex.re_ofReal_mul, Complex.mul_re, ComplexFibreSmoothWeight.psiOp] at *
  rw [← hrel]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
  ring


/-- **Conformal Duhamel / Hellmann–Feynman for heat traces.** For every `t > 0` and every `u`,
`d/du θ_u(t) = t ∑_i λ_i(u) e^{-tλ_i(u)} ⟨e_i(u), M_Φ e_i(u)⟩_{A_u}`. -/
theorem ComplexFibreSmoothWeight.heatTrace_hasDerivAt (W : ComplexFibreSmoothWeight C σ hSmooth L)
    {t : ℝ} (ht : 0 < t) (u : ℝ) :
    HasDerivAt (W.heatTrace P A H t) (W.heatVariation P A H t u) u := by
  have hs : 0 < t / 2 := div_pos ht two_pos
  obtain ⟨Kc, hKc⟩ := W.tOp_sq_diff P A H hs u
  have hG (v : ℝ) (j : ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P
      (W.conformalArea A v) H) :
      heatG (W.nu P A H (t / 2) v j) = Real.exp (-t * W.lam P A H v j) := by
    rw [W.nu_eq]; exact heatG_resolvent t _ (W.one_add_pos P A H ht v j)
  have hga : Summable (fun i => heatG (W.nu P A H (t / 2) u i)) := by
    simpa only [hG] using W.heat_summable P A H ht u
  have hg'a : Summable (fun i => |heatG' (W.nu P A H (t / 2) u i)|) := by
    refine Summable.of_nonneg_of_le (fun i => abs_nonneg _) (fun i => ?_)
      ((W.nu_sq_summable P A H hs u).mul_left 24)
    obtain ⟨h0, h1⟩ := heatG'_le (W.nu_mem P A H hs u i)
    rw [abs_of_nonneg h0]; exact h1
  have key := TraceTaylor.trace_hasDerivAt (W.tOp P A H (t / 2)) (W.tDeriv P A H (t / 2) u) u
    (W.heatTrace P A H t) (W.tBasis P A H u) (W.nu P A H (t / 2) u)
    (W.tOp_tBasis P A H hs u) heatG heatG' 48 Kc (Ioc 0 1) (W.nu_mem P A H hs u)
    heatG_taylor hga hg'a
    (by unfold ComplexFibreSmoothWeight.heatTrace; congr 1; funext i; rw [hG])
    (Eventually.of_forall fun h => ⟨_, W.tBasis P A H (u + h), W.nu P A H (t / 2) (u + h),
      W.tOp_symm P A H hs (u + h), W.tOp_tBasis P A H hs (u + h), W.nu_mem P A H hs (u + h),
      by simpa only [hG, abs_of_pos (Real.exp_pos _)] using W.heat_summable P A H ht (u + h),
      by unfold ComplexFibreSmoothWeight.heatTrace; congr 1; funext i; rw [hG]⟩)
    hKc (W.tOp_isLittleO P A H hs u)
  exact key.congr_deriv (W.heatVariation_eq P A H ht u).symm

theorem ComplexFibreSmoothWeight.abs_heatVariation_le (W : ComplexFibreSmoothWeight C σ hSmooth L)
    {t : ℝ} (ht : 0 < t) (u : ℝ) :
    |W.heatVariation P A H t u| ≤
      24 * sqSum (W.tBasis P A H u) (W.tOp P A H (t / 2) u) * ‖W.tDeriv P A H (t / 2) u‖ := by
  have hs : 0 < t / 2 := div_pos ht two_pos
  have hg'a : Summable (fun i => |heatG' (W.nu P A H (t / 2) u i)|) := by
    refine Summable.of_nonneg_of_le (fun i => abs_nonneg _) (fun i => ?_)
      ((W.nu_sq_summable P A H hs u).mul_left 24)
    obtain ⟨h0, h1⟩ := heatG'_le (W.nu_mem P A H hs u i)
    rw [abs_of_nonneg h0]; exact h1
  rw [W.heatVariation_eq P A H ht u]
  refine (TraceTaylor.abs_traceDeriv_le _ _ hg'a _).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hsq : sqSum (W.tBasis P A H u) (W.tOp P A H (t / 2) u) =
      ∑' i, W.nu P A H (t / 2) u i ^ 2 := by
    unfold sqSum; congr 1; funext i
    rw [W.tOp_tBasis P A H hs, norm_smul, (W.tBasis P A H u).orthonormal.norm_eq_one, mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hsq, ← tsum_mul_left]
  refine hg'a.tsum_le_tsum (fun i => ?_) ((W.nu_sq_summable P A H hs u).mul_left 24)
  obtain ⟨h0, h1⟩ := heatG'_le (W.nu_mem P A H hs u i)
  rw [abs_of_nonneg h0]; exact h1

theorem ComplexFibreSmoothWeight.norm_mOp_le (W : ComplexFibreSmoothWeight C σ hSmooth L)
    {u : ℝ} (hu : |u| ≤ 1) : ‖W.mOp P A H u‖ ≤ Real.exp W.bound := by
  refine ((W.expWeight u).l2Mul_norm_le P A H).trans ?_
  change Real.exp (|u| * W.bound) ≤ _
  rw [Real.exp_le_exp]
  nlinarith [W.bound_nonneg, abs_nonneg u]

/-- Uniform Hilbert–Schmidt bound for `T_u`, `u ∈ [-1, 1]`. -/
theorem ComplexFibreSmoothWeight.sqSum_tOp_uniform (W : ComplexFibreSmoothWeight C σ hSmooth L)
    {s : ℝ} (hs : 0 < s) : ∃ Cs : ℝ, ∀ u : ℝ, |u| ≤ 1 →
      sqSum (W.tBasis P A H u) (W.tOp P A H s u) ≤ Cs := by
  obtain ⟨KY, hKYdef⟩ : ∃ KY : ℝ, KY = ‖Jg‖ * ((min (Real.exp (-((|(0 : ℝ)| + 1) * W.bound))) s)⁻¹ *
      ‖(Jg).adjoint‖) := ⟨_, rfl⟩
  obtain ⟨KB, hKBdef⟩ : ∃ KB : ℝ, KB = Real.exp ((|(0 : ℝ)| + 1) * W.bound) := ⟨_, rfl⟩
  obtain ⟨S0, hS0def⟩ : ∃ S0 : ℝ, S0 = sqSum (W.tBasis P A H 0) (W.yOp P A H s 0) := ⟨_, rfl⟩
  refine ⟨KB ^ 2 * (KB ^ 2 * (2 * S0 + 2 * ((KY * (Real.exp W.bound + 1)) ^ 2 * S0))), ?_⟩
  intro u hu
  have hv : |u - 0| ≤ 1 := by rwa [sub_zero]
  have hB : ‖W.bOp P A H u‖ ≤ KB := hKBdef ▸ W.norm_bOp_le P A H 0 hv
  have hY : ‖W.yOp P A H s u‖ ≤ KY := hKYdef ▸ W.norm_yOp_le P A H hs 0 hv
  have hS0 : 0 ≤ S0 := hS0def ▸ sqSum_nonneg _ _
  have hdM : ‖W.mOp P A H u - W.mOp P A H 0‖ ≤ Real.exp W.bound + 1 := by
    refine (norm_sub_le _ _).trans (add_le_add (W.norm_mOp_le P A H hu) ?_)
    rw [W.mOp_zero]; exact ContinuousLinearMap.norm_id_le
  -- `Y_u = Y_0 + (-(Y_u (M_u - M_0))) Y_0`
  have hYeq : W.yOp P A H s u = W.yOp P A H s 0 +
      (-((W.yOp P A H s u).comp (W.mOp P A H u - W.mOp P A H 0))).comp (W.yOp P A H s 0) := by
    have := W.yOp_sub P A H hs 0 u
    rw [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_assoc, ← this]; abel
  have hY0 := W.yOp_sq_summable P A H hs 0
  obtain ⟨hRs, hRb⟩ := sqSum_comp_left (W.tBasis P A H 0)
    (-((W.yOp P A H s u).comp (W.mOp P A H u - W.mOp P A H 0))) _ hY0
  obtain ⟨hYus, hYub⟩ := sqSum_add (W.tBasis P A H 0) _ _ hY0 hRs
  rw [← hYeq] at hYus hYub
  have hnorm : ‖-((W.yOp P A H s u).comp (W.mOp P A H u - W.mOp P A H 0))‖ ≤
      KY * (Real.exp W.bound + 1) := by
    rw [norm_neg]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hY hdM (norm_nonneg _) ((norm_nonneg _).trans hY))
  have hYu0 : sqSum (W.tBasis P A H 0) (W.yOp P A H s u) ≤
      2 * S0 + 2 * ((KY * (Real.exp W.bound + 1)) ^ 2 * S0) := by
    rw [← hS0def] at hYub hRb
    have : ‖-((W.yOp P A H s u).comp (W.mOp P A H u - W.mOp P A H 0))‖ ^ 2 ≤
        (KY * (Real.exp W.bound + 1)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    nlinarith [mul_le_mul_of_nonneg_right this hS0]
  -- basis change `e^{(u)} ← e^{(0)}`
  have hchange := complexHilbertBasis_comp_right_square_sum (W.tBasis P A H u) (W.tBasis P A H 0)
    (W.tBasis P A H 0) (W.yOp P A H s u) (ContinuousLinearMap.id ℂ E) hYus
  simp only [ContinuousLinearMap.comp_id] at hchange
  have hYuu : sqSum (W.tBasis P A H u) (W.yOp P A H s u) ≤
      2 * S0 + 2 * ((KY * (Real.exp W.bound + 1)) ^ 2 * S0) := by
    refine hchange.2.trans ?_
    have hid1 : ‖ContinuousLinearMap.id ℂ E‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hid : ‖ContinuousLinearMap.id ℂ E‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (ContinuousLinearMap.id ℂ E)]
    have h0 : 0 ≤ sqSum (W.tBasis P A H 0) (W.yOp P A H s u) := sqSum_nonneg _ _
    exact (mul_le_mul_of_nonneg_right hid h0).trans (by rw [one_mul]; exact hYu0)
  obtain ⟨h1a, h1b⟩ := sqSum_comp_right (W.tBasis P A H u) (W.yOp P A H s u) (W.bOp P A H u)
    hchange.1
  obtain ⟨h2a, h2b⟩ := sqSum_comp_left (W.tBasis P A H u) (W.bOp P A H u) _ h1a
  rw [W.tOp_eq_comp]
  have hB2 : ‖W.bOp P A H u‖ ^ 2 ≤ KB ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hB 2
  have n1 := sqSum_nonneg (W.tBasis P A H u) ((W.yOp P A H s u).comp (W.bOp P A H u))
  have n2 := sqSum_nonneg (W.tBasis P A H u) (W.yOp P A H s u)
  calc _ ≤ ‖W.bOp P A H u‖ ^ 2 * sqSum (W.tBasis P A H u) ((W.yOp P A H s u).comp (W.bOp P A H u)) := h2b
    _ ≤ KB ^ 2 * (KB ^ 2 * (2 * S0 + 2 * ((KY * (Real.exp W.bound + 1)) ^ 2 * S0))) := by
        refine mul_le_mul hB2 (h1b.trans (mul_le_mul hB2 hYuu n2 (sq_nonneg _))) n1 (sq_nonneg _)

/-- Uniform operator bound for `T'_u`, `u ∈ [-1, 1]`. -/
theorem ComplexFibreSmoothWeight.tDeriv_uniform (W : ComplexFibreSmoothWeight C σ hSmooth L)
    {s : ℝ} (hs : 0 < s) : ∃ Cd : ℝ, ∀ u : ℝ, |u| ≤ 1 → ‖W.tDeriv P A H s u‖ ≤ Cd := by
  obtain ⟨KY, hKYdef⟩ : ∃ KY : ℝ, KY = ‖Jg‖ * ((min (Real.exp (-((|(0 : ℝ)| + 1) * W.bound))) s)⁻¹ *
      ‖(Jg).adjoint‖) := ⟨_, rfl⟩
  obtain ⟨KB, hKBdef⟩ : ∃ KB : ℝ, KB = Real.exp ((|(0 : ℝ)| + 1) * W.bound) := ⟨_, rfl⟩
  set Kp := ‖W.psiOp P A H‖
  set Kf := ‖W.l2Mul P A H‖
  refine ⟨(Kp * KB) * KY * KB + KB * (KY * (Kf * Real.exp W.bound) * KY) * KB +
    KB * KY * (Kp * KB), ?_⟩
  intro u hu
  have hv : |u - 0| ≤ 1 := by rwa [sub_zero]
  have hB : ‖W.bOp P A H u‖ ≤ KB := hKBdef ▸ W.norm_bOp_le P A H 0 hv
  have hY : ‖W.yOp P A H s u‖ ≤ KY := hKYdef ▸ W.norm_yOp_le P A H hs 0 hv
  have hY0 : 0 ≤ KY := (norm_nonneg _).trans hY
  have hB0 : 0 ≤ KB := (norm_nonneg _).trans hB
  have hB' : ‖((W.scale (1 / 2)).derivWeight u).l2Mul P A H‖ ≤ Kp * KB := by
    rw [(W.scale (1 / 2)).derivWeight_l2Mul P A H u]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left hB (norm_nonneg _))
  have hM' : ‖(W.derivWeight u).l2Mul P A H‖ ≤ Kf * Real.exp W.bound := by
    rw [W.derivWeight_l2Mul P A H u]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (W.norm_mOp_le P A H hu) (norm_nonneg _))
  have hM'0 : 0 ≤ Kf * Real.exp W.bound := (norm_nonneg _).trans hM'
  have hB'0 : 0 ≤ Kp * KB := (norm_nonneg _).trans hB'
  unfold ComplexFibreSmoothWeight.tDeriv
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul hB' hY (norm_nonneg _) hB'0)) hB (norm_nonneg _) (by positivity))
  · refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul hB ?_ (norm_nonneg _) hB0)) hB (norm_nonneg _) (by positivity))
    rw [norm_neg]
    refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul hY hM' (norm_nonneg _) hY0)) hY (norm_nonneg _) (by positivity))
  · refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul hB hY (norm_nonneg _) hB0)) hB' (norm_nonneg _) (by positivity))

/-- **Integrated conformal Duhamel identity.** For `t > 0`,
`θ_1(t) - θ_0(t) = ∫₀¹ t ∑_i λ_i(u) e^{-tλ_i(u)} ⟨e_i(u), M_Φ e_i(u)⟩_{A_u} du`, where
`θ_u(t) = ∑_i e^{-tλ_i(u)}` is the heat trace of the actual metric `e^{uΦ}A`. -/
theorem ComplexFibreSmoothWeight.heatTrace_sub_eq_integral
    (W : ComplexFibreSmoothWeight C σ hSmooth L) {t : ℝ} (ht : 0 < t) :
    W.heatTrace P A H t 1 - W.heatTrace P A H t 0 =
      ∫ u in (0 : ℝ)..1, W.heatVariation P A H t u := by
  have hs : 0 < t / 2 := div_pos ht two_pos
  have hderiv (u : ℝ) := W.heatTrace_hasDerivAt P A H ht u
  have hdfun : W.heatVariation P A H t = deriv (W.heatTrace P A H t) := by
    funext u; exact (hderiv u).deriv.symm
  obtain ⟨Cs, hCs⟩ := W.sqSum_tOp_uniform P A H hs
  obtain ⟨Cd, hCd⟩ := W.tDeriv_uniform P A H hs
  have hint : IntervalIntegrable (W.heatVariation P A H t) MeasureTheory.volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    refine MeasureTheory.IntegrableOn.of_bound measure_Icc_lt_top
      (by rw [hdfun]; exact (measurable_deriv _).aestronglyMeasurable) (24 * Cs * Cd) ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Icc).2
      (Filter.Eventually.of_forall fun u hu => ?_)
    have hu' : |u| ≤ 1 := by rw [_root_.abs_le]; constructor <;> linarith [hu.1, hu.2]
    rw [Real.norm_eq_abs]
    refine (W.abs_heatVariation_le P A H ht u).trans ?_
    have h1 := hCs u hu'
    have h2 := hCd u hu'
    have h0 := sqSum_nonneg (W.tBasis P A H u) (W.tOp P A H (t / 2) u)
    have h3 := norm_nonneg (W.tDeriv P A H (t / 2) u)
    have hCs0 : 0 ≤ Cs := h0.trans h1
    exact mul_le_mul (by linarith) h2 h3 (by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u) hint]

end ArithCoh.Archimedean
