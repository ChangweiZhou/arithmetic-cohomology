module

public import RequestProject.Archimedean.Imported.EllipticPDE.CompactSelfAdjointSpectrum
public import RequestProject.Archimedean.OrthogonalFamilyHilbertBasis

/-!
# Generic Hilbert-space spectral lemmas for the Green expansion (M14, G02 / T2-b)

Abstract statements, with every operator and vector a variable:

* `arakelovCompactEigenbasis`: a compact self-adjoint injective operator `R` on a complex
  Hilbert space has a Hilbert basis of eigenvectors, indexed by `Σ μ, Fin (dim V_μ)`;
  the eigenvalue of the basis vector `a` is the real number `a.1.re`.
* `arakelovCompact_eigen_finite`: for a compact operator, an orthonormal eigenfamily has
  only finitely many members with eigenvalue of norm `≥ δ > 0` (discreteness).
* `arakelovResolvent_basis_inner` / `arakelovResolvent_hasSum`: if `u = R (u + f)` and `u`
  is orthogonal to the fixed vectors of `R`, then
  `u = Σ_a (μ_a / (1 - μ_a)) ⟪B a, f⟫ B a` (with `x / 0 = 0`). With `λ = μ⁻¹ - 1` this is
  `u = Σ_a λ_a⁻¹ ⟪B a, f⟫ B a`, the abstract form of `g = -Σ λ⁻¹ φ ⊗ φ̄`.
* `arakelovDiagonal_inner_bounds`: a diagonal operator with coefficients in `[0, c]` has
  quadratic form between `0` and `c ‖f‖²`.
-/

@[expose] public noncomputable section

open Module.End
open scoped InnerProductSpace

namespace ArithCoh.Archimedean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-! ### The coefficient identity for a resolvent relation -/

theorem arakelovResolvent_basis_inner {R : E →L[ℂ] E} (hR : IsSelfAdjoint R)
    {ι : Type*} (B : HilbertBasis ι ℂ E) (μ : ι → ℝ)
    (hB : ∀ i, R (B i) = (μ i : ℂ) • B i) (u f : E) (hu : u = R (u + f))
    (hker : ∀ i, μ i = 1 → ⟪B i, u⟫_ℂ = 0) (i : ι) :
    ⟪B i, u⟫_ℂ = ((μ i / (1 - μ i) : ℝ) : ℂ) * ⟪B i, f⟫_ℂ := by
  have h1 : ⟪B i, u⟫_ℂ = (μ i : ℂ) * (⟪B i, u⟫_ℂ + ⟪B i, f⟫_ℂ) := by
    have hs : ⟪R (B i), u + f⟫_ℂ = ⟪B i, R (u + f)⟫_ℂ := hR.isSymmetric (B i) (u + f)
    calc ⟪B i, u⟫_ℂ = ⟪B i, R (u + f)⟫_ℂ := by rw [← hu]
      _ = ⟪R (B i), u + f⟫_ℂ := hs.symm
      _ = _ := by rw [hB, inner_smul_left, Complex.conj_ofReal, inner_add_right]
  by_cases h : μ i = 1
  · rw [hker i h, h]
    simp
  · have h' : (1 : ℂ) - (μ i : ℂ) ≠ 0 := by
      intro h0
      apply h
      exact_mod_cast (sub_eq_zero.mp h0).symm
    rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
    field_simp
    linear_combination h1

/-- **Abstract Green expansion.** `u = Σ_a (μ_a/(1-μ_a)) ⟪B a, f⟫ B a`. -/
theorem arakelovResolvent_hasSum {R : E →L[ℂ] E} (hR : IsSelfAdjoint R)
    {ι : Type*} (B : HilbertBasis ι ℂ E) (μ : ι → ℝ)
    (hB : ∀ i, R (B i) = (μ i : ℂ) • B i) (u f : E) (hu : u = R (u + f))
    (hker : ∀ i, μ i = 1 → ⟪B i, u⟫_ℂ = 0) :
    HasSum (fun i => (((μ i / (1 - μ i) : ℝ) : ℂ) * ⟪B i, f⟫_ℂ) • B i) u := by
  have h := B.hasSum_repr u
  simp only [B.repr_apply_apply] at h
  convert h using 2 with i
  rw [arakelovResolvent_basis_inner hR B μ hB u f hu hker i]

/-- With `λ = μ⁻¹ - 1` (the eigenvalue of `L` when `R = (1 + L)⁻¹`), the coefficient
`μ/(1-μ)` is `λ⁻¹`, for every `μ` (both sides vanish at `μ = 0` and `μ = 1`). -/
theorem arakelovResolvent_coeff_eq_inv (μ : ℝ) (hμ : μ ≠ 0) :
    μ / (1 - μ) = (μ⁻¹ - 1)⁻¹ := by
  rw [show μ⁻¹ - 1 = (1 - μ) / μ by field_simp, inv_div]

/-! ### A Hilbert eigenbasis of a compact self-adjoint injective operator -/

section Eigenbasis
variable (R : E →L[ℂ] E) (hc : IsCompactOperator R) (hs : IsSelfAdjoint R)
  (hinj : Function.Injective R)

/-- The eigenspaces of `R`. -/
abbrev arakelovEigenspace (μ : ℂ) : Submodule ℂ E := eigenspace (R : E →ₗ[ℂ] E) μ

include hc hinj in
theorem arakelovEigenspace_finiteDimensional (μ : ℂ) :
    FiniteDimensional ℂ (arakelovEigenspace R μ) := by
  by_cases hμ : μ = 0
  · subst hμ
    have h0 : arakelovEigenspace R 0 = ⊥ := by
      rw [arakelovEigenspace, eigenspace_zero]
      exact LinearMap.ker_eq_bot.mpr hinj
    rw [h0]
    infer_instance
  · exact ContinuousLinearMap.finite_dimensional_eigenspace hc μ hμ

/-- The index set: an eigenvalue together with an index into an orthonormal basis of its
(finite-dimensional) eigenspace. -/
def ArakelovEigenbasisIndex : Type _ :=
  Σ μ : ℂ, Fin (Module.finrank ℂ (arakelovEigenspace R μ))

/-- **The Hilbert eigenbasis.** -/
def arakelovCompactEigenbasis : HilbertBasis (ArakelovEigenbasisIndex R) ℂ E :=
  haveI := arakelovEigenspace_finiteDimensional R hc hinj
  orthogonalFamilyHilbertBasis (arakelovEigenspace R)
    (fun μ => stdOrthonormalBasis ℂ (arakelovEigenspace R μ))
    hs.isSymmetric.orthogonalFamily_eigenspaces
    (ContinuousLinearMap.topologicalClosure_iSup_eigenspaces_eq_top hc hs.isSymmetric)

include hc hs hinj

theorem arakelovCompactEigenbasis_mem (a : ArakelovEigenbasisIndex R) :
    arakelovCompactEigenbasis R hc hs hinj a ∈ arakelovEigenspace R a.1 := by
  haveI := arakelovEigenspace_finiteDimensional R hc hinj
  exact orthogonalFamilyHilbertBasis_mem _ _ _ _ a

theorem arakelovCompactEigenbasis_apply_complex (a : ArakelovEigenbasisIndex R) :
    R (arakelovCompactEigenbasis R hc hs hinj a) = a.1 • arakelovCompactEigenbasis R hc hs hinj a :=
  mem_eigenspace_iff.mp (arakelovCompactEigenbasis_mem R hc hs hinj a)

theorem arakelovCompactEigenbasis_hasEigenvector (a : ArakelovEigenbasisIndex R) :
    HasEigenvector (R : E →ₗ[ℂ] E) a.1 (arakelovCompactEigenbasis R hc hs hinj a) := by
  refine ⟨arakelovCompactEigenbasis_mem R hc hs hinj a, ?_⟩
  intro hz
  have hn := (arakelovCompactEigenbasis R hc hs hinj).orthonormal.1 a
  rw [hz, norm_zero] at hn
  exact zero_ne_one hn

theorem arakelovCompactEigenbasis_eigenvalue_real (a : ArakelovEigenbasisIndex R) :
    ((a.1.re : ℝ) : ℂ) = a.1 :=
  Complex.conj_eq_iff_re.mp (hs.isSymmetric.conj_eigenvalue_eq_self
    (hasEigenvalue_of_hasEigenvector (arakelovCompactEigenbasis_hasEigenvector R hc hs hinj a)))

/-- The basis vectors are eigenvectors with the REAL eigenvalue `a.1.re`. -/
theorem arakelovCompactEigenbasis_apply (a : ArakelovEigenbasisIndex R) :
    R (arakelovCompactEigenbasis R hc hs hinj a) =
      ((a.1.re : ℝ) : ℂ) • arakelovCompactEigenbasis R hc hs hinj a := by
  rw [arakelovCompactEigenbasis_eigenvalue_real R hc hs hinj a]
  exact arakelovCompactEigenbasis_apply_complex R hc hs hinj a

theorem arakelovCompactEigenbasis_eigenvalue_ne_zero (a : ArakelovEigenbasisIndex R) :
    a.1 ≠ 0 := by
  intro h0
  have hv := arakelovCompactEigenbasis_apply_complex R hc hs hinj a
  rw [h0, zero_smul] at hv
  have hz : arakelovCompactEigenbasis R hc hs hinj a = 0 := hinj (by rw [hv, map_zero])
  exact (arakelovCompactEigenbasis_hasEigenvector R hc hs hinj a).2 hz

end Eigenbasis

/-! ### Discreteness: finitely many eigenvalues of size `≥ δ` -/

omit [CompleteSpace E] in
theorem arakelovCompact_eigen_finite {R : E →L[ℂ] E} (hc : IsCompactOperator R)
    {ι : Type*} {e : ι → E} (he : Orthonormal ℂ e) (μ : ι → ℂ)
    (hμ : ∀ i, R (e i) = μ i • e i) {δ : ℝ} (hδ : 0 < δ) :
    {i | δ ≤ ‖μ i‖}.Finite := by
  by_contra hinf
  let S := {i | δ ≤ ‖μ i‖}
  have hS : S.Infinite := hinf
  let g : ℕ ↪ S := hS.to_subtype.natEmbedding
  let x : ℕ → E := fun n => R (e (g n).1)
  have hK := hc.isCompact_closure_image_closedBall (1 : ℝ)
  have hx : ∀ n, x n ∈ closure ((R : E → E) '' Metric.closedBall 0 1) := by
    intro n
    apply subset_closure
    refine ⟨e (g n).1, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, he.1]
  obtain ⟨y, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hx
  have hcauchy := hlim.cauchySeq
  rw [Metric.cauchySeq_iff] at hcauchy
  obtain ⟨N, hN⟩ := hcauchy δ hδ
  have hne : (g (φ N)).1 ≠ (g (φ (N + 1))).1 := by
    intro h
    have := g.injective (Subtype.ext h)
    have := hφ.injective this
    omega
  have hd : dist (x (φ N)) (x (φ (N + 1))) < δ := hN N le_rfl (N + 1) (by omega)
  have hsq : ‖x (φ N) - x (φ (N + 1))‖ ^ 2 =
      ‖μ (g (φ N)).1‖ ^ 2 + ‖μ (g (φ (N + 1))).1‖ ^ 2 := by
    simp only [x, hμ]
    rw [@norm_sub_sq ℂ, inner_smul_left, inner_smul_right, he.2 hne, mul_zero, mul_zero,
      norm_smul, norm_smul, he.1, he.1]
    simp
  have h1 : δ ≤ ‖μ (g (φ N)).1‖ := (g (φ N)).2
  have h2 : δ ≤ ‖μ (g (φ (N + 1))).1‖ := (g (φ (N + 1))).2
  rw [dist_eq_norm] at hd
  have hd2 : ‖x (φ N) - x (φ (N + 1))‖ ^ 2 < δ ^ 2 := by
    have := norm_nonneg (x (φ N) - x (φ (N + 1)))
    nlinarith
  nlinarith

/-! ### Quadratic form of a diagonal operator -/

omit [CompleteSpace E] in
theorem arakelovDiagonal_inner_bounds {ι : Type*} (B : HilbertBasis ι ℂ E) (c : ι → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hc0 : ∀ i, 0 ≤ c i) (hcC : ∀ i, c i ≤ C) (f w : E)
    (hw : HasSum (fun i => ((c i : ℂ) * ⟪B i, f⟫_ℂ) • B i) w) :
    0 ≤ (⟪f, w⟫_ℂ).re ∧ (⟪f, w⟫_ℂ).re ≤ C * ‖f‖ ^ 2 := by
  have h1 := hw.mapL (innerSL ℂ f)
  have hterm : ∀ i, (innerSL ℂ f) (((c i : ℂ) * ⟪B i, f⟫_ℂ) • B i) =
      ((c i * ‖⟪B i, f⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    rw [innerSL_apply_apply, inner_smul_right, ← inner_conj_symm (B i) f, mul_assoc,
      RCLike.conj_mul, RCLike.norm_conj]
    push_cast
    rfl
  simp only [hterm, innerSL_apply_apply] at h1
  have h2 : HasSum (fun i => c i * ‖⟪B i, f⟫_ℂ‖ ^ 2) (⟪f, w⟫_ℂ).re := by
    have := h1.mapL Complex.reCLM
    simp only [Complex.reCLM_apply, Complex.ofReal_re] at this
    exact this
  have hbes := B.orthonormal.inner_products_summable (x := f)
  have hle := B.orthonormal.tsum_inner_products_le (x := f)
  constructor
  · exact h2.nonneg fun i => mul_nonneg (hc0 i) (sq_nonneg _)
  · have h3 : HasSum (fun i => C * ‖⟪B i, f⟫_ℂ‖ ^ 2) (C * ∑' i, ‖⟪B i, f⟫_ℂ‖ ^ 2) :=
      hbes.hasSum.mul_left C
    calc (⟪f, w⟫_ℂ).re ≤ C * ∑' i, ‖⟪B i, f⟫_ℂ‖ ^ 2 :=
          hasSum_le (fun i => mul_le_mul_of_nonneg_right (hcC i) (sq_nonneg _)) h2 h3
      _ ≤ C * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_left hle hC

/-! ### Spectral gap from discreteness -/

/-- If `0 < μ i` and only finitely many `μ i ≥ 1/2`, the numbers `μ i⁻¹ - 1` with `μ i < 1`
are bounded below by a positive constant. -/
theorem arakelovSpectralGap {ι : Type*} (μ : ι → ℝ) (hpos : ∀ i, 0 < μ i)
    (hfin : {i | (1 / 2 : ℝ) ≤ μ i}.Finite) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ i, μ i < 1 → γ ≤ (μ i)⁻¹ - 1 := by
  classical
  let T : Finset ι := hfin.toFinset.filter (fun i => μ i < 1)
  have hm : ∃ m : ℝ, m < 1 ∧ 1 / 2 ≤ m ∧ ∀ i ∈ T, μ i ≤ m := by
    rcases T.eq_empty_or_nonempty with hT | hT
    · exact ⟨1 / 2, by norm_num, le_rfl, by simp [hT]⟩
    · obtain ⟨j, hj, hjmax⟩ := T.exists_max_image μ hT
      have hj1 : μ j < 1 := (Finset.mem_filter.mp hj).2
      exact ⟨max (1 / 2) (μ j), max_lt (by norm_num) hj1, le_max_left _ _,
        fun i hi => (hjmax i hi).trans (le_max_right _ _)⟩
  obtain ⟨m, hm1, hm2, hmT⟩ := hm
  have hm0 : 0 < m := by linarith
  refine ⟨m⁻¹ - 1, by rw [sub_pos, one_lt_inv₀ hm0]; exact hm1, ?_⟩
  intro i hi
  have hle : μ i ≤ m := by
    by_cases h : (1 / 2 : ℝ) ≤ μ i
    · exact hmT i (Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr h, hi⟩)
    · linarith
  have := inv_anti₀ (hpos i) hle
  linarith

/-! ### The off-diagonal sum bound (abstract form of the T2-b spectral step) -/

omit [CompleteSpace E] in
/-- For an operator `T` with `0 ≤ re⟪x, T x⟫ ≤ c ‖x‖²` and vectors `v₁ … v_r`,
`Σ_{k ≠ l} re⟪v_k, -T v_l⟫ ≤ c Σ_k ‖v_k‖²`. With `-T` the Green operator `g` and
`v_k = K_n(P_k, ·)` this is the estimate `Σ_{k≠l} g̃_n(P_k, P_l) ≤ (1/inf λ) Σ_k ∫ K_n(P_k,R)²`
of p. 399. -/
theorem arakelovOffDiagonal_sum_le (T : E →L[ℂ] E) {c : ℝ}
    (hpos : ∀ x, 0 ≤ (⟪x, T x⟫_ℂ).re) (hle : ∀ x, (⟪x, T x⟫_ℂ).re ≤ c * ‖x‖ ^ 2)
    {r : ℕ} (v : Fin r → E) :
    (∑ k, ∑ l ∈ Finset.univ.erase k, (⟪v k, -T (v l)⟫_ℂ).re) ≤ c * ∑ k, ‖v k‖ ^ 2 := by
  classical
  have hsplit : ∀ k, (∑ l ∈ Finset.univ.erase k, (⟪v k, -T (v l)⟫_ℂ).re) =
      (∑ l, (⟪v k, -T (v l)⟫_ℂ).re) - (⟪v k, -T (v k)⟫_ℂ).re := by
    intro k
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ k)]
  simp only [hsplit, Finset.sum_sub_distrib]
  have hfull : (∑ k, ∑ l, (⟪v k, -T (v l)⟫_ℂ).re) =
      -(⟪∑ k, v k, T (∑ l, v l)⟫_ℂ).re := by
    rw [map_sum, sum_inner]
    simp only [inner_sum, inner_neg_right, Complex.neg_re, Finset.sum_neg_distrib,
      Complex.re_sum]
  rw [hfull]
  have h1 := hpos (∑ k, v k)
  have h2 : (∑ k, (⟪v k, -T (v k)⟫_ℂ).re) ≥ -(c * ∑ k, ‖v k‖ ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro k _
    rw [inner_neg_right, Complex.neg_re]
    linarith [hle (v k)]
  linarith

omit [CompleteSpace E] in
/-- Bookkeeping for a reduced inverse `G` on a closed subspace `N`: if `u = G (k • f)` with
`f, u ∈ N`, then `(-k) • G (Π_N f) = -u`. -/
theorem arakelovReducedInverse_neg_smul (N : Submodule ℂ E) [N.HasOrthogonalProjection]
    (G : N →L[ℂ] N) (k : ℂ) (f u : E) (hf : f ∈ N) (hu : u ∈ N)
    (huniq : (⟨u, hu⟩ : N) = G (k • (⟨f, hf⟩ : N))) :
    (-k) • ((G (N.orthogonalProjection f) : N) : E) = -u := by
  have hproj : N.orthogonalProjection f = ⟨f, hf⟩ :=
    Submodule.orthogonalProjection_mem_subspace_eq_self (⟨f, hf⟩ : N)
  rw [hproj]
  have h1 : (⟨u, hu⟩ : N) = k • G ⟨f, hf⟩ := by rw [huniq, map_smul]
  have h2 : u = k • ((G ⟨f, hf⟩ : N) : E) := by
    have := congrArg Subtype.val h1
    rw [Submodule.coe_smul] at this
    exact this
  rw [h2, neg_smul]

end ArithCoh.Archimedean
