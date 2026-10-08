/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alejandro Soto Franco
-/

/-
Modified for RequestProject on 2026-10-08: extracted the closed-range and adjoint
producer unchanged in mathematical scope, and replaced the newer Fredholm import
with the existing Lean 4.28 compact-operator module. Original theorem names remain.
Source: https://github.com/alejandro-soto-franco/EllipticPDE
Commit: ae5e3390b889404f64f1a308f4934c72c60556d9
Original: lean/EllipticPdes/Fredholm/CompactOperator.lean
The full upstream source, manifest and Apache 2.0 license are retained in upstream/.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Compact

@[expose] public section

open InnerProductSpace
open scoped RealInnerProductSpace

noncomputable section

/-! ### Riesz theory for `1 - K` with `K` compact on a Hilbert space -/

section RieszTheory

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The kernel of `1 - K` is the eigenspace of `K` at the eigenvalue `1`. -/
lemma ContinuousLinearMap.ker_one_sub_eq_eigenspace (K : E →L[𝕜] E) :
    LinearMap.ker (1 - K : E →L[𝕜] E).toLinearMap = Module.End.eigenspace K.toLinearMap 1 := by
  ext u
  simp only [LinearMap.mem_ker, Module.End.mem_eigenspace_iff, one_smul,
    ContinuousLinearMap.coe_coe, sub_apply, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_apply]
  rw [sub_eq_zero, eq_comm]

/-- A bounded-below failure on a subspace yields unit vectors of the subspace with arbitrarily
small image. -/
lemma exists_unit_mem_norm_apply_lt {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {T : E →L[𝕜] F} {S : Submodule 𝕜 E} (h : ¬∃ c : ℝ, 0 < c ∧ ∀ x ∈ S, c * ‖x‖ ≤ ‖T x‖)
    {ε : ℝ} (hε : 0 < ε) : ∃ x ∈ S, ‖x‖ = 1 ∧ ‖T x‖ < ε := by
  push Not at h
  obtain ⟨x, hx, hlt⟩ := h ε hε
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hlt
  refine ⟨(‖x‖⁻¹ : 𝕜) • x, S.smul_mem _ hx, norm_smul_inv_norm hx0, ?_⟩
  rw [map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_lt_iff₀
    (norm_pos_iff.mpr hx0), mul_comm]
  exact hlt

/-- If `x n - K (x n) → 0` along a bounded sequence and `K` is compact, a subsequence of `x`
converges to a fixed point of `K`. -/
theorem IsCompactOperator.exists_tendsto_of_tendsto_sub_apply {K : E →L[𝕜] E}
    (hK : IsCompactOperator K) {x : ℕ → E} (hx : ∀ n, ‖x n‖ ≤ 1)
    (h0 : Filter.Tendsto (fun n => x n - K (x n)) Filter.atTop (nhds 0)) :
    ∃ (z : E) (φ : ℕ → ℕ), StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (nhds z) ∧
      K z = z := by
  have hmem : ∀ n, K (x n) ∈ closure (K.toLinearMap '' Metric.closedBall 0 1) := fun n =>
    subset_closure ⟨x n, by simpa using hx n, rfl⟩
  obtain ⟨w, -, φ, hφ, hw⟩ := (hK.isCompact_closure_image_closedBall 1).tendsto_subseq hmem
  have hxw : Filter.Tendsto (x ∘ φ) Filter.atTop (nhds w) := by
    simpa [Function.comp_def] using ((h0.comp hφ.tendsto_atTop).add hw :)
  exact ⟨w, φ, hφ, hxw, tendsto_nhds_unique ((K.continuous.tendsto w).comp hxw) hw⟩

/-- `1 - K` is **bounded below on the orthogonal complement of its kernel**: the main step of
the Riesz closed-range theorem, by the standard compactness contradiction. Normalised
`xₙ ∈ (ker(1-K))ᗮ` with `(1-K)xₙ → 0` have a subsequence converging to a unit vector of
`ker(1-K) ∩ (ker(1-K))ᗮ`. -/
theorem IsCompactOperator.exists_pos_bound_on_orthogonal_ker {K : E →L[𝕜] E}
    (hK : IsCompactOperator K) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ (LinearMap.ker (1 - K : E →L[𝕜] E).toLinearMap)ᗮ,
      c * ‖x‖ ≤ ‖(1 - K : E →L[𝕜] E) x‖ := by
  by_contra hcon
  choose y hymem hy1 hylt using fun n : ℕ => exists_unit_mem_norm_apply_lt hcon
    (ε := 1 / (n + 1)) (by positivity)
  have h0 : Filter.Tendsto (fun n => y n - K (y n)) Filter.atTop (nhds 0) := by
    simpa using squeeze_zero_norm (fun n => (hylt n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨z, φ, hφ, hlim, hz⟩ := hK.exists_tendsto_of_tendsto_sub_apply (fun n => (hy1 n).le) h0
  have hz1 : ‖z‖ = 1 := tendsto_nhds_unique hlim.norm
    (tendsto_const_nhds.congr fun n => (hy1 (φ n)).symm)
  have hzN : z ∈ LinearMap.ker (1 - K : E →L[𝕜] E).toLinearMap := by simp [hz]
  have hzNp : z ∈ (LinearMap.ker (1 - K : E →L[𝕜] E).toLinearMap)ᗮ :=
    Submodule.isClosed_orthogonal _ |>.mem_of_tendsto hlim (.of_forall fun n => hymem (φ n))
  have := (Submodule.orthogonal_disjoint _).le_bot (Submodule.mem_inf.mpr ⟨hzN, hzNp⟩)
  simp_all

/-- **Closed range from a lower bound.** If `T` is bounded below on the orthogonal complement
of its kernel then its range is closed: the range is the image of that complement, on which
`T` is antilipschitz. -/
theorem ContinuousLinearMap.isClosed_range_of_le_norm_on_orthogonal_ker [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F) {c : ℝ} (hc : 0 < c)
    (hbd : ∀ x ∈ (LinearMap.ker T.toLinearMap)ᗮ, c * ‖x‖ ≤ ‖T x‖) : IsClosed (Set.range T) := by
  set N := LinearMap.ker T.toLinearMap
  have : CompleteSpace N := T.isClosed_ker.completeSpace_coe
  have hanti : AntilipschitzWith (c⁻¹).toNNReal (T.comp Nᗮ.subtypeL) :=
    (T.comp Nᗮ.subtypeL).antilipschitz_of_bound fun x => by
      rw [Real.coe_toNNReal _ (by positivity), inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
      exact hbd x x.2
  convert hanti.isClosed_range (T.comp Nᗮ.subtypeL).uniformContinuous using 1
  ext w
  refine ⟨?_, fun ⟨m, hm⟩ => ⟨(m : E), hm⟩⟩
  rintro ⟨x, rfl⟩
  obtain ⟨n, hn, m, hm, rfl⟩ := N.exists_add_mem_mem_orthogonal x
  have hn0 : T n = 0 := LinearMap.mem_ker.mp hn
  exact ⟨⟨m, hm⟩, by simp [hn0]⟩

/-- **Closed range (Riesz theory).** For a compact operator `K` on a Hilbert space the range of
`1 - K` is closed. -/
theorem IsCompactOperator.isClosed_range_one_sub [CompleteSpace E] {K : E →L[𝕜] E}
    (hK : IsCompactOperator K) : IsClosed (Set.range (1 - K : E →L[𝕜] E)) := by
  obtain ⟨c, hc, hbd⟩ := hK.exists_pos_bound_on_orthogonal_ker
  exact (1 - K).isClosed_range_of_le_norm_on_orthogonal_ker hc hbd

/-- A closed-range operator on a Hilbert space has range exactly the orthogonal complement of
the kernel of its adjoint: `range A = (ker A†)ᗮ`. -/
lemma ContinuousLinearMap.range_eq_orthogonal_ker_adjoint [CompleteSpace E] (A : E →L[𝕜] E)
    (hA : IsClosed (Set.range A)) :
    LinearMap.range A.toLinearMap
      = (LinearMap.ker (ContinuousLinearMap.adjoint A).toLinearMap)ᗮ := by
  rw [← ContinuousLinearMap.orthogonal_range A, Submodule.orthogonal_orthogonal_eq_closure]
  exact (IsClosed.submodule_topologicalClosure_eq (by rw [LinearMap.coe_range]; exact hA)).symm

/-- `A u` lies in `ker A†` only if `A u = 0`, since `⟪A u, A u⟫ = ⟪A† A u, u⟫`. -/
lemma ContinuousLinearMap.apply_eq_zero_of_apply_mem_ker_adjoint [CompleteSpace E]
    (A : E →L[𝕜] E) {u : E} (h : A u ∈ LinearMap.ker (ContinuousLinearMap.adjoint A).toLinearMap) :
    A u = 0 := by
  refine (inner_self_eq_zero (𝕜 := 𝕜)).mp ?_
  have h0 : ContinuousLinearMap.adjoint A (A u) = 0 := h
  rw [← ContinuousLinearMap.adjoint_inner_left, h0, inner_zero_left]

/-- For `T = K†`: `‖K† z‖² ≤ ‖z‖ ‖K (K† z)‖`. -/
lemma ContinuousLinearMap.norm_adjoint_apply_sq_le [CompleteSpace E] (K : E →L[𝕜] E) (z : E) :
    ‖ContinuousLinearMap.adjoint K z‖ ^ 2 ≤ ‖z‖ * ‖K (ContinuousLinearMap.adjoint K z)‖ := by
  have h : inner 𝕜 (ContinuousLinearMap.adjoint K z) (ContinuousLinearMap.adjoint K z)
      = inner 𝕜 z (K (ContinuousLinearMap.adjoint K z)) := ContinuousLinearMap.adjoint_inner_left ..
  rw [inner_self_eq_norm_sq_to_K] at h
  calc ‖ContinuousLinearMap.adjoint K z‖ ^ 2
      = ‖inner 𝕜 z (K (ContinuousLinearMap.adjoint K z))‖ := by rw [← h]; simp
    _ ≤ _ := norm_inner_le_norm _ _

/-- A real-metric lemma: a map `A` that is controlled in square by a totally bounded map `S`
(`dist (A x) (A y) ^ 2 ≤ C * dist (S x) (S y)` on `B`) is totally bounded on `B`. -/
theorem TotallyBounded.image_of_sq_dist_le {α β γ : Type*} [PseudoMetricSpace β]
    [PseudoMetricSpace γ] {A : α → β} {S : α → γ} {B : Set α} {C : ℝ}
    (hS : TotallyBounded (S '' B))
    (h : ∀ x ∈ B, ∀ y ∈ B, dist (A x) (A y) ^ 2 ≤ C * dist (S x) (S y)) :
    TotallyBounded (A '' B) := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  set δ := ε ^ 2 / (|C| + 1) with hδ
  have hδpos : 0 < δ := by positivity
  obtain ⟨t, ht, htfin, hcov⟩ := Metric.finite_approx_of_totallyBounded hS δ hδpos
  obtain ⟨t', ht'B, ht'fin, hcov⟩ := (Set.exists_subset_image_finite_and
    (p := fun t => S '' B ⊆ ⋃ y ∈ t, Metric.ball y δ)).mp ⟨t, ht, htfin, hcov⟩
  refine ⟨A '' t', ht'fin.image _, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, hxy⟩ := Set.mem_iUnion₂.mp (hcov ⟨y, hy, rfl⟩)
  refine Set.mem_iUnion₂.mpr ⟨A x, ⟨x, hx, rfl⟩, ?_⟩
  rw [Metric.mem_ball] at hxy ⊢
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
  calc dist (A y) (A x) ^ 2 ≤ C * dist (S y) (S x) := h y hy x (ht'B hx)
    _ ≤ |C| * δ := (mul_le_mul_of_nonneg_right (le_abs_self C) dist_nonneg).trans
        (mul_le_mul_of_nonneg_left hxy.le (abs_nonneg C))
    _ < ε ^ 2 := by rw [hδ]; field_simp; linarith [abs_nonneg C]

/-- **Schauder's theorem** on a Hilbert space: the adjoint of a compact operator is compact.
The proof is `‖K†x - K†y‖² ≤ ‖x - y‖ ‖KK†x - KK†y‖`, so total boundedness of the image of the unit
ball under `KK†` gives total boundedness of its image under `K†`. -/
theorem IsCompactOperator.adjoint [CompleteSpace E] {K : E →L[𝕜] E} (hK : IsCompactOperator K) :
    IsCompactOperator (ContinuousLinearMap.adjoint K) := by
  set Kd := ContinuousLinearMap.adjoint K
  have hS : TotallyBounded ((K.comp Kd) '' Metric.ball 0 1) :=
    ((hK.comp_clm Kd).isCompact_closure_image_ball 1).totallyBounded.subset subset_closure
  have key : TotallyBounded (Kd '' Metric.ball 0 1) := hS.image_of_sq_dist_le (C := 2)
    fun x hx y hy => by
      have hxy : ‖x - y‖ ≤ 2 := (norm_sub_le x y).trans (by
        linarith [mem_ball_zero_iff.mp hx, mem_ball_zero_iff.mp hy])
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub]
      exact (K.norm_adjoint_apply_sq_le (x - y)).trans
        (mul_le_mul_of_nonneg_right hxy (norm_nonneg _))
  exact (isCompactOperator_iff_isCompact_closure_image_ball Kd.toLinearMap one_pos).mpr
    (key.closure.isCompact_of_isComplete isClosed_closure.isComplete)


/-- The adjoint of `1 - K` is `1 - K†`. -/
lemma ContinuousLinearMap.adjoint_one_sub [CompleteSpace E] (K : E →L[𝕜] E) :
    ContinuousLinearMap.adjoint (1 - K : E →L[𝕜] E) = 1 - ContinuousLinearMap.adjoint K := by
  simp only [map_sub, ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]


end RieszTheory

