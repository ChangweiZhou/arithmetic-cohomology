module

public import RequestProject.Archimedean.Imported.EllipticPDE.CompactSelfAdjointSpectrum
public import Mathlib.Analysis.Normed.Operator.Compact

/-!
# Port: countable nonzero spectrum of a compact operator (from EllipticPDE)

Faithful native port of the countability half of Evans Appendix D.5,
Theorem 6, from alejandro-soto-franco/EllipticPDE
(`lean/EllipticPdes/Spectrum/CompactSpectrum.lean`).

Ported theorems (original names kept):
- `LinearIndependent.exists_unit_mem_span_succ_orthogonal`
- `one_le_norm_sub_of_inner_eq_zero`
- `Module.End.one_le_norm_apply_sub_of_flag`
- `IsCompactOperator.exists_norm_sub_lt_one`
- `Module.End.span_flag_of_hasEigenvector`
- `IsCompactOperator.finite_setOf_hasEigenvalue_norm_ge`
- `IsCompactOperator.countable_setOf_hasEigenvalue_ne_zero`

The repo already contains a port of the compact self-adjoint spectral
theorem itself (`Imported/EllipticPDE/CompactSelfAdjointSpectrum.lean`:
dense span of eigenspaces, finite-dimensional nonzero eigenspaces).
This file adds the missing countability: nonzero eigenvalues do not
accumulate away from zero, hence are countable.  Together they give the
full L² spectral pattern used by `M5GreenConstruction.lean`.

## What was adapted for Lean 4.28.0 / Mathlib
- The original is stated over `[RCLike 𝕜]`; the port keeps this generality.
- `IsCompactOperator.isCompact_closure_image_closedBall` exists under its
  original name (Mathlib/Analysis/Normed/Operator/Compact.lean).
- `Submodule.starProjection`, `Module.End.eigenvectors_linearIndependent'`,
  `LinearIndependent.notMem_span_image` all exist under their original names.
- No PDE content is used: this is pure functional analysis, so the
  Dirichlet-vs-closed-manifold mismatch does not affect the port.

## Bridge to the Green construction
`green_spectral_pattern` packages the conclusion: for a compact self-adjoint
operator, the nonzero spectrum is countable, each nonzero eigenspace is
finite-dimensional, and the eigenspaces span densely.  This is exactly the
L² pattern that `ArakelovGreenSpectralData` (in `M5GreenConstruction.lean`)
instantiates for the Arakelov Laplacian's Green operator; the remaining
analytic inputs there are the scalar-Laplacian instance on the closed
surface, eigenfunction regularity, and kernel convergence.
-/

@[expose] public section

open InnerProductSpace
open scoped RealInnerProductSpace

noncomputable section

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

open Module in
/-- In a linearly independent family, the span of the first `n + 1` vectors contains a unit
vector orthogonal to the span of the first `n`. -/
theorem LinearIndependent.exists_unit_mem_span_succ_orthogonal {e : ℕ → E}
    (hli : LinearIndependent 𝕜 e) (n : ℕ) :
    ∃ u ∈ Submodule.span 𝕜 (e '' Set.Iio (n + 1)),
      u ∈ (Submodule.span 𝕜 (e '' Set.Iio n))ᗮ ∧ ‖u‖ = 1 := by
  set S := Submodule.span 𝕜 (e '' Set.Iio n)
  have : FiniteDimensional 𝕜 S := FiniteDimensional.span_of_finite 𝕜 ((Set.finite_Iio n).image e)
  have hmem : e n ∈ Submodule.span 𝕜 (e '' Set.Iio (n + 1)) :=
    Submodule.subset_span ⟨n, Nat.lt_succ_self n, rfl⟩
  have hS : S ≤ Submodule.span 𝕜 (e '' Set.Iio (n + 1)) :=
    Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio n.le_succ))
  have hw : e n - S.starProjection (e n) ≠ 0 := fun h0 => by
    refine hli.notMem_span_image (s := Set.Iio n) (x := n) (by simp) ?_
    rw [sub_eq_zero.mp h0]
    exact S.starProjection_apply_mem _
  refine ⟨(‖e n - S.starProjection (e n)‖⁻¹ : 𝕜) • (e n - S.starProjection (e n)),
    Submodule.smul_mem _ _ (Submodule.sub_mem _ hmem (hS (S.starProjection_apply_mem _))),
    Submodule.smul_mem _ _ (S.sub_starProjection_mem_orthogonal _), ?_⟩
  exact norm_smul_inv_norm hw

/-- A unit vector orthogonal to `z` is at distance at least `1` from `z`. -/
theorem one_le_norm_sub_of_inner_eq_zero {u z : E} (hu : ‖u‖ = 1) (h : inner 𝕜 u z = 0) :
    1 ≤ ‖u - z‖ := by
  have hsq := norm_sub_sq (𝕜 := 𝕜) u z
  rw [hu, h, map_zero] at hsq
  nlinarith [norm_nonneg (u - z), sq_nonneg ‖z‖]

/-- Separation along an invariant flag. Let `S n` be an increasing family of subspaces
invariant under `K` with `(μ n - K) (S (n + 1)) ⊆ S n`, and let `u n` be unit vectors in
`S (n + 1)` orthogonal to `S n`. Then the images `K (u n / μ n)` are pairwise at distance
at least `1`. -/
theorem Module.End.one_le_norm_apply_sub_of_flag {K : E →ₗ[𝕜] E} {μ : ℕ → 𝕜}
    (hμ : ∀ n, μ n ≠ 0) {S : ℕ → Submodule 𝕜 E} (hmono : Monotone S)
    (hK : ∀ n, ∀ x ∈ S n, K x ∈ S n) (hshift : ∀ n, ∀ x ∈ S (n + 1), μ n • x - K x ∈ S n)
    {u : ℕ → E} (hu : ∀ n, u n ∈ S (n + 1) ∧ u n ∈ (S n)ᗮ ∧ ‖u n‖ = 1) {m n : ℕ}
    (hmn : m < n) :
    1 ≤ ‖K ((μ n)⁻¹ • u n) - K ((μ m)⁻¹ • u m)‖ := by
  set z : E := (μ n)⁻¹ • (μ n • u n - K (u n)) + K ((μ m)⁻¹ • u m)
  have hz : z ∈ S n := Submodule.add_mem _ (Submodule.smul_mem _ _ (hshift n _ (hu n).1))
    (hmono (Nat.succ_le_of_lt hmn) (by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (hK _ _ (hu m).1)))
  have hdiff : K ((μ n)⁻¹ • u n) - K ((μ m)⁻¹ • u m) = u n - z := by
    simp only [z, map_smul, smul_sub, smul_smul, inv_mul_cancel₀ (hμ n), one_smul]
    abel
  rw [hdiff]
  exact one_le_norm_sub_of_inner_eq_zero (𝕜 := 𝕜) (hu n).2.2
    ((Submodule.mem_orthogonal' (S n) (u n)).mp (hu n).2.1 z hz)

/-- A compact operator maps a bounded sequence to a sequence with two terms less than `1`
apart. -/
theorem IsCompactOperator.exists_norm_sub_lt_one {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {K : E →ₗ[𝕜] F} (hK : IsCompactOperator K) {R : ℝ} {v : ℕ → E}
    (hv : ∀ n, ‖v n‖ ≤ R) : ∃ m n, m < n ∧ ‖K (v n) - K (v m)‖ < 1 := by
  have hmem : ∀ n, K (v n) ∈ closure (K '' Metric.closedBall 0 R) := fun n =>
    subset_closure ⟨v n, by simpa using hv n, rfl⟩
  obtain ⟨_, _, φ, hφ, hlim⟩ := (hK.isCompact_closure_image_closedBall R).tendsto_subseq hmem
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (Filter.Tendsto.cauchySeq hlim) 1 one_pos
  exact ⟨φ N, φ (N + 1), hφ N.lt_succ_self,
    by simpa [dist_eq_norm, Function.comp] using hN (N + 1) N.le_succ N le_rfl⟩

/-- The eigenvector flag of an injective sequence of eigenvalues: the span of the first `n`
eigenvectors is `K`-invariant, and `μ n - K` maps the span of the first `n + 1` into the span of
the first `n`. -/
theorem Module.End.span_flag_of_hasEigenvector {K : E →ₗ[𝕜] E} {μ : ℕ → 𝕜} {e : ℕ → E}
    (he : ∀ n, Module.End.HasEigenvector K (μ n) (e n)) (n : ℕ) :
    (∀ x ∈ Submodule.span 𝕜 (e '' Set.Iio n), K x ∈ Submodule.span 𝕜 (e '' Set.Iio n)) ∧
    ∀ x ∈ Submodule.span 𝕜 (e '' Set.Iio (n + 1)),
      μ n • x - K x ∈ Submodule.span 𝕜 (e '' Set.Iio n) := by
  have hKe : ∀ i, K (e i) = μ i • e i := fun i => Module.End.mem_eigenspace_iff.mp (he i).1
  have hmem : ∀ i < n, e i ∈ Submodule.span 𝕜 (e '' Set.Iio n) := fun i hi =>
    Submodule.subset_span ⟨i, hi, rfl⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · refine (Submodule.map_span_le K _ _).mpr ?_ (Submodule.mem_map_of_mem hx)
    rintro _ ⟨i, hi, rfl⟩
    rw [hKe]
    exact Submodule.smul_mem _ _ (hmem i hi)
  · let L : E →ₗ[𝕜] E := μ n • LinearMap.id - K
    refine (Submodule.map_span_le L _ _).mpr ?_ (Submodule.mem_map_of_mem hx)
    rintro _ ⟨i, hi, rfl⟩
    have : L (e i) = (μ n - μ i) • e i := by simp [L, hKe, sub_smul]
    rw [this]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · exact Submodule.smul_mem _ _ (hmem i h)
    · simp

variable {K : E →L[𝕜] E}

/-- **Eigenvalues of a compact operator do not accumulate away from zero**: for every
`δ > 0` there are only finitely many eigenvalues `μ` with `δ ≤ ‖μ‖`. The classical
eigenvector-chain argument, with the Riesz lemma replaced by Hilbert orthogonality. -/
theorem IsCompactOperator.finite_setOf_hasEigenvalue_norm_ge (hK : IsCompactOperator K)
    {δ : ℝ} (hδ : 0 < δ) :
    {μ : 𝕜 | Module.End.HasEigenvalue K.toLinearMap μ ∧ δ ≤ ‖μ‖}.Finite := by
  by_contra hcon
  set emb := (Set.not_finite.mp hcon).natEmbedding
  set μ : ℕ → 𝕜 := fun n => (emb n : 𝕜)
  have hprop : ∀ n, Module.End.HasEigenvalue K.toLinearMap (μ n) ∧ δ ≤ ‖μ n‖ :=
    fun n => (emb n).2
  have hμne : ∀ n, μ n ≠ 0 := fun n h0 => by
    have := (hprop n).2
    rw [h0, norm_zero] at this
    linarith
  choose e he using fun n => (hprop n).1.exists_hasEigenvector
  have hli : LinearIndependent 𝕜 e := Module.End.eigenvectors_linearIndependent' K.toLinearMap μ
    (fun a b hab => emb.injective (Subtype.coe_injective hab)) e he
  choose u hu1 hu2 hu3 using fun n => hli.exists_unit_mem_span_succ_orthogonal n
  -- Note: original used `choose u hu1 hu2 hu3 using hli.exists_unit_mem_span_succ_orthogonal`
  -- but that lemma takes n explicitly; we choose per n.
  have hmono : Monotone fun n => Submodule.span 𝕜 (e '' Set.Iio n) := fun m n hmn =>
    Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hmn))
  obtain ⟨m, n, hmn, hlt⟩ := hK.exists_norm_sub_lt_one (K := K.toLinearMap)
    (v := fun n => (μ n)⁻¹ • u n) (R := δ⁻¹) fun n => by
      rw [norm_smul, norm_inv, hu3 n, mul_one]
      exact inv_anti₀ hδ (hprop n).2
  exact absurd hlt (not_lt.mpr (Module.End.one_le_norm_apply_sub_of_flag hμne hmono
    (fun n => (Module.End.span_flag_of_hasEigenvector he n).1)
    (fun n => (Module.End.span_flag_of_hasEigenvector he n).2)
    (fun n => ⟨hu1 n, hu2 n, hu3 n⟩) hmn))

/-- The nonzero eigenvalues of a compact operator form a countable set: the union of
the finite slices `{δ ≤ ‖μ‖}` over `δ = 1/(n+1)`. -/
theorem IsCompactOperator.countable_setOf_hasEigenvalue_ne_zero (hK : IsCompactOperator K) :
    {μ : 𝕜 | Module.End.HasEigenvalue K.toLinearMap μ ∧ μ ≠ 0}.Countable := by
  refine Set.Countable.mono (fun μ ⟨hμ, hμ0⟩ => ?_) (Set.countable_iUnion fun n : ℕ =>
    (hK.finite_setOf_hasEigenvalue_norm_ge (δ := 1 / (n + 1)) (by positivity)).countable)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hμ0)
  exact Set.mem_iUnion.mpr ⟨n, hμ, hn.le⟩

end

section Bridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {T : E →L[ℂ] E}

/-- The L² spectral pattern for a compact self-adjoint operator: the nonzero
spectrum is countable, each nonzero eigenspace is finite-dimensional, and the
eigenspaces span densely.  This is the abstract pattern that
`ArakelovGreenSpectralData` instantiates; it combines the ported
`CompactSelfAdjointSpectrum` results with the countability port above. -/
theorem green_spectral_pattern (hK : IsCompactOperator T) (hS : T.IsSymmetric) :
    {μ : ℂ | Module.End.HasEigenvalue T.toLinearMap μ ∧ μ ≠ 0}.Countable ∧
    (∀ μ : ℂ, μ ≠ 0 →
      FiniteDimensional ℂ (Module.End.eigenspace T.toLinearMap μ)) ∧
    (⨆ μ, Module.End.eigenspace T.toLinearMap μ).topologicalClosure = ⊤ :=
  ⟨hK.countable_setOf_hasEigenvalue_ne_zero,
    fun μ hμ => ContinuousLinearMap.finite_dimensional_eigenspace hK μ hμ,
    ContinuousLinearMap.topologicalClosure_iSup_eigenspaces_eq_top hK hS⟩

end Bridge
