/-
The compactness contradiction below adapts the proof of
`IsCompactOperator.exists_pos_bound_on_orthogonal_ker` from Alejandro Soto
Franco's EllipticPDE, commit ae5e3390b889404f64f1a308f4934c72c60556d9.
Original copyright (c) 2026 Alejandro Soto Franco; Apache 2.0.
The upstream license and source are retained under Imported/EllipticPDE/upstream.
The adaptation replaces 1-K with a general operator and a genuine compact
lower-order graph estimate.
-/

module

public import RequestProject.Archimedean.Imported.EllipticPDE.CompactClosedRange

/-!
# Closed range from a genuine compact graph estimate

This extends the compactness argument used by the licensed imported Fredholm
engine to an arbitrary operator with a compact lower-order term. In particular
it does not assume the operator has the index-zero form 1 - K. The graph
estimate and compact inclusion must be established by its geometric caller.
-/

@[expose] public noncomputable section

open InnerProductSpace Set Filter
open scoped Topology

namespace ArithCoh.Archimedean

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The actual compact graph estimate controls the operator on the orthogonal
complement of its kernel. -/
theorem exists_pos_bound_on_orthogonal_ker_of_compact_estimate
    (T : E →L[𝕜] F) (J : E →L[𝕜] G) (hJ : IsCompactOperator J)
    {C : ℝ} (hC : 0 < C)
    (hest : ∀ x : E, ‖x‖ ≤ C * (‖T x‖ + ‖J x‖)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ (LinearMap.ker T.toLinearMap)ᗮ,
      c * ‖x‖ ≤ ‖T x‖ := by
  let S : E →L[𝕜] F × G := T.prod J
  have hanti : AntilipschitzWith (2 * C).toNNReal S :=
    S.antilipschitz_of_bound (fun x => by
      rw [Real.coe_toNNReal _ (by positivity)]
      have ht : ‖T x‖ ≤ ‖S x‖ := norm_fst_le (S x)
      have hj : ‖J x‖ ≤ ‖S x‖ := norm_snd_le (S x)
      calc
        ‖x‖ ≤ C * (‖T x‖ + ‖J x‖) := hest x
        _ ≤ (2 * C) * ‖S x‖ := by nlinarith)
  have hclosed : IsClosed (Set.range S) := hanti.isClosed_range S.uniformContinuous
  by_contra hcon
  choose y hymem hy1 hylt using fun n : ℕ =>
    exists_unit_mem_norm_apply_lt hcon
      (ε := 1 / (n + 1)) (by positivity)
  have ht0 : Tendsto (fun n => T (y n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => (hylt n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hjmem : ∀ n, J (y n) ∈ closure (J.toLinearMap '' Metric.closedBall 0 1) :=
    fun n => subset_closure ⟨y n, by simpa using (hy1 n).le, rfl⟩
  obtain ⟨w, -, φ, hφ, hw⟩ := (hJ.isCompact_closure_image_closedBall 1).tendsto_subseq hjmem
  have hs : Tendsto (S ∘ (y ∘ φ)) atTop (𝓝 (0, w)) :=
    (ht0.comp hφ.tendsto_atTop).prodMk_nhds hw
  have hm : (0, w) ∈ Set.range S := hclosed.mem_of_tendsto hs
    (.of_forall (fun n => ⟨y (φ n), rfl⟩))
  obtain ⟨z, hz⟩ := hm
  have hlim : Tendsto (y ∘ φ) atTop (𝓝 z) :=
    (hanti.isEmbedding S.continuous).tendsto_nhds_iff.mpr (by simpa only [hz] using hs)
  have hz1 : ‖z‖ = 1 := tendsto_nhds_unique hlim.norm
    (tendsto_const_nhds.congr (fun n => (hy1 (φ n)).symm))
  have hzN : z ∈ LinearMap.ker T.toLinearMap := congrArg Prod.fst hz
  have hzNp : z ∈ (LinearMap.ker T.toLinearMap)ᗮ :=
    (Submodule.isClosed_orthogonal _).mem_of_tendsto hlim
      (.of_forall (fun n => hymem (φ n)))
  have hz0 : z = 0 := (Submodule.orthogonal_disjoint _).le_bot
    (Submodule.mem_inf.mpr ⟨hzN, hzNp⟩)
  norm_num [hz0] at hz1

/-- A compact lower-order term and a proved graph estimate imply closed range;
no cokernel dimension or index-zero conclusion is asserted. -/
theorem isClosed_range_of_compact_graph_estimate
    (T : E →L[𝕜] F) (J : E →L[𝕜] G) (hJ : IsCompactOperator J)
    {C : ℝ} (hC : 0 < C)
    (hest : ∀ x : E, ‖x‖ ≤ C * (‖T x‖ + ‖J x‖)) :
    IsClosed (Set.range T) := by
  obtain ⟨c, hc, hbound⟩ :=
    exists_pos_bound_on_orthogonal_ker_of_compact_estimate T J hJ hC hest
  exact T.isClosed_range_of_le_norm_on_orthogonal_ker hc hbound

end ArithCoh.Archimedean
