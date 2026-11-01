module

public import RequestProject.Jorgenson.Degeneration.PlumbingTotalCoreCover
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! # Properness of the actual smoothing projection

Over a compact subset of the parameter disk, the fixed exterior core times
that subset and a bounded closed node core are compact. Their images cover
the whole preimage, which is closed. Thus the actual quotient projection
is proper, including at the central parameter.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

def nodeCoreOver (K : Set nodeParameterDisk) : Set nodeTotalDomain :=
  {p | p ∈ totalNeckCore ∧ nodeProjection p ∈ K}

def nodeCoreAmbient (K : Set nodeParameterDisk) : Set (ℂ × ℂ) :=
  {p | ‖p.1‖ ≤ (1 / 2 : ℝ) ∧ ‖p.2‖ ≤ (1 / 2 : ℝ) ∧ p.1 * p.2 ∈ Subtype.val '' K}

theorem nodeCoreAmbient_compact {K : Set nodeParameterDisk} (hK : IsCompact K) : IsCompact (nodeCoreAmbient K) := by
  have hKC := hK.image continuous_subtype_val
  have hc : IsClosed (nodeCoreAmbient K) :=
    (isClosed_le continuous_fst.norm continuous_const).inter
      ((isClosed_le continuous_snd.norm continuous_const).inter
        (hKC.isClosed.preimage (continuous_fst.mul continuous_snd)))
  apply ((isCompact_closedBall (0 : ℂ) (1 / 2)).prod
    (isCompact_closedBall (0 : ℂ) (1 / 2))).of_isClosed_subset hc
  intro p hp
  exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hp.1,
    by simpa [Metric.mem_closedBall, dist_zero_right] using hp.2.1⟩

theorem nodeCoreOver_image (K : Set nodeParameterDisk) :
    Subtype.val '' nodeCoreOver K = nodeCoreAmbient K := by
  ext p
  constructor
  · rintro ⟨y, ⟨hy, hK⟩, rfl⟩
    exact ⟨hy.1, hy.2, ⟨nodeProjection y, hK, rfl⟩⟩
  · rintro ⟨h1, h2, q, hq, heq⟩
    have hp : p ∈ nodeTotalDomain := by
      refine ⟨by linarith, by linarith, ?_⟩
      rw [← heq]
      simpa [nodeParameterDisk, Metric.mem_ball, dist_zero_right] using q.property
    have hproj : nodeProjection ⟨p, hp⟩ = q := Subtype.ext heq.symm
    exact ⟨⟨p, hp⟩, ⟨⟨h1, h2⟩, hproj.symm ▸ hq⟩, rfl⟩

theorem nodeCoreOver_compact {K : Set nodeParameterDisk} (hK : IsCompact K) : IsCompact (nodeCoreOver K) := by
  rw [Subtype.isCompact_iff, nodeCoreOver_image]
  exact nodeCoreAmbient_compact hK

variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem total_preimage_core_cover (B : BaseCharts X) (K : Set nodeParameterDisk) :
    totalProjection B ⁻¹' K ⊆
      totalExteriorInclusion B '' (exteriorCore B ×ˢ K) ∪ totalNeckInclusion B '' nodeCoreOver K := by
  intro p hp
  rcases total_core_cover B p with ⟨x, hx, heq⟩ | ⟨y, hy, heq⟩
  · refine Or.inl ⟨x, ⟨hx, ?_⟩, heq⟩
    have hproj : x.2 = totalProjection B p := by rw [← heq, totalProjection_exterior]
    exact hproj.symm ▸ hp
  · refine Or.inr ⟨y, ⟨hy, ?_⟩, heq⟩
    have hproj : nodeProjection y = totalProjection B p := by rw [← heq, totalProjection_neck]
    exact hproj.symm ▸ hp

/-- Preimages of compact parameter sets are compact, including sets
containing the central nodal value. -/
theorem totalProjection_isCompact_preimage (B : BaseCharts X) [CompactSpace X]
    {K : Set nodeParameterDisk} (hK : IsCompact K) : IsCompact (totalProjection B ⁻¹' K) := by
  have he := ((exteriorCore_compact B).prod hK).image (totalExterior_openEmbedding B).continuous
  have hn := (nodeCoreOver_compact hK).image (totalNeck_openEmbedding B).continuous
  exact (he.union hn).of_isClosed_subset (hK.isClosed.preimage (totalProjection_continuous B))
    (total_preimage_core_cover B K)

/-- The actual smoothing projection is proper; compactness across the
node is proved rather than assumed about a degeneration datum. -/
theorem totalProjection_isProperMap (B : BaseCharts X) [CompactSpace X] : IsProperMap (totalProjection B) :=
  isProperMap_iff_isCompact_preimage.mpr
    ⟨totalProjection_continuous B, fun _ hK => totalProjection_isCompact_preimage B hK⟩

end ArithCoh.Jorgenson.Degeneration.Plumbing
