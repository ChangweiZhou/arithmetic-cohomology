module

public import RequestProject.Jorgenson.Degeneration.PlumbingCentralNormalization

/-! # Surjectivity and compactness of the actual central fiber

Every central neck point lies on a coordinate axis and is obtained from the
corresponding marked coordinate disk of the fixed base. Together with the
exterior this proves surjectivity of the actual normalization map.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

variable {X : Type*} [TopologicalSpace X] [T2Space X]

def inverseDiskPoint (e : OpenPartialHomeomorph X ℂ)
    (he : Metric.closedBall (0 : ℂ) 1 ⊆ e.target) (z : ℂ) (hz : ‖z‖ < 1) : coordinateDisk e := by
  have ht : z ∈ e.target := he (by simpa [Metric.mem_closedBall, dist_zero_right] using hz.le)
  refine ⟨e.symm z, e.map_target ht, ?_⟩
  change e (e.symm z) ∈ Metric.ball 0 1
  rw [e.right_inv ht]
  simpa [Metric.mem_ball, dist_zero_right] using hz

omit [T2Space X] in
theorem inverseDiskPoint_coordinate (e : OpenPartialHomeomorph X ℂ)
    (he : Metric.closedBall (0 : ℂ) 1 ⊆ e.target) (z : ℂ) (hz : ‖z‖ < 1) :
    e (inverseDiskPoint e he z hz) = z :=
  e.right_inv (he (by simpa [Metric.mem_closedBall, dist_zero_right] using hz.le))

theorem centralNormalization_surjective (B : BaseCharts X) : Function.Surjective (centralNormalization B) := by
  intro p
  rcases totalCover B p.val with ⟨⟨x, q⟩, he⟩ | ⟨y, he⟩
  · have hq : q = nodeZero := by rw [← p.property, ← he, totalProjection_exterior]
    subst q
    refine ⟨x, ?_⟩
    rw [centralNormalization_exterior B x]
    exact Subtype.ext he
  · have hq : nodeProjection y = nodeZero := by rw [← p.property, ← he, totalProjection_neck]
    rcases (node_central_fiber_iff y).mp hq with hy1 | hy2
    · let x := inverseDiskPoint B.second B.second_disk y.val.2 y.property.2.1
      refine ⟨x, ?_⟩
      rw [centralNormalization_second B x]
      apply Subtype.ext
      change totalNeckInclusion B (centralRightNode (diskCoordinate B.second x)).val = p.val
      rw [← he]
      apply congrArg (totalNeckInclusion B)
      apply Subtype.ext
      change (0, B.second x) = y.val
      apply Prod.ext
      · exact hy1.symm
      · exact inverseDiskPoint_coordinate _ _ _ _
    · let x := inverseDiskPoint B.first B.first_disk y.val.1 y.property.1
      refine ⟨x, ?_⟩
      rw [centralNormalization_first B x]
      apply Subtype.ext
      change totalNeckInclusion B (centralLeftNode (diskCoordinate B.first x)).val = p.val
      rw [← he]
      apply congrArg (totalNeckInclusion B)
      apply Subtype.ext
      change (B.first x, 0) = y.val
      apply Prod.ext
      · exact inverseDiskPoint_coordinate _ _ _ _
      · exact hy2.symm

instance centralFiberCompact (B : BaseCharts X) [CompactSpace X] : CompactSpace (TotalFiber B nodeZero) :=
  ⟨by rw [← (centralNormalization_surjective B).range_eq];
      exact isCompact_range (centralNormalization_continuous B)⟩

instance centralFiberConnected (B : BaseCharts X) [PreconnectedSpace X] : ConnectedSpace (TotalFiber B nodeZero) := by
  letI : Nonempty X := ⟨(B.exterior_nonempty.some : X)⟩
  letI : ConnectedSpace X := { toPreconnectedSpace := inferInstance, toNonempty := inferInstance }
  exact (centralNormalization_surjective B).connectedSpace (centralNormalization_continuous B)

end ArithCoh.Jorgenson.Degeneration.Plumbing
