module

public import RequestProject.Jorgenson.Degeneration.PlumbingNodeModel
public import RequestProject.Jorgenson.Degeneration.PlumbingHolomorphic

/-! # Holomorphic sewing coordinates for the total plumbing space

The maps (z,τ) ↦ (z,τ/z) and (w,τ) ↦ (τ/w,w) are actual open partial
homeomorphisms, holomorphic in both variables including τ=0. Their inverses
read the base parameter as the product of the node coordinates.
-/

@[expose] public noncomputable section

open Set Topology
open scoped ContDiff

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

/-- First branch: source coordinates are (z,τ), target coordinates (z,w). -/
def nodeFirstCoordinate : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) where
  toFun p := (p.1, p.2 / p.1)
  invFun p := (p.1, p.1 * p.2)
  source := {p | p.1 ≠ 0}
  target := {p | p.1 ≠ 0}
  map_source' _ hp := hp
  map_target' _ hp := hp
  left_inv' p hp := by
    apply Prod.ext
    · rfl
    · change p.1 * (p.2 / p.1) = p.2
      field_simp [show p.1 ≠ 0 from hp]
  right_inv' p hp := by
    apply Prod.ext
    · rfl
    · change p.1 * p.2 / p.1 = p.2
      field_simp [show p.1 ≠ 0 from hp]
  open_source := isOpen_ne.preimage continuous_fst
  open_target := isOpen_ne.preimage continuous_fst
  continuousOn_toFun := continuousOn_fst.prodMk (continuousOn_snd.div continuousOn_fst (fun p hp => hp))
  continuousOn_invFun := (continuous_fst.prodMk (continuous_fst.mul continuous_snd)).continuousOn

abbrev nodeComplexModel := modelWithCornersSelf ℂ (ℂ × ℂ)

theorem nodeFirstCoordinate_holomorphic :
    nodeFirstCoordinate ∈ contDiffGroupoid ∞ nodeComplexModel := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  have hf : ContDiffOn ℂ ∞ (fun p : ℂ × ℂ => (p.1, p.2 / p.1)) {p | p.1 ≠ 0} :=
    contDiffOn_fst.prodMk (contDiffOn_snd.div contDiffOn_fst (fun p hp => hp))
  have hg : ContDiffOn ℂ ∞ (fun p : ℂ × ℂ => (p.1, p.1 * p.2)) {p | p.1 ≠ 0} :=
    (contDiff_fst.prodMk (contDiff_fst.mul contDiff_snd)).contDiffOn
  constructor
  · simpa only [contDiffPregroupoid, nodeComplexModel, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.comp_def, Set.preimage_id,
      Set.range_id, Set.inter_univ, nodeFirstCoordinate] using hf
  · simpa only [contDiffPregroupoid, nodeComplexModel, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.comp_def, Set.preimage_id,
      Set.range_id, Set.inter_univ, nodeFirstCoordinate] using hg

/-- The second branch uses the opposite node coordinate. -/
def nodeSecondCoordinate : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
  nodeFirstCoordinate.trans (Homeomorph.prodComm ℂ ℂ).toOpenPartialHomeomorph

theorem nodeFirstCoordinate_projection (p : ℂ × ℂ) (hp : p ∈ nodeFirstCoordinate.source) :
    (nodeFirstCoordinate p).1 * (nodeFirstCoordinate p).2 = p.2 := by
  change p.1 * (p.2 / p.1) = p.2
  have hz : p.1 ≠ 0 := hp
  field_simp

theorem nodeSecondCoordinate_apply (p : ℂ × ℂ) :
    nodeSecondCoordinate p = (p.2 / p.1, p.1) := rfl

theorem nodeSecondCoordinate_projection (p : ℂ × ℂ) (hp : p ∈ nodeSecondCoordinate.source) :
    (nodeSecondCoordinate p).1 * (nodeSecondCoordinate p).2 = p.2 := by
  change p.2 / p.1 * p.1 = p.2
  have hz : p.1 ≠ 0 := hp.1
  field_simp

/-- Swapping the node coordinates is holomorphic in both directions. -/
theorem nodeSwap_holomorphic :
    (Homeomorph.prodComm ℂ ℂ).toOpenPartialHomeomorph ∈ contDiffGroupoid ∞ nodeComplexModel := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  have h : ContDiff ℂ ∞ (fun p : ℂ × ℂ => (p.2, p.1)) := contDiff_snd.prodMk contDiff_fst
  constructor <;> simpa only [contDiffPregroupoid, nodeComplexModel, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.comp_def, Set.preimage_id,
    Set.range_id, Set.inter_univ] using h.contDiffOn (s := univ)

theorem nodeSecondCoordinate_holomorphic :
    nodeSecondCoordinate ∈ contDiffGroupoid ∞ nodeComplexModel :=
  (contDiffGroupoid ∞ nodeComplexModel).trans nodeFirstCoordinate_holomorphic nodeSwap_holomorphic

end ArithCoh.Jorgenson.Degeneration.Plumbing
