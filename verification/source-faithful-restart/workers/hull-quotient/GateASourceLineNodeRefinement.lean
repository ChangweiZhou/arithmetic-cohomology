import GateASourceLineNodePullback

/-! SOURCE ONLY. The actual m-node cover refines the inverse image of the
original n-node cover. Equality of those covers is neither required nor
assumed. This is the concrete cover-refinement input for marked line descent. -/
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
universe u
namespace Iut.SourceFaithful.GateASourceLineNodeRefinement
open GateASourceConstTower.Actual GateASourceLineNodePullback
variable (D : Iut.InitialThetaData.{u}) (w : NumberField.FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)
private abbrev T := actualTower D w htwo hw
abbrev nodeOpen (n : ℕ+) (i : ℤ) :=
  GateASourceEtaLevelLine.nodeOpen ((T D w htwo hw).R n) ((T D w htwo hw).I n)
    ((T D w htwo hw).q n) ((T D w htwo hw).q_mem n) i

private theorem nodeOpen_as_range (n : ℕ+) (i : ℤ) :
    (nodeOpen D w htwo hw n i : Set (sourceChain D w htwo hw n)) =
      Set.range (sourceChart D w htwo hw n ⟨i⟩).base :=
  GateASourceEtaLevelLine.nodeOpen_coe ((T D w htwo hw).R n)
    ((T D w htwo hw).I n) ((T D w htwo hw).q n)
    ((T D w htwo hw).q_mem n) i

/-- Derived from the original glued chart square, with no inverse-image
chart equality, surjectivity or line marking premise. -/
theorem node_refines_preimage (n m : ℕ+) (h : (n : ℕ) ∣ m) (i : ℤ) :
    nodeOpen D w htwo hw m i ≤
      (Opens.map (sourceLevel D w htwo hw n m h).base).obj (nodeOpen D w htwo hw n i) := by
  intro x hx
  have hx' : x ∈ Set.range (sourceChart D w htwo hw m ⟨i⟩).base := by
    change x ∈ (nodeOpen D w htwo hw m i : Set (sourceChain D w htwo hw m)) at hx
    rw [nodeOpen_as_range] at hx
    exact hx
  obtain ⟨a, rfl⟩ := hx'
  change (sourceLevel D w htwo hw n m h).base
      ((sourceChart D w htwo hw m ⟨i⟩).base a) ∈ nodeOpen D w htwo hw n i
  have hs := congrArg (fun f : sourceNode D w htwo hw m ⟶ sourceChain D w htwo hw n =>
    f.base a) (sourceNode_square D w htwo hw n m h ⟨i⟩)
  have hmem : (sourceLevel D w htwo hw n m h).base
      ((sourceChart D w htwo hw m ⟨i⟩).base a) ∈
      Set.range (sourceChart D w htwo hw n ⟨i⟩).base := by
    exact ⟨(sourceNodeLevel D w htwo hw n m h).base a, hs.symm⟩
  change _ ∈ (nodeOpen D w htwo hw n i : Set (sourceChain D w htwo hw n))
  rw [nodeOpen_as_range]
  exact hmem

/-- The actual overlap used for module-frame descent refines the pulled
back original overlap, including both adjacent orientations. -/
theorem overlap_refines_preimage (n m : ℕ+) (h : (n : ℕ) ∣ m) (i j : ℤ) :
    nodeOpen D w htwo hw m i ⊓ nodeOpen D w htwo hw m j ≤
      (Opens.map (sourceLevel D w htwo hw n m h).base).obj
        (nodeOpen D w htwo hw n i ⊓ nodeOpen D w htwo hw n j) := by
  intro x hx
  exact ⟨node_refines_preimage D w htwo hw n m h i hx.1,
    node_refines_preimage D w htwo hw n m h j hx.2⟩
end Iut.SourceFaithful.GateASourceLineNodeRefinement
#print axioms Iut.SourceFaithful.GateASourceLineNodeRefinement.node_refines_preimage
#print axioms Iut.SourceFaithful.GateASourceLineNodeRefinement.overlap_refines_preimage
