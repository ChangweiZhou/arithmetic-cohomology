module

public import RequestProject.Jorgenson.ForwardSpinPhysicalOddGeometricC2Core
public import RequestProject.Jorgenson.ForwardSpinPhysicalOddAdjointSquare

/-! Finite sums are constructed as actual physical
C² polynomials before passing to the raw geometric graph closure. -/

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology
open ArithCoh.Jorgenson.ForwardHilbertDiagonal
namespace ArithCoh.Jorgenson.ForwardFlatTorus

local instance (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    MeasurableSpace (OriginalSpinPhysicalCover c a b hb) := borel _
local instance (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    BorelSpace (OriginalSpinPhysicalCover c a b hb) := ⟨rfl⟩
local instance (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    CompactSpace (OriginalSpinPhysicalCover c a b hb) :=
  (originalCoverPhysicalQuotientHomeomorph c a b hb).symm.compactSpace
local instance (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    IsProbabilityMeasure (originalCoverPhysicalQuotientArea c a b hb) :=
  originalSpinPhysicalQuotientArea_probability c a b hb

/-- Every finite odd eigenpair sum is a pair of one actual polynomial and its
literal geometric differential, not merely a vector in a formal span. -/
theorem originalSpinPhysicalOdd_finite_pairs_mem_geometricC2
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (s : Finset (ℤ × ℤ)) (v : (ℤ × ℤ) → ℂ) :
    (∑ p ∈ s, v p •
      (originalSpinPhysicalOddHilbertBasis c a b hb p,
       originalCoverPhysicalDolbeaultSymbol c a b
         (originalSpinPhysicalOddFourierIndex c p) •
           originalSpinPhysicalOddHilbertBasis c a b hb p)) ∈
      originalSpinPhysicalOddGeometricC2Graph c a b hb := by
  classical
  let I := originalSpinPhysicalOddFourierIndex c
  let e := originalSpinPhysicalOddHilbertBasis c a b hb
  let μ := fun p => originalCoverPhysicalDolbeaultSymbol c a b (I p)
  let q := ∑ p ∈ s, v p • (e p, μ p • e p)
  let w := fun k => v (Function.invFun I k)
  let D := originalSpinPhysicalPolynomialC2 c a b hb (s.image I) w
  have hI : Function.Injective I := originalSpinPhysicalOddFourierIndex_injective c
  have hinput : ContinuousMap.toLp 2
      (originalCoverPhysicalQuotientArea c a b hb) ℂ D.f =
      (q.1 : OriginalCoverPhysicalL2 c a b hb) := by
    rw [originalSpinPhysicalPolynomialC2_toLp]
    rw [Finset.sum_image (fun p _ r _ h => hI h)]
    simp only [q, Prod.fst_sum]
    change _ = (originalCoverPhysicalOddL2 c a b hb).subtype
      (∑ p ∈ s, v p • e p)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro p hp
    simp only [w, map_smul, e, originalSpinPhysicalOddHilbertBasis_apply,
      originalSpinPhysicalOddFourierBasis, I, Submodule.subtype_apply]
    rw [Function.leftInverse_invFun (originalSpinPhysicalOddFourierIndex_injective c) p]
  have hodd : ContinuousMap.toLp 2
      (originalCoverPhysicalQuotientArea c a b hb) ℂ D.f ∈
      originalCoverPhysicalOddL2 c a b hb := by
    rw [hinput]
    exact q.1.property
  have hq : q ∈ (originalCoverPhysicalOddDolbeaultFourierOperator c a b hb).graph := by
    rw [originalCoverPhysicalOddDolbeaultFourierOperator_eq_diagonal,
      diagonalOperator_graph]
    exact (diagonalGraph e μ).sum_mem (fun p hp =>
      (diagonalGraph e μ).smul_mem (v p) (diagonalGraph_basis_pair e μ p))
  have hgeom := originalSpinPhysicalGeometricDolbeault_mem_closedFourierGraph c a b hb D
  rw [hinput] at hgeom
  have hqfull : ((q.1 : OriginalCoverPhysicalL2 c a b hb),
      (q.2 : OriginalCoverPhysicalL2 c a b hb)) ∈
      (originalCoverPhysicalDolbeaultFourierOperator c a b hb).graph := by
    rw [originalCoverPhysicalOddDolbeaultFourierOperator_graph] at hq
    exact hq
  refine ⟨⟨D,hodd⟩, ?_⟩
  apply Prod.ext
  · exact Subtype.ext hinput
  · apply Subtype.ext
    exact (originalCoverPhysicalDolbeaultFourierOperator c a b hb).mem_graph_snd_inj'
      hgeom hqfull rfl

/-- Both graph components are approximated by the actual polynomial data above.
The conclusion is equality with the closure of the raw geometric C² graph. -/
theorem originalSpinPhysicalOddGeometricC2Graph_closure_eq
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    closure (originalSpinPhysicalOddGeometricC2Graph c a b hb) =
      (originalCoverPhysicalOddDolbeaultFourierOperator c a b hb).graph := by
  apply Set.Subset.antisymm
  · exact originalSpinPhysicalOddGeometricC2Graph_closure_subset c a b hb
  · intro p hp
    let e := originalSpinPhysicalOddHilbertBasis c a b hb
    let μ := fun i => originalCoverPhysicalDolbeaultSymbol c a b
      (originalSpinPhysicalOddFourierIndex c i)
    have hc (i : ℤ × ℤ) : e.repr p.2 i = μ i * e.repr p.1 i := by
      rw [originalCoverPhysicalOddDolbeaultFourierOperator_graph] at hp
      simpa only [e, μ, HilbertBasis.repr_apply_apply] using
        (originalCoverPhysicalOddDolbeaultFourierGraph_mem_iff c a b hb p.1 p.2).mp hp i
    have hsum := (e.hasSum_repr p.1).prodMk (e.hasSum_repr p.2)
    apply mem_closure_of_tendsto hsum
    apply Eventually.of_forall
    intro s
    have h := originalSpinPhysicalOdd_finite_pairs_mem_geometricC2 c a b hb s
      (fun i => e.repr p.1 i)
    convert h using 1
    apply Finset.sum_congr rfl
    intro i hi
    apply Prod.ext
    · rfl
    · change e.repr p.2 i • e i = e.repr p.1 i • (μ i • e i)
      rw [hc i, smul_smul, mul_comm]

end ArithCoh.Jorgenson.ForwardFlatTorus
