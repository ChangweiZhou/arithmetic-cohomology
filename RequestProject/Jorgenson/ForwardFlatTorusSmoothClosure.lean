module

public import RequestProject.Jorgenson.ForwardFlatTorusSmoothPolynomial

/-! The actual C2 differential graph has exactly the same closure as the
literal finite-polynomial graph. Approximation is by genuine differentiated
polynomials in both components, without a spectral-identification premise. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

local instance flatSmoothClosureMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance flatSmoothClosureProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Pairs of actual C2 functions and their literal coordinate Laplacians. -/
def flatTorusC2Graph (a b : ℝ) : Set (FlatTorusL2 × FlatTorusL2) :=
  Set.range (fun q : Σ f : C(UnitAddTorus (Fin 2), ℂ), FlatTorusC2Derivatives f =>
    (ContinuousMap.toLp 2 volume ℂ q.1,
      ContinuousMap.toLp 2 volume ℂ (flatTorusC2Laplacian a b q.2)))

/-- Full C2-domain graph closure, proved by actual simultaneous approximation. -/
theorem flatTorusC2Graph_closure (a b : ℝ) :
    closure (flatTorusC2Graph a b) =
      ((flatTorusClosedLaplacian a b).graph : Set (FlatTorusL2 × FlatTorusL2)) := by
  classical
  apply Set.Subset.antisymm
  · apply closure_minimal
    · rintro p ⟨⟨f, D⟩, rfl⟩
      exact flatTorusC2Laplacian_mem_closed_graph a b D
    · rw [flatTorusClosedLaplacian_graph]
      exact Submodule.isClosed_topologicalClosure _
  · intro p hp
    let e := UnitAddTorus.mFourierBasis (d := Fin 2)
    have hsum := (e.hasSum_repr p.1).prodMk (e.hasSum_repr p.2)
    have hc (k : FlatTorusFrequency) : e.repr p.2 k =
        (flatTorusEigenvalue a b (k 0) (k 1) : ℂ) * e.repr p.1 k := by
      simpa only [e, HilbertBasis.repr_apply_apply, UnitAddTorus.coe_mFourierBasis] using
        (flatTorusClosedLaplacian_mem_graph a b p.1 p.2).mp hp k
    apply mem_closure_of_tendsto hsum
    apply Eventually.of_forall
    intro s
    refine ⟨⟨flatTorusPolynomial s (fun k => e.repr p.1 k),
      flatTorusPolynomialC2 s (fun k => e.repr p.1 k)⟩, ?_⟩
    change (ContinuousMap.toLp 2 volume ℂ (flatTorusPolynomial s (fun k => e.repr p.1 k)),
      ContinuousMap.toLp 2 volume ℂ (flatTorusC2Laplacian a b
        (flatTorusPolynomialC2 s (fun k => e.repr p.1 k)))) = _
    rw [flatTorusPolynomialC2_laplacian]
    change flatTorusDifferentialPair a b s (fun k => e.repr p.1 k) = _
    rw [flatTorusDifferentialPair_eq]
    apply Finset.sum_congr rfl
    intro k _
    rw [show UnitAddTorus.mFourierLp 2 k = e k from
      (congrFun UnitAddTorus.coe_mFourierBasis k).symm]
    change e.repr p.1 k • (e k, (flatTorusEigenvalue a b (k 0) (k 1) : ℂ) • e k) =
      (e.repr p.1 k • e k, e.repr p.2 k • e k)
    apply Prod.ext
    · rfl
    · change e.repr p.1 k • ((flatTorusEigenvalue a b (k 0) (k 1) : ℂ) • e k) =
        e.repr p.2 k • e k
      rw [hc, smul_smul, mul_comm]

end ArithCoh.Jorgenson.ForwardFlatTorus
