module

public import RequestProject.Jorgenson.ForwardFlatTorusComplexGraph

/-! Spectral coordinates derived for the closure of the actual original-complex
C2 differential graph, using the proved geometric pullback unitary. -/

@[expose] public noncomputable section

open MeasureTheory
open ArithCoh.Jorgenson.ForwardHilbertDiagonal

namespace ArithCoh.Jorgenson.ForwardFlatTorus

local instance flatComplexSpectrumCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance flatComplexSpectrumQuotientMeasurable (a b : ℝ) (hb : b ≠ 0) :
    MeasurableSpace (ℂ ⧸ flatComplexPeriodLattice a b hb) := borel _
local instance flatComplexSpectrumQuotientBorel (a b : ℝ) (hb : b ≠ 0) :
    BorelSpace (ℂ ⧸ flatComplexPeriodLattice a b hb) := ⟨rfl⟩

/-- A complete basis of the actual geometric L2 space, obtained from the proved unitary. -/
def flatComplexFourierBasis (a b : ℝ) (hb : b ≠ 0) :
    HilbertBasis FlatTorusFrequency ℂ (FlatComplexQuotientL2 a b hb) :=
  HilbertBasis.ofRepr ((flatComplexQuotientL2Equiv a b hb).symm.trans
    (UnitAddTorus.mFourierBasis (d := Fin 2)).repr)

theorem flatComplexFourierBasis_apply (a b : ℝ) (hb : b ≠ 0) (k : FlatTorusFrequency) :
    flatComplexFourierBasis a b hb k =
      flatComplexQuotientL2Equiv a b hb (UnitAddTorus.mFourierLp 2 k) := by
  classical
  rw [← (flatComplexFourierBasis a b hb).repr_symm_single k]
  change (((flatComplexQuotientL2Equiv a b hb).symm.trans
    (UnitAddTorus.mFourierBasis (d := Fin 2)).repr).symm) (lp.single 2 k (1 : ℂ)) = _
  rw [LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_symm, HilbertBasis.repr_symm_single,
    UnitAddTorus.coe_mFourierBasis]

theorem flatComplexFourierBasis_inner (a b : ℝ) (hb : b ≠ 0) (k : FlatTorusFrequency)
    (f : FlatComplexQuotientL2 a b hb) :
    inner ℂ (flatComplexFourierBasis a b hb k) f =
      inner ℂ (UnitAddTorus.mFourierLp 2 k) ((flatComplexQuotientL2Equiv a b hb).symm f) := by
  rw [flatComplexFourierBasis_apply]
  let U := flatComplexQuotientL2Equiv a b hb
  calc
    inner ℂ (U (UnitAddTorus.mFourierLp 2 k)) f =
        inner ℂ (U (UnitAddTorus.mFourierLp 2 k)) (U (U.symm f)) := by rw [U.apply_symm_apply]
    _ = inner ℂ (UnitAddTorus.mFourierLp 2 k) (U.symm f) := U.inner_map_map _ _

/-- The actual graph closure satisfies the computed complete spectral equations. -/
theorem flatComplexC2Graph_closure_mem (a b : ℝ) (hb : b ≠ 0)
    (f g : FlatComplexQuotientL2 a b hb) :
    (f, g) ∈ closure (flatComplexC2Graph a b hb) ↔
      ∀ k : FlatTorusFrequency,
        inner ℂ (flatComplexFourierBasis a b hb k) g =
          (flatTorusEigenvalue a b (k 0) (k 1) : ℂ) *
            inner ℂ (flatComplexFourierBasis a b hb k) f := by
  rw [flatComplexC2Graph_closure]
  let U := flatComplexQuotientL2Equiv a b hb
  have hm : (f, g) ∈ flatComplexL2PairHomeomorph a b hb ''
      ((flatTorusClosedLaplacian a b).graph : Set (FlatTorusL2 × FlatTorusL2)) ↔
      (U.symm f, U.symm g) ∈ (flatTorusClosedLaplacian a b).graph := by
    constructor
    · rintro ⟨p, hp, he⟩
      have hx := congrArg (fun q => U.symm q.1) he
      have hy := congrArg (fun q => U.symm q.2) he
      change U.symm (U p.1) = U.symm f at hx
      change U.symm (U p.2) = U.symm g at hy
      rw [U.symm_apply_apply] at hx hy
      simpa only [← hx, ← hy] using hp
    · intro h
      refine ⟨(U.symm f, U.symm g), h, ?_⟩
      apply Prod.ext <;> exact U.apply_symm_apply _
  rw [hm, flatTorusClosedLaplacian_mem_graph]
  simp only [flatComplexFourierBasis_inner, U]

end ArithCoh.Jorgenson.ForwardFlatTorus
