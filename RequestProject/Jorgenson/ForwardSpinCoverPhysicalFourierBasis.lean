module

public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalL2
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Original physical complete Fourier basis

The original declarations and actual quotient/measure/unitary carriers are retained.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- The geometric physical-cover Fourier Hilbert basis is
constructed by the previously proved actual normalized Euclidean
cell L² unitary, not by declaring a new orthonormal family. -/
def originalCoverPhysicalFourierBasis
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    HilbertBasis FlatTorusFrequency ℂ (OriginalCoverPhysicalL2 c a b hb) :=
  HilbertBasis.ofRepr
    ((originalCoverPhysicalL2Equiv c a b hb).symm.trans
      (UnitAddTorus.mFourierBasis (d := Fin 2)).repr)

/-- Every physical cover Fourier basis mode is the literal
geometric L² image of the original torus monomial. -/
theorem originalCoverPhysicalFourierBasis_apply
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (k : FlatTorusFrequency) :
    originalCoverPhysicalFourierBasis c a b hb k =
      originalCoverPhysicalL2Equiv c a b hb
        (UnitAddTorus.mFourierLp 2 k) := by
  classical
  rw [← (originalCoverPhysicalFourierBasis c a b hb).repr_symm_single k]
  change
    (((originalCoverPhysicalL2Equiv c a b hb).symm.trans
      (UnitAddTorus.mFourierBasis (d:=Fin 2)).repr).symm)
        (lp.single 2 k (1:ℂ)) = _
  rw [LinearIsometryEquiv.symm_trans,LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.symm_symm,HilbertBasis.repr_symm_single,
      UnitAddTorus.coe_mFourierBasis]

/-- Actual geometric Fourier coefficients are the usual ones
transported by the proved original physical-cover L² unitary. -/
theorem originalCoverPhysicalFourierBasis_inner
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (k : FlatTorusFrequency) (f : OriginalCoverPhysicalL2 c a b hb) :
    inner ℂ (originalCoverPhysicalFourierBasis c a b hb k) f =
      inner ℂ (UnitAddTorus.mFourierLp 2 k)
        ((originalCoverPhysicalL2Equiv c a b hb).symm f) := by
  rw [originalCoverPhysicalFourierBasis_apply]
  let U := originalCoverPhysicalL2Equiv c a b hb
  calc
    inner ℂ (U (UnitAddTorus.mFourierLp 2 k)) f =
        inner ℂ (U (UnitAddTorus.mFourierLp 2 k))
          (U (U.symm f)) := by rw [U.apply_symm_apply]
    _ = inner ℂ (UnitAddTorus.mFourierLp 2 k)
          (U.symm f) := U.inner_map_map _ _


end ArithCoh.Jorgenson.ForwardFlatTorus
