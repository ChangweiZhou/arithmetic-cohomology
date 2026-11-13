module
public import RequestProject.PNSerreDuality.MonomialDuality
/-! The explicit H0 monomial basis and its actual Laurent coordinates. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite Finset
open ArithCoh.Projective ArithCoh.PN ArithCoh.PNCoh ArithCoh.SheafCoh ArithCoh.Curves
open ArithCoh.Laurent
namespace ArithCoh.PNSerre
variable (R : Type) [CommRing R]
def pnH0CoordinateEquiv {N : ℕ} (hN : 0 < N) (k : ℕ) :
    HR (pnBase R N) (PNTwist R N (k : ℤ)) 0 ≃ₗ[R] (H0Idx N k →₀ R) := by
  simpa using pn_sheafH0_equiv_finsupp (R := R) hN (k : ℤ) (by positivity)
def pnMonomialBasis {N : ℕ} (hN : 0 < N) (k : ℕ) :
    Module.Basis (H0Idx N k) R (HR (pnBase R N) (PNTwist R N (k : ℤ)) 0) :=
  Finsupp.basisSingleOne.map (pnH0CoordinateEquiv R hN k).symm
@[simp] theorem pnMonomialBasis_coordinates {N : ℕ} (hN : 0 < N) (k : ℕ) (b : H0Idx N k) :
    pnH0CoordinateEquiv R hN k (pnMonomialBasis R hN k b) = Finsupp.single b 1 := by
  simp [pnMonomialBasis]
theorem pnMonomialBasis_laurent (m k : ℕ) (b : H0Idx (m+1) k) :
    (h0LinearEquiv m (k : ℤ) (pnMonomialBasis R (Nat.succ_pos m) k b) :
      L (Fin (m+2)) R) = Finsupp.single (fun i => (b.val i : ℤ)) 1 := by
  have h := pnMonomialBasis_coordinates R (Nat.succ_pos m) k b
  change posLEquivFinsupp (m+1) k
    (h0LinearEquiv m (k : ℤ) (pnMonomialBasis R (Nat.succ_pos m) k b)) = _ at h
  have he := congrArg (fun z => ((posLEquivFinsupp (R := R) (m+1) k).symm z).val) h
  simp only [LinearEquiv.symm_apply_apply] at he
  simpa [posLEquivFinsupp, Finsupp.domLCongr_single, posExpIdx] using he
end ArithCoh.PNSerre
