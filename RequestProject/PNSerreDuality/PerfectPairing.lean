module
public import RequestProject.PNSerreDuality.ActualMatrix
public import RequestProject.PNSerreDuality.MatrixPerfectness
/-! The actual cup/trace identity matrix constructs the perfect linear equivalence. -/
@[expose] public section
noncomputable section
set_option maxHeartbeats 800000
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Curves
namespace ArithCoh.PNSerre
variable (R : Type) [CommRing R]
local instance (N k : ℕ) : DecidableEq (H0Idx N k) := Classical.decEq _
def pnPairedTopBasis {N : ℕ} (hN : 0 < N) (k : ℕ) :
    Module.Basis (H0Idx N k) R (HR (pnBase R N) (PNTwist R N (-(k : ℤ)-N-1)) N) :=
  (pnTopBasis (R := R) hN (-(k : ℤ)-N-1)).reindex (complementaryIndex N k)
/-- SD1: constructed from the explicit dual bases, not a comparison of ranks. -/
def serreDualityPN_nonnegative {N : ℕ} (hN : 0 < N) (k : ℕ) :
    HR (pnBase R N) (PNTwist R N (-(k : ℤ)-N-1)) N ≃ₗ[R]
      Module.Dual R (HR (pnBase R N) (PNTwist R N (k : ℤ)) 0) :=
  dualBasisEquivalence (pnMonomialBasis R hN k) (pnPairedTopBasis R hN k)
/-- The canonical equivalence is induced by actual multiplication followed by normalized trace. -/
theorem serreDualityPN_induced {N : ℕ} (hN : 0 < N) (k : ℕ) :
    (serreDualityPN_nonnegative R hN k).toLinearMap =
      (serrePairingPN R hN (k : ℤ)).flip := by
  apply dualBasisEquivalence_eq_pairing
  intro b c
  cases N with
  | zero => omega
  | succ m =>
    simpa only [pnPairedTopBasis, Module.Basis.reindex_apply] using
      serrePairingPN_matrix R m k b c
end ArithCoh.PNSerre
