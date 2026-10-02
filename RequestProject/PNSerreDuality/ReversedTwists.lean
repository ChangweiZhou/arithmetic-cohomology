module
public import RequestProject.PNSerreDuality.PerfectPairing
public import RequestProject.PNSerreDuality.ReversePairing
@[expose] public section
noncomputable section
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Curves
namespace ArithCoh.PNSerre
variable (R : Type) [CommRing R]
/-- SD2 is canonical double-dual evaluation applied to SD1. -/
def serreDualityPN_reverse {N : ℕ} (hN : 0 < N) (k : ℕ) :
    HR (pnBase R N) (PNTwist R N (k : ℤ)) 0 ≃ₗ[R]
      Module.Dual R (HR (pnBase R N) (PNTwist R N (-(k : ℤ)-N-1)) N) := by
  haveI := pn_sheafHq_free (R := R) hN (k : ℤ) 0
  haveI := pn_sheafHq_finite (R := R) hN (k : ℤ) 0
  exact reversePerfectPairing (serreDualityPN_nonnegative R hN k)
/-- Reversing SD1 preserves the actual cup-and-trace pairing. -/
theorem serreDualityPN_reverse_induced {N : ℕ} (hN : 0 < N) (k : ℕ)
    (x : HR (pnBase R N) (PNTwist R N (k : ℤ)) 0)
    (y : HR (pnBase R N) (PNTwist R N (-(k : ℤ)-N-1)) N) :
    serreDualityPN_reverse R hN k x y = serrePairingPN R hN (k : ℤ) x y := by
  change serreDualityPN_nonnegative R hN k y x = _
  exact congrArg (fun f => f y x) (serreDualityPN_induced R hN k)

end ArithCoh.PNSerre
