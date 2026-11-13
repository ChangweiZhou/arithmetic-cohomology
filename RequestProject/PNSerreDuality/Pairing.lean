module
public import RequestProject.PNSerreDuality.CupBilinear
public import RequestProject.PNSerreDuality.Trace
/-! The projective-space pairing is actual cup multiplication followed by the normalized trace. -/
@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 200000
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Curves
namespace ArithCoh.PNSerre
variable (R : Type) [CommRing R]
/-- Actual H0-by-HN pairing; perfectness is a separate theorem. -/
def serrePairingPN {N : ℕ} (hN : 0 < N) (n : ℤ) :
    HR (pnBase R N) (PNTwist R N n) 0 →ₗ[R]
      HR (pnBase R N) (PNTwist R N (-n - N - 1)) N →ₗ[R] R :=
  (twistCup0Linear R N (show n + (-n - N - 1) = -((N : ℤ) + 1) by ring) N).compr₂
    (pnTrace R hN)
@[simp] theorem serrePairingPN_apply {N : ℕ} (hN : 0 < N) (n : ℤ)
    (x : HR (pnBase R N) (PNTwist R N n) 0)
    (y : HR (pnBase R N) (PNTwist R N (-n - N - 1)) N) :
    serrePairingPN R hN n x y =
      pnTrace R hN (twistCup0 R N
        (show n + (-n - N - 1) = -((N : ℤ) + 1) by ring) N x y) := rfl
end ArithCoh.PNSerre
