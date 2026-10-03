module
public import RequestProject.PNSerreDuality.ReversedTwists
public import RequestProject.PNSerreDuality.CohomologyCongr
public import RequestProject.PNSerreDuality.ZeroMultiplication
public import RequestProject.PNSerreDuality.MiddleDegrees
public import RequestProject.PNSerreDuality.VanishingCases
/-! Honest all-dimension, all-twist duality in the natural degree range q <= N. -/
@[expose] public section
noncomputable section
set_option maxHeartbeats 500000
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Curves
namespace ArithCoh.PNSerre
variable (R : Type) [CommRing R]
/-- Projective twist duality, with honest degree bounds and the actual N=0 branch. -/
def serreDualityPN (N q : ℕ) (hq : q ≤ N) (n : ℤ) :
    HR (pnBase R N) (PNTwist R N (-n-N-1)) (N-q) ≃ₗ[R]
      Module.Dual R (HR (pnBase R N) (PNTwist R N n) q) := by
  by_cases hN : N = 0
  · subst N
    have hq0 : q = 0 := by omega
    subst q
    exact (pnCohomologyCongr R 0 (show -n-(0:ℤ)-1 = -n-1 by ring)
      (show 0-0 = (0:ℕ) by omega)).trans (p0CoordinateDuality R n)
  · have hNpos : 0 < N := by omega
    by_cases hq0 : q = 0
    · subst q
      by_cases hn : 0 ≤ n
      · let k := n.toNat
        have hk : (k : ℤ) = n := Int.toNat_of_nonneg hn
        exact (pnCohomologyCongr R N
          (show -n-(N:ℤ)-1 = -(k:ℤ)-N-1 by omega) (Nat.sub_zero N)).trans
          ((serreDualityPN_nonnegative R hNpos k).trans
            (pnCohomologyCongr R N hk.symm (rfl : (0:ℕ)=0)).dualMap)
      · exact (pnCohomologyCongr R N (rfl : -n-(N:ℤ)-1 = -n-N-1)
          (Nat.sub_zero N)).trans (pnNegativeH0Duality R hNpos n (lt_of_not_ge hn))
    · by_cases hqN : q = N
      · subst q
        by_cases hn : n ≤ -((N:ℤ)+1)
        · let k := (-n-(N:ℤ)-1).toNat
          have hk : (k : ℤ) = -n-(N:ℤ)-1 := Int.toNat_of_nonneg (by omega)
          exact (pnCohomologyCongr R N hk.symm (Nat.sub_self N)).trans
            ((serreDualityPN_reverse R hNpos k).trans
              (pnCohomologyCongr R N (show n = -(k:ℤ)-N-1 by omega)
                (rfl : N=N)).dualMap)
        · exact (pnCohomologyCongr R N (rfl : -n-(N:ℤ)-1 = -n-N-1)
            (Nat.sub_self N)).trans
              (pnVanishingTopDuality R hNpos n (lt_of_not_ge hn))
      · exact pnMiddleDuality R n (by omega) (by omega)
end ArithCoh.PNSerre
