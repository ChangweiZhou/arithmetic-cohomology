module
public import RequestProject.PNSerreDuality.Trace
/-! The two complementary out-of-range twist cases are canonically zero. -/
@[expose] public section
noncomputable section
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Curves
namespace ArithCoh.PNSerre
variable (R : Type) [CommRing R]
def pnNegativeH0Duality {N : ℕ} (hN : 0 < N) (n : ℤ) (hn : n < 0) :
    HR (pnBase R N) (PNTwist R N (-n-N-1)) N ≃ₗ[R]
      Module.Dual R (HR (pnBase R N) (PNTwist R N n) 0) := by
  haveI := pn_sheafH0_subsingleton_neg (R := R) hN n hn
  haveI := pn_sheafHN_subsingleton (R := R) hN (-n-N-1) (by omega)
  exact LinearEquiv.ofSubsingleton _ _
def pnVanishingTopDuality {N : ℕ} (hN : 0 < N) (n : ℤ)
    (hn : -((N : ℤ)+1) < n) :
    HR (pnBase R N) (PNTwist R N (-n-N-1)) 0 ≃ₗ[R]
      Module.Dual R (HR (pnBase R N) (PNTwist R N n) N) := by
  haveI := pn_sheafHN_subsingleton (R := R) hN n hn
  haveI := pn_sheafH0_subsingleton_neg (R := R) hN (-n-N-1) (by omega)
  exact LinearEquiv.ofSubsingleton _ _
end ArithCoh.PNSerre
