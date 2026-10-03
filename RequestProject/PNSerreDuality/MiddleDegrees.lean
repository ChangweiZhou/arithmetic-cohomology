module
public import RequestProject.PNSerreDuality.Trace
/-! Both actual cohomology modules vanish in the strictly middle degrees. -/
@[expose] public section
noncomputable section
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Curves
namespace ArithCoh.PNSerre
variable (R : Type) [CommRing R]
/-- Middle-degree Serre comparison, with honest natural-number degree bounds. -/
def pnMiddleDuality {N q : ℕ} (n : ℤ) (hq0 : 0 < q) (hqN : q < N) :
    HR (pnBase R N) (PNTwist R N (-n - N - 1)) (N - q) ≃ₗ[R]
      Module.Dual R (HR (pnBase R N) (PNTwist R N n) q) := by
  haveI := pn_sheafHq_subsingleton_middle (R := R) (N := N) n hq0 hqN
  haveI := pn_sheafHq_subsingleton_middle (R := R) (N := N) (-n - N - 1)
    (show 0 < N - q by omega) (show N - q < N by omega)
  exact LinearEquiv.ofSubsingleton _ _
end ArithCoh.PNSerre
