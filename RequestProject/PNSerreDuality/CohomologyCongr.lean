module
public import RequestProject.PNSerreDuality.Trace
/-! Explicit index transport avoids reduction through opaque derived cohomology objects. -/
@[expose] public section
noncomputable section
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Curves
namespace ArithCoh.PNSerre
variable (R : Type) [CommRing R]
def pnCohomologyCongr (N : ℕ) {a b : ℤ} {q r : ℕ} (hab : a = b) (hqr : q = r) :
    HR (pnBase R N) (PNTwist R N a) q ≃ₗ[R] HR (pnBase R N) (PNTwist R N b) r := by
  subst b
  subst r
  exact LinearEquiv.refl R _
end ArithCoh.PNSerre
