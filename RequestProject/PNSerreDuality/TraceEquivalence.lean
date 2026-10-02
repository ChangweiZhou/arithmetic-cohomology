module
public import RequestProject.PNSerreDuality.Trace
public import Mathlib.LinearAlgebra.Finsupp.Pi
/-! The normalized trace is an isomorphism, with no arbitrary rank-one basis choice. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite Finset
open ArithCoh.Projective ArithCoh.PN ArithCoh.PNCoh ArithCoh.SheafCoh ArithCoh.Curves
namespace ArithCoh.PNSerre
variable (R : Type) [CommRing R]
def pnTraceEquiv {N : ℕ} (hN : 0 < N) :
    HR (pnBase R N) (omegaPN R N) N ≃ₗ[R] R :=
  (pn_sheafHN_equiv (R := R) hN (-((N : ℤ) + 1))).trans
    (Finsupp.LinearEquiv.finsuppUnique R R _)
@[simp] theorem pnTraceEquiv_apply {N : ℕ} (hN : 0 < N)
    (x : HR (pnBase R N) (omegaPN R N) N) :
    pnTraceEquiv R hN x = pnTrace R hN x := rfl
/-- Normalization on the fixed Laurent generator uniquely determines the trace.
Thus no auxiliary choice of a basis or coordinate equivalence can change it. -/
theorem pnTrace_unique {N : ℕ} (hN : 0 < N)
    (T : HR (pnBase R N) (omegaPN R N) N →ₗ[R] R)
    (hT : T ((pn_sheafHN_equiv (R := R) hN (-((N : ℤ)+1))).symm
      (Finsupp.single (canonicalTopIndex N) 1)) = 1) :
    T = pnTrace R hN := by
  classical
  apply (pnTopBasis (R := R) hN (-((N : ℤ)+1))).ext
  intro b
  have hb := canonicalTopIndex_unique N b
  subst b
  simpa [pnTopBasis] using hT.trans (pnTrace_generator R hN).symm
end ArithCoh.PNSerre
