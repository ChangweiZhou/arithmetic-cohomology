import RequestProject.Parshin.IterationTwentyNine.NodeCensus

/-! Actual finite parameter-root divisor polynomial. Identification with the
stable boundary Cartier pair still requires the global geometric family. -/
set_option autoImplicit false
noncomputable section
open Polynomial
namespace ArithCoh.Parshin.IterationTwentyNine

def parameterPlane {K : Type*} [Field K] (x y z : K) : K[X] :=
  IterationTwentyOne.doubleConic (X^2) (C x) (C y) (C z)

theorem actual_parameter_derivative {K : Type*} [Field K] (t x y z : K) :
    (parameterPlane x y z).derivative.eval t=2*t*(x*z-y^2)^2 := by
  simp [parameterPlane,IterationTwentyOne.doubleConic,Polynomial.derivative_pow]

/-- The four critical values in n=t² with their proved point counts. -/
def parameterBoundary : ℚ[X] := (X^2-2)^6*(X^2-1)*(3*X^2-2)^4*(X^2+2)^2

theorem parameterBoundary_natDegree : parameterBoundary.natDegree=26 := by
  unfold parameterBoundary
  compute_degree!

theorem parameter_factor_transverse {K : Type*} [Field K] [CharZero K]
    {c t : K} (hc : c≠0) (ht : t^2=c) :
    (X^2-C c : K[X]).derivative.eval t≠0 := by
  have ht0 : t≠0 := by intro h; simp [h] at ht;exact hc ht.symm
  simpa [Polynomial.derivative_pow] using
    (mul_ne_zero (by norm_num : (2:K)≠0) ht0)

theorem parameter_roots_disjoint {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {a b : K} (hab : a≠b) : Disjoint (squareRoots a) (squareRoots b) := by
  classical
  apply Finset.disjoint_left.mpr
  intro t ha hb
  exact hab ((mem_squareRoots.mp ha).symm.trans (mem_squareRoots.mp hb))

/-- Critical parameters genuinely have two distinct roots, and the four
parameter sets do not overlap in characteristic zero. -/
theorem parameter_root_census {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] :
    (squareRoots (2:K)).card=2 ∧ (squareRoots (1:K)).card=2 ∧
    (squareRoots (2/3:K)).card=2 ∧ (squareRoots (-2:K)).card=2 := by
  exact ⟨squareRoots_card (by norm_num),squareRoots_card (by norm_num),
    squareRoots_card (by norm_num),squareRoots_card (by norm_num)⟩

end ArithCoh.Parshin.IterationTwentyNine
