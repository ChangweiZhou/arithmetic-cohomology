import GateAFiniteThetaSourcePower

noncomputable section
namespace Iut.SourceFaithful.GlobalReview
open TateCurvesTheta GateAFiniteThetaSourcePower GateAFiniteThetaOddFamilies
variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

/-- Check the actual pinned convention, rather than an alternative Jacobi normalization. -/
theorem actual_source_functional_equation (T C : TateParameter K)
    (N : ℕ) (hN : 0 < N) (hroot : C.q ^ (2*N) = T.q) (u : Kˣ) :
    T.thetaOdd ((C.q * u) ^ N) =
      (oddMultiplier (C.q ^ N) 1 : K) * (u : K) ^ (-((2*N : ℕ) : ℤ)) *
        T.thetaOdd (u ^ N) := by
  have h := (actualSourcePower_weight T C N hN hroot).tsum_q_smul u
  have hx : (C.q : K) * (u : K) = ((C.q * u : Kˣ) : K) := rfl
  rw [hx, pullbackCoeff_value T hN (C.q * u), pullbackCoeff_value T hN u] at h
  exact h

end Iut.SourceFaithful.GlobalReview
#print axioms Iut.SourceFaithful.GlobalReview.actual_source_functional_equation
