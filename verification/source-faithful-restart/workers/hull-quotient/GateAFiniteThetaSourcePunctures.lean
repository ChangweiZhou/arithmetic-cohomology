import GateAFiniteThetaSourceSquare
import TateCurvesTheta.Theta.Inversion

/-! SOURCE-ONLY exact scalar cusp preimage. No algebraic isogeny or scheme
puncture identification is assumed from this value-level criterion. -/
noncomputable section
namespace Iut.SourceFaithful.GateAFiniteThetaSourcePunctures
open TateCurvesTheta
open GateAFiniteThetaSourceSquare GateAFiniteThetaCoordinateEvaluation
variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

/-- Literal preimage of the ORIGINAL q-cusp under u ↦ u^(2N). -/
def sourceCusp (T : TateParameter K) (N : ℕ) (u : Kˣ) : Prop :=
  ∃ k : ℤ, (u : K)^(2*N) = (T.q : K)^k

lemma thetaPower_zero_iff (T : TateParameter K) (N : ℕ) (u : Kˣ) :
    T.thetaOdd (u^N) = 0 ↔ sourceCusp T N u := by
  simpa only [sourceCusp, Units.val_pow_eq_pow_val, ← pow_mul, Nat.mul_comm N 2]
    using T.thetaOdd_eq_zero_iff (u^N)

/-- Zero support of the ACTUAL coordinate polynomial on the faithful Tate
coordinate domain. The original cusp preimage, rather than an arbitrary extra
localization, is the exact scalar locus removed to obtain nonzero values. -/
theorem exists_polynomial_exact_zero_support (T C : TateParameter K) (N : ℕ)
    (hN : 0 < N) (hroot : C.q^(2*N) = T.q) (h12 : (12 : K) ≠ 0) :
    ∃ P : WeierstrassCurve.Affine.CoordinateRing (Curve C), ∀ u : OffOrbit C,
      (evaluationAlg C h12 P u = 0 ↔ sourceCusp T N u.1) := by
  obtain ⟨P,hP⟩ := exists_sourceSquare_polynomial T C N hN hroot h12
  refine ⟨P, fun u => ?_⟩
  have hden : (u.1 : K)^(2*N) * C.theta (-u.1)^(4*N) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Units.ne_zero u.1))
      (pow_ne_zero _ (C.theta_neg_ne_zero u.2))
  rw [hP, div_eq_zero_iff, or_iff_left hden, pow_eq_zero_iff (by decide : 2 ≠ 0)]
  exact thetaPower_zero_iff T N u.1

/-- Exact scalar points of the original punctured preimage inside this chart. -/
abbrev sourcePuncturedCarrier (T C : TateParameter K) (N : ℕ) :=
  {u : OffOrbit C // ¬ sourceCusp T N u.1}

end Iut.SourceFaithful.GateAFiniteThetaSourcePunctures
#print axioms Iut.SourceFaithful.GateAFiniteThetaSourcePunctures.thetaPower_zero_iff
#print axioms Iut.SourceFaithful.GateAFiniteThetaSourcePunctures.exists_polynomial_exact_zero_support
