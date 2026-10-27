import GateAFiniteThetaActualPowerFractions

/-! SOURCE ONLY. The SAME checked sparse pullback handles arbitrary positive
m, including the original mu_ell quotient map. Even TARGET weights2/4 remove
sign mismatch for any m. Accepted even2N sources are unchanged. This is not an
invariant-field/source-model identification or deletion of geometric sheets. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.GateAFiniteThetaGeneralPowerCoordinates
open TateCurvesTheta
open GateAFiniteThetaPowerCoordinates GateAFiniteThetaActualPowerFractions
open GateAFiniteThetaMonomialFamilies GateAFiniteThetaCoordinateSpan
open GateAFiniteThetaCoordinateEvaluation
variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

lemma generalEvenMultiplier (T C : TateParameter K) (m r : ℕ)
    (hroot : C.q^m=T.q) : multiplier T^(2*r)=multiplier C^(m*(2*r)) := by
  unfold multiplier
  rw [← hroot]
  simp only [inv_pow,mul_pow]
  have hs : (-1 : Kˣ)^(2*r)=1 := by rw [pow_mul]; simp
  have hs' : (-1 : Kˣ)^(m*(2*r))=1 := by
    rw [show m*(2*r)=2*(m*r) by ring,pow_mul]
    simp
  rw [hs,hs']
  simp only [mul_one,inv_inj,← pow_mul]

/-- Construct canonical source sections from ACTUAL even-weight target families. -/
def pullbackEvenSection (T C : TateParameter K) (m : ℕ) (hm : 0 < m)
    (hroot : C.q^m=T.q) (r : ℕ) (a : ℤ → K)
    (ha : T.IsWeightFamily (2*r) (multiplier T^(2*r)) a) : Space C (m*(2*r)) := by
  refine ⟨powerPullback a m,?_⟩
  have h := powerPullback_weight T C m hm hroot ha
  rw [generalEvenMultiplier T C m r hroot] at h
  exact h

/-- Arbitrary positive m; denominator is the SAME literal target theta square. -/
def denominator (T C : TateParameter K) (m : ℕ) (hm : 0 < m)
    (hroot : C.q^m=T.q) : Space C (m*2) :=
  pullbackEvenSection T C m hm hroot 1 T.thetaSqFam T.isWeightFamily_thetaSqFam

def xNumerator (T C : TateParameter K) (m : ℕ) (hm : 0 < m)
    (hroot : C.q^m=T.q) : Space C (m*2) :=
  pullbackEvenSection T C m hm hroot 1 T.XThetaSqCoeff T.isWeightFamily_XThetaSq

def yNumerator (T C : TateParameter K) (m : ℕ) (hm : 0 < m)
    (hroot : C.q^m=T.q) : Space C (m*4) :=
  pullbackEvenSection T C m hm hroot 2 (yThetaFour T) (yThetaFour_weight T)

/-- Actual coefficient-derived coordinate polynomials for BOTH odd/even m.
No rationality/coordinate-span premise is supplied by the caller. -/
theorem exists_generalPowerPolynomials (T C : TateParameter K) (m : ℕ)
    (hm : 0 < m) (hroot : C.q^m=T.q) (h12 : (12 : K) ≠ 0) :
    ∃ A B D : WeierstrassCurve.Affine.CoordinateRing (Curve C),
      (∀ u : OffOrbit C, evaluationAlg C h12 D u =
        T.theta (-(u.1^m))^2 / C.theta (-u.1)^(m*2)) ∧
      ∀ u : OffOrbit C,
        (∀ k : ℤ, (T.q : K)^k * ((u.1^m : Kˣ) : K) ≠ 1) →
        evaluationAlg C h12 D u ≠ 0 ∧
        evaluationAlg C h12 A u = T.X (u.1^m)*evaluationAlg C h12 D u ∧
        evaluationAlg C h12 B u = T.Y (u.1^m)*evaluationAlg C h12 D u^2 := by
  obtain ⟨A,hA⟩ := normalized_section_polynomial C h12 (by omega : 0 < m*2)
    (xNumerator T C m hm hroot)
  obtain ⟨D,hD⟩ := normalized_section_polynomial C h12 (by omega : 0 < m*2)
    (denominator T C m hm hroot)
  obtain ⟨B,hB⟩ := normalized_section_polynomial C h12 (by omega : 0 < m*4)
    (yNumerator T C m hm hroot)
  have hd (u : OffOrbit C) : evaluationAlg C h12 D u =
      T.theta (-(u.1^m))^2 / C.theta (-u.1)^(m*2) := by
    have h := congrFun hD u
    have hs := (powerPullback_hasSum T.thetaSqFam m hm u.1
      (T.hasSum_thetaSqFam (u.1^m))).tsum_eq
    change (∑' j : ℤ, powerPullback T.thetaSqFam m j*(u.1 : K)^j) /
      C.theta (-u.1)^(m*2) = evaluationAlg C h12 D u at h
    rw [hs] at h
    exact h.symm
  refine ⟨A,B,D,hd,fun u hu => ?_⟩
  have hAx := congrFun hA u
  have hBx := congrFun hB u
  have hx := (powerPullback_hasSum T.XThetaSqCoeff m hm u.1
    (T.hasSum_XThetaSqCoeff hu)).tsum_eq
  have hy := (powerPullback_hasSum (yThetaFour T) m hm u.1
    (yThetaFour_hasSum T (u.1^m) hu)).tsum_eq
  change (∑' j : ℤ, powerPullback T.XThetaSqCoeff m j*(u.1 : K)^j) /
    C.theta (-u.1)^(m*2) = evaluationAlg C h12 A u at hAx
  change (∑' j : ℤ, powerPullback (yThetaFour T) m j*(u.1 : K)^j) /
    C.theta (-u.1)^(m*4) = evaluationAlg C h12 B u at hBx
  rw [hx] at hAx
  rw [hy] at hBx
  refine ⟨?_,?_,?_⟩
  · rw [hd]
    exact div_ne_zero (pow_ne_zero _ (T.theta_neg_ne_zero hu))
      (pow_ne_zero _ (C.theta_neg_ne_zero u.2))
  · rw [← hAx,hd]
    ring
  · rw [← hBx,hd,div_pow]
    simp only [← pow_mul,Nat.mul_assoc]
    ring

end Iut.SourceFaithful.GateAFiniteThetaGeneralPowerCoordinates
#print axioms Iut.SourceFaithful.GateAFiniteThetaGeneralPowerCoordinates.pullbackEvenSection
#print axioms Iut.SourceFaithful.GateAFiniteThetaGeneralPowerCoordinates.exists_generalPowerPolynomials
