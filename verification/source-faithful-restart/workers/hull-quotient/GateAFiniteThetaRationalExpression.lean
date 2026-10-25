import GateAFiniteThetaOddFamilies
import GateAFiniteThetaCoordinateSpan
import Mathlib.Tactic.Group

/-!
UNVERIFIED source-compatible rational expression for literal F_N. The actual
coefficient families are constructed, multiplied by the same concrete theta
block, and expanded using the checked coordinate basis. The equality retains
the common open; it does not cancel through zeros or identify a finite cover.
-/
noncomputable section
namespace Iut.SourceFaithful.GateAFiniteThetaRationalExpression
open TateCurvesTheta Module
open GateAFiniteThetaOddFamilies GateAFiniteThetaMonomialFamilies
open GateAFiniteThetaCoordinateEvaluation GateAFiniteThetaCoordinateSpan
variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

def commonBlock (C : TateParameter K) (p : Kˣ) (M : ℕ) : Kˣ :=
  C.q⁻¹ * oddMultiplier p M * (multiplier C ^ (2*M+1))⁻¹

lemma commonBlock_multiplier (C : TateParameter K) (p : Kˣ) (M : ℕ) :
    oddMultiplier p M * (C.q * commonBlock C p M)⁻¹ = multiplier C ^ (2*M+1) := by
  have hqe : C.q * commonBlock C p M =
      oddMultiplier p M * (multiplier C ^ (2*M+1))⁻¹ := by
    unfold commonBlock
    group
  rw [hqe, mul_inv_rev, inv_inv, ← mul_assoc,
    mul_comm (oddMultiplier p M) (multiplier C ^ (2*M+1)),
    mul_assoc, mul_inv_cancel, mul_one]

/-- The numerator is an actual normalized positive-weight section. -/
def numeratorSection (T C : TateParameter K) (p : Kˣ) (M : ℕ)
    (hp : p^2 = T.q) (hC : C.q = p^M) : Space C (2*M+1) :=
  ⟨conv (oddCoeff T) (C.thetaBlock (commonBlock C p M)), by
    change C.IsWeightFamily (2*M+1) (multiplier C ^ (2*M+1))
      (fun j => ∑' r : ℤ, oddCoeff T (j-r) * C.thetaBlock (commonBlock C p M) r)
    have h := (oddCoeff_weight T C p hp M hC).conv
      (C.isWeightFamily_thetaBlock (commonBlock C p M))
    rw [commonBlock_multiplier] at h
    exact h⟩

/-- The denominator retains all N copies of the original level theta. -/
def denominatorSection (TN C : TateParameter K) (p : Kˣ) (N k : ℕ)
    (hTN : (p^N)^2 = TN.q) (hC : C.q = p^(N*k)) : Space C (2*(N*k)+1) :=
  ⟨conv (powerCoeff (oddCoeff TN) N) (C.thetaBlock (commonBlock C p (N*k))), by
    change C.IsWeightFamily (2*(N*k)+1) (multiplier C ^ (2*(N*k)+1))
      (fun j => ∑' r : ℤ, powerCoeff (oddCoeff TN) N (j-r) *
        C.thetaBlock (commonBlock C p (N*k)) r)
    have h := (denominator_weight_level TN C p N k hTN hC).conv
      (C.isWeightFamily_thetaBlock (commonBlock C p (N*k)))
    rw [commonBlock_multiplier] at h
    exact h⟩

lemma numeratorSection_value (T C : TateParameter K) (p : Kˣ) (M : ℕ)
    (hp : p^2 = T.q) (hC : C.q = p^M) (u : OffOrbit C) :
    normalizedEvaluation C (2*M+1) (numeratorSection T C p M hp hC) u =
      T.thetaOdd u.1 * C.theta (commonBlock C p M * u.1) /
        C.theta (-u.1) ^ (2*M+1) := by
  have h := ((oddCoeff_weight T C p hp M hC).conv_hasSum
    (C.isWeightFamily_thetaBlock (commonBlock C p M)) u.1).tsum_eq
  change (∑' j : ℤ, (∑' r : ℤ, oddCoeff T (j-r) *
    C.thetaBlock (commonBlock C p M) r) * (u.1 : K)^j) /
      C.theta (-u.1) ^ (2*M+1) = _
  rw [h, oddCoeff_value, C.tsum_thetaBlock]

lemma denominatorSection_value (TN C : TateParameter K) (p : Kˣ) (N k : ℕ)
    (hTN : (p^N)^2 = TN.q) (hC : C.q = p^(N*k)) (u : OffOrbit C) :
    normalizedEvaluation C (2*(N*k)+1) (denominatorSection TN C p N k hTN hC) u =
      TN.thetaOdd u.1 ^ N * C.theta (commonBlock C p (N*k) * u.1) /
        C.theta (-u.1) ^ (2*(N*k)+1) := by
  have h := ((denominator_weight_level TN C p N k hTN hC).conv_hasSum
    (C.isWeightFamily_thetaBlock (commonBlock C p (N*k))) u.1).tsum_eq
  change (∑' j : ℤ, (∑' r : ℤ, powerCoeff (oddCoeff TN) N (j-r) *
    C.thetaBlock (commonBlock C p (N*k)) r) * (u.1 : K)^j) /
      C.theta (-u.1) ^ (2*(N*k)+1) = _
  rw [h, denominator_value_level TN C p N k hTN hC, C.tsum_thetaBlock]

/-- Construct actual coordinate polynomials for literal F_N on the common open.
Carrier k=4 is q^(2N), retaining the original doubled-source lattice. -/
theorem exists_actual_F_coordinate_ratio (T TN C : TateParameter K)
    (p : Kˣ) (N k : ℕ) (hp : p^2 = T.q) (hTN : (p^N)^2 = TN.q)
    (hC : C.q = p^(N*k)) (h12 : (12 : K) ≠ 0) :
    ∃ r s : WeierstrassCurve.Affine.CoordinateRing (Curve C),
      ∀ u : OffOrbit C, TN.thetaOdd u.1 ≠ 0 →
        C.theta (commonBlock C p (N*k) * u.1) ≠ 0 →
        evaluationAlg C h12 s u ≠ 0 ∧
          Algebra.ThetaAutomorphy.F p N u.1 =
            evaluationAlg C h12 r u / evaluationAlg C h12 s u := by
  obtain ⟨r, hr⟩ := normalized_section_polynomial C h12 (by omega : 0 < 2*(N*k)+1)
    (numeratorSection T C p (N*k) hp hC)
  obtain ⟨s, hs⟩ := normalized_section_polynomial C h12 (by omega : 0 < 2*(N*k)+1)
    (denominatorSection TN C p N k hTN hC)
  refine ⟨r, s, ?_⟩
  intro u hden hblock
  have hr' := congrFun hr u
  have hs' := congrFun hs u
  rw [numeratorSection_value] at hr'
  rw [denominatorSection_value] at hs'
  have ht : C.theta (-u.1) ^ (2*(N*k)+1) ≠ 0 :=
    pow_ne_zero _ (C.theta_neg_ne_zero u.2)
  have hd : TN.thetaOdd u.1 ^ N ≠ 0 := pow_ne_zero _ hden
  constructor
  · rw [← hs']
    exact div_ne_zero (mul_ne_zero hd hblock) ht
  · rw [← hr', ← hs', Algebra.ThetaLibraryBridge.F_eq_library T TN p N hp hTN]
    field_simp [ht, hd, hblock]
    <;> ring

end Iut.SourceFaithful.GateAFiniteThetaRationalExpression
#print axioms Iut.SourceFaithful.GateAFiniteThetaRationalExpression.exists_actual_F_coordinate_ratio
