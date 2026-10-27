import GateAFiniteThetaSourcePower
import GateAFiniteThetaCoordinateSpan
import Iut.SourceFaithful.Algebra.AristotleTask1

/-! SOURCE-ONLY: instantiate the checked scalar normalization on actual source
coefficient families, then use the proved coordinate span (no SpanTheorem input).
The polynomial is on the actual root-parameter Tate curve. No original native
coordinate map, prescribed source line, finite cover or marked fibre is inferred. -/
noncomputable section
namespace Iut.SourceFaithful.GateAFiniteThetaSourceSquare
open TateCurvesTheta
open GateAFiniteThetaSourcePower GateAFiniteThetaOddFamilies
open GateAFiniteThetaMonomialFamilies GateAFiniteThetaCoordinateSpan
open GateAFiniteThetaCoordinateEvaluation
variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

abbrev squareCoefficients (T : TateParameter K) (N : ℕ) :=
  GateAKernels.Task1.convSq (pullbackCoeff T N)

def normalizedCoefficients (T : TateParameter K) (N : ℕ) :=
  GateAKernels.Task1.normalized (squareCoefficients T N) N

lemma square_hasSum (T C : TateParameter K) (N : ℕ) (hN : 0 < N)
    (hroot : C.q^(2*N) = T.q) (u : Kˣ) :
    HasSum (fun j : ℤ => squareCoefficients T N j * (u : K)^j)
      (T.thetaOdd (u^N)^2) := by
  have hc := actualSourcePower_weight T C N hN hroot
  have hs := hc.conv_hasSum hc u
  have he : (fun j : ℤ => (∑' m : ℤ,
      pullbackCoeff T N (j-m) * pullbackCoeff T N m) * (u : K)^j) =
      (fun j : ℤ => squareCoefficients T N j * (u : K)^j) := by
    funext j
    congr 1
    apply tsum_congr
    intro m
    exact mul_comm _ _
  rw [he, pullbackCoeff_value T hN u, ← pow_two] at hs
  exact hs

lemma square_recurrence (T C : TateParameter K) (N : ℕ) (hN : 0 < N)
    (hroot : C.q^(2*N) = T.q) (j : ℤ) :
    (-( (C.q : K)^N)⁻¹)^2 * squareCoefficients T N (j+4*N) =
      (C.q : K)^j * squareCoefficients T N j := by
  apply GateAKernels.Task1.conv_recurrence (pullbackCoeff T N)
    (-((C.q : K)^N)⁻¹) (C.q : K) N (Units.ne_zero C.q)
  intro k
  have hk := (actualSourcePower_weight T C N hN hroot).step k
  simpa [oddMultiplier, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val,
    zpow_neg, zpow_natCast] using hk

/-- Actual original source family in the canonical normalized weight space. -/
def sourceSquareSection (T C : TateParameter K) (N : ℕ) (hN : 0 < N)
    (hroot : C.q^(2*N) = T.q) : Space C (4*N) := by
  refine ⟨normalizedCoefficients T N, ?_⟩
  constructor
  · intro u
    exact GateAKernels.Task1.normalized_summable (squareCoefficients T N) N
      (u : K) (Units.ne_zero u) (square_hasSum T C N hN hroot u).summable
  · intro j
    have h := GateAKernels.Task1.normalized_recurrence (squareCoefficients T N)
      (C.q : K) N (Units.ne_zero C.q) (square_recurrence T C N hN hroot) j
    have hm : ((multiplier C ^ (4*N) : Kˣ) : K) =
        ((C.q : K)^(4*N))⁻¹ := by
      simp only [multiplier, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
        Units.val_mul, Units.val_neg, Units.val_one, inv_pow, mul_pow]
      simp [show (-1 : K)^(4*N)=1 by rw [pow_mul]; norm_num]
    simpa only [hm, normalizedCoefficients, Nat.cast_mul, Nat.cast_ofNat] using h

/-- No auxiliary theta block or extra divisor is inverted. -/
theorem exists_sourceSquare_polynomial (T C : TateParameter K) (N : ℕ)
    (hN : 0 < N) (hroot : C.q^(2*N) = T.q) (h12 : (12 : K) ≠ 0) :
    ∃ P : WeierstrassCurve.Affine.CoordinateRing (Curve C), ∀ u : OffOrbit C,
      evaluationAlg C h12 P u = T.thetaOdd (u.1^N)^2 /
        ((u.1 : K)^(2*N) * C.theta (-u.1)^(4*N)) := by
  obtain ⟨P,hP⟩ := normalized_section_polynomial C h12 (by omega : 0 < 4*N)
    (sourceSquareSection T C N hN hroot)
  refine ⟨P, fun u => ?_⟩
  have he := congrFun hP u
  have hs := (GateAKernels.Task1.normalized_hasSum (squareCoefficients T N) N
    (u.1 : K) (T.thetaOdd (u.1^N)^2) (Units.ne_zero u.1)
      (square_hasSum T C N hN hroot u.1)).tsum_eq
  change (∑' j : ℤ, normalizedCoefficients T N j * (u.1 : K)^j) /
    C.theta (-u.1)^(4*N) = evaluationAlg C h12 P u at he
  rw [normalizedCoefficients, hs] at he
  rw [← he]
  field_simp

end Iut.SourceFaithful.GateAFiniteThetaSourceSquare
#print axioms Iut.SourceFaithful.GateAFiniteThetaSourceSquare.square_hasSum
#print axioms Iut.SourceFaithful.GateAFiniteThetaSourceSquare.square_recurrence
#print axioms Iut.SourceFaithful.GateAFiniteThetaSourceSquare.sourceSquareSection
#print axioms Iut.SourceFaithful.GateAFiniteThetaSourceSquare.exists_sourceSquare_polynomial
