import GateAFiniteThetaSourcePunctures

/-! SOURCE-ONLY first actual coefficient construction for the original power
map. Pull back TARGET coordinate numerators, not the power-period F carrier.
No algebraic isogeny or relation is postulated. -/
noncomputable section
namespace Iut.SourceFaithful.GateAFiniteThetaPowerCoordinates
open TateCurvesTheta Function
open GateAFiniteThetaSourcePower GateAFiniteThetaMonomialFamilies
variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

def powerPullback (a : ℤ → K) (m : ℕ) : ℤ → K :=
  Function.extend (dilate m) a 0

lemma powerPullback_at (a : ℤ → K) (m : ℕ) (hm : 0 < m) (j : ℤ) :
    powerPullback a m (dilate m j) = a j :=
  (dilate_injective hm).extend_apply _ _ j

lemma powerPullback_eval (a : ℤ → K) (m : ℕ) (hm : 0 < m) (u : Kˣ) :
    (fun j : ℤ => powerPullback a m j * (u : K)^j) =
      Function.extend (dilate m) (fun j : ℤ => a j * ((u^m : Kˣ) : K)^j) 0 := by
  funext n
  by_cases hn : ∃ j, dilate m j = n
  · obtain ⟨j,rfl⟩ := hn
    rw [(dilate_injective hm).extend_apply, powerPullback_at a m hm,
      scalar_power_substitution]
  · rw [Function.extend_apply' _ _ _ hn]
    unfold powerPullback
    rw [Function.extend_apply' _ _ _ hn]
    simp

/-- Literal coefficient pullback preserves convergence and gives degree m*k. -/
lemma powerPullback_weight (T C : TateParameter K) (m : ℕ) (hm : 0 < m)
    (hroot : C.q^m = T.q) {k : ℕ} {A : Kˣ} {a : ℤ → K}
    (ha : T.IsWeightFamily k A a) :
    C.IsWeightFamily (m*k) A (powerPullback a m) := by
  constructor
  · intro u
    rw [powerPullback_eval a m hm]
    exact (summable_extend_zero (dilate_injective hm)).mpr (ha.summable (u^m))
  · intro n
    by_cases hn : ∃ j, dilate m j = n
    · obtain ⟨j,rfl⟩ := hn
      have he : dilate m j + (m*k : ℕ) = dilate m (j+k) := by
        unfold dilate
        push_cast
        ring
      rw [he, powerPullback_at a m hm, powerPullback_at a m hm]
      have h := ha.step j
      rw [← hroot, Units.val_pow_eq_pow_val] at h
      rw [scalar_power_substitution C.q m j]
      exact h
    · have hn' : ¬ ∃ j, dilate m j = n+(m*k : ℕ) := by
        rintro ⟨j,hj⟩
        apply hn
        refine ⟨j-k, ?_⟩
        unfold dilate at *
        push_cast at *
        linear_combination hj
      unfold powerPullback
      rw [Function.extend_apply' _ _ _ hn', Function.extend_apply' _ _ _ hn]
      simp

lemma powerPullback_hasSum (a : ℤ → K) (m : ℕ) (hm : 0 < m) (u : Kˣ)
    {v : K} (ha : HasSum (fun j : ℤ => a j * ((u^m : Kˣ) : K)^j) v) :
    HasSum (fun j : ℤ => powerPullback a m j * (u : K)^j) v := by
  rw [powerPullback_eval a m hm]
  exact (hasSum_extend_zero (dilate_injective hm)).mpr ha

/-- TARGET X-coordinate numerator, pulled back by the original 2N-power. -/
def xNumerator (T : TateParameter K) (N : ℕ) :=
  powerPullback T.XThetaSqCoeff (2*N)

/-- TARGET Y numerator with FOUR theta factors: even weight avoids the
anti-invariant sign of theta cubed under the source period. -/
def yThetaFour (T : TateParameter K) : ℤ → K :=
  conv T.YThetaCubeCoeff (T.thetaBlock (-1))

def yNumerator (T : TateParameter K) (N : ℕ) :=
  powerPullback (yThetaFour T) (2*N)

lemma evenMultiplier (T C : TateParameter K) (N r : ℕ)
    (hroot : C.q^(2*N) = T.q) :
    multiplier T^(2*r) = multiplier C^((2*N)*(2*r)) := by
  unfold multiplier
  rw [← hroot]
  simp only [inv_pow, mul_pow]
  have hs : (-1 : Kˣ)^(2*r) = 1 := by rw [pow_mul]; simp
  have hs' : (-1 : Kˣ)^((2*N)*(2*r)) = 1 := by
    rw [show (2*N)*(2*r)=2*((2*N)*r) by ring, pow_mul]
    simp
  rw [hs, hs']
  simp only [mul_one, inv_inj, ← pow_mul]

/-- Actual TARGET denominator/X numerator sections have source degree4N. -/
def xSection (T C : TateParameter K) (N : ℕ) (hN : 0 < N)
    (hroot : C.q^(2*N) = T.q) :
    GateAFiniteThetaCoordinateSpan.Space C ((2*N)*2) := by
  refine ⟨xNumerator T N, ?_⟩
  have h := powerPullback_weight T C (2*N) (by omega) hroot T.isWeightFamily_XThetaSq
  rw [evenMultiplier T C N 1 hroot] at h
  exact h

def denominatorSection (T C : TateParameter K) (N : ℕ) (hN : 0 < N)
    (hroot : C.q^(2*N) = T.q) :
    GateAFiniteThetaCoordinateSpan.Space C ((2*N)*2) := by
  refine ⟨powerPullback T.thetaSqFam (2*N), ?_⟩
  have h := powerPullback_weight T C (2*N) (by omega) hroot T.isWeightFamily_thetaSqFam
  rw [evenMultiplier T C N 1 hroot] at h
  exact h

lemma yThetaFour_weight (T : TateParameter K) :
    T.IsWeightFamily 4 (multiplier T^4) (yThetaFour T) := by
  have h := T.isWeightFamily_YThetaCube.conv (T.isWeightFamily_thetaBlock (-1))
  change T.IsWeightFamily (3+1) (multiplier T^3 * multiplier T) (yThetaFour T) at h
  rw [← pow_succ] at h
  exact h

def ySection (T C : TateParameter K) (N : ℕ) (hN : 0 < N)
    (hroot : C.q^(2*N) = T.q) :
    GateAFiniteThetaCoordinateSpan.Space C ((2*N)*4) := by
  refine ⟨yNumerator T N, ?_⟩
  have h := powerPullback_weight T C (2*N) (by omega) hroot (yThetaFour_weight T)
  rw [evenMultiplier T C N 2 hroot] at h
  exact h

end Iut.SourceFaithful.GateAFiniteThetaPowerCoordinates
#print axioms Iut.SourceFaithful.GateAFiniteThetaPowerCoordinates.powerPullback_weight
#print axioms Iut.SourceFaithful.GateAFiniteThetaPowerCoordinates.powerPullback_hasSum

namespace Iut.SourceFaithful.GateAFiniteThetaPowerCoordinates
open TateCurvesTheta
open GateAFiniteThetaCoordinateSpan GateAFiniteThetaCoordinateEvaluation
variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

/-- Cross-multiplied ORIGINAL power-map X coordinate; its only target-domain
hypothesis is the literal preimage of the original cusp complement. -/
theorem exists_xCoordinate_polynomials (T C : TateParameter K) (N : ℕ)
    (hN : 0 < N) (hroot : C.q^(2*N) = T.q) (h12 : (12 : K) ≠ 0) :
    ∃ A D : WeierstrassCurve.Affine.CoordinateRing (Curve C),
      ∀ u : OffOrbit C,
      (∀ k : ℤ, (T.q : K)^k * ((u.1^(2*N) : Kˣ) : K) ≠ 1) →
      evaluationAlg C h12 D u ≠ 0 ∧
      evaluationAlg C h12 A u = T.X (u.1^(2*N)) * evaluationAlg C h12 D u := by
  obtain ⟨A,hA⟩ := normalized_section_polynomial C h12 (by omega : 0 < (2*N)*2)
    (xSection T C N hN hroot)
  obtain ⟨D,hD⟩ := normalized_section_polynomial C h12 (by omega : 0 < (2*N)*2)
    (denominatorSection T C N hN hroot)
  refine ⟨A,D,fun u hu => ?_⟩
  have hAx := congrFun hA u
  have hDx := congrFun hD u
  have hx := (powerPullback_hasSum T.XThetaSqCoeff (2*N) (by omega) u.1
    (T.hasSum_XThetaSqCoeff hu)).tsum_eq
  have hd := (powerPullback_hasSum T.thetaSqFam (2*N) (by omega) u.1
    (T.hasSum_thetaSqFam (u.1^(2*N)))).tsum_eq
  change (∑' j : ℤ, powerPullback T.XThetaSqCoeff (2*N) j * (u.1 : K)^j) /
    C.theta (-u.1)^((2*N)*2) = evaluationAlg C h12 A u at hAx
  change (∑' j : ℤ, powerPullback T.thetaSqFam (2*N) j * (u.1 : K)^j) /
    C.theta (-u.1)^((2*N)*2) = evaluationAlg C h12 D u at hDx
  rw [hx] at hAx
  rw [hd] at hDx
  constructor
  · rw [← hDx]
    exact div_ne_zero (pow_ne_zero _ (T.theta_neg_ne_zero hu))
      (pow_ne_zero _ (C.theta_neg_ne_zero u.2))
  · rw [← hAx, ← hDx]
    ring

end Iut.SourceFaithful.GateAFiniteThetaPowerCoordinates
#print axioms Iut.SourceFaithful.GateAFiniteThetaPowerCoordinates.xSection
#print axioms Iut.SourceFaithful.GateAFiniteThetaPowerCoordinates.denominatorSection
#print axioms Iut.SourceFaithful.GateAFiniteThetaPowerCoordinates.ySection
#print axioms Iut.SourceFaithful.GateAFiniteThetaPowerCoordinates.exists_xCoordinate_polynomials
