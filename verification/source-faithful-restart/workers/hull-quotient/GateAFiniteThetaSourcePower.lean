import GateAFiniteThetaOddFamilies

/-!
UNVERIFIED original root-parameter/power-map bridge. Unlike the power-period
F_N carrier, the actual doubled source parameter r satisfies r^(2N)=q_X.
The pullback is thetaOdd_{q_X}(u^N), with exponent-2N cusp section and root
line degree two. This does not identify its local unit/sign with the original
formal tau polynomial, nor construct a TempObj.
-/
noncomputable section
namespace Iut.SourceFaithful.GateAFiniteThetaSourcePower
open TateCurvesTheta Function
open GateAFiniteThetaOddFamilies
variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

def dilate (N : ℕ) (j : ℤ) : ℤ := (N : ℤ)*j
lemma dilate_injective {N : ℕ} (hN : 0 < N) : Injective (dilate N) := by
  intro a b hab
  exact mul_left_cancel₀ (by exact_mod_cast (Nat.ne_of_gt hN)) hab

def pullbackCoeff (T : TateParameter K) (N : ℕ) : ℤ → K :=
  Function.extend (dilate N) (oddCoeff T) 0

lemma pullbackCoeff_at (T : TateParameter K) {N : ℕ} (hN : 0 < N) (j : ℤ) :
    pullbackCoeff T N (dilate N j) = oddCoeff T j :=
  (dilate_injective hN).extend_apply _ _ j

lemma scalar_power_substitution (u : Kˣ) (N : ℕ) (j : ℤ) :
    (u : K) ^ dilate N j = ((u^N : Kˣ) : K)^j := by
  simp only [dilate, Units.val_pow_eq_pow_val]
  rw [zpow_mul, zpow_natCast]

lemma pullbackCoeff_eval_extend (T : TateParameter K) {N : ℕ}
    (hN : 0 < N) (u : Kˣ) :
    (fun n : ℤ => pullbackCoeff T N n * (u : K)^n) =
      Function.extend (dilate N) (fun j : ℤ => oddCoeff T j * ((u^N : Kˣ) : K)^j) 0 := by
  funext n
  by_cases hn : ∃ j, dilate N j = n
  · obtain ⟨j, rfl⟩ := hn
    rw [(dilate_injective hN).extend_apply, pullbackCoeff_at T hN,
      scalar_power_substitution]
  · rw [Function.extend_apply' _ _ _ hn]
    unfold pullbackCoeff
    rw [Function.extend_apply' _ _ _ hn]
    simp

lemma pullbackCoeff_summable (T : TateParameter K) {N : ℕ}
    (hN : 0 < N) (u : Kˣ) :
    Summable (fun n : ℤ => pullbackCoeff T N n * (u : K)^n) := by
  rw [pullbackCoeff_eval_extend T hN]
  exact (summable_extend_zero (dilate_injective hN)).mpr (oddCoeff_summable T (u^N))

lemma pullbackCoeff_value (T : TateParameter K) {N : ℕ}
    (hN : 0 < N) (u : Kˣ) :
    (∑' n : ℤ, pullbackCoeff T N n * (u : K)^n) = T.thetaOdd (u^N) := by
  rw [pullbackCoeff_eval_extend T hN, tsum_extend_zero (dilate_injective hN),
    oddCoeff_value]

/-- Literal substitution into the original theta, retaining the power map. -/
lemma sourcePower_value (T : TateParameter K) (N : ℕ) (u : Kˣ) :
    T.thetaOdd (u^N) = (u : K)^N * T.theta (-(u^(2*N))) := by
  unfold TateParameter.thetaOdd
  rw [Units.val_pow_eq_pow_val]
  congr 2
  rw [← pow_mul]
  congr 2
  ring

/-- The actual half-period parameter is a power of the specified root parameter. -/
def halfParameter (C : TateParameter K) (N : ℕ) (hN : 0 < N) : TateParameter K where
  q := C.q^N
  norm_lt_one := by
    simpa only [Units.val_pow_eq_pow_val, norm_pow] using
      pow_lt_one₀ (norm_nonneg (C.q : K)) C.norm_lt_one (Nat.ne_of_gt hN)

/-- The original doubled-source power pullback is an actual weight-2N section.
The input root equation is the source root equation, not a replacement carrier. -/
lemma actualSourcePower_weight (T C : TateParameter K) (N : ℕ) (hN : 0 < N)
    (hroot : C.q^(2*N) = T.q) :
    C.IsWeightFamily (2*N) (oddMultiplier (C.q^N) 1) (pullbackCoeff T N) := by
  let B := halfParameter C N hN
  have hp : (C.q^N)^2 = T.q := by
    rw [← pow_mul, Nat.mul_comm N 2, hroot]
  have hc := oddCoeff_weight T B (C.q^N) hp 1 (by simp [B, halfParameter])
  constructor
  · exact pullbackCoeff_summable T hN
  · intro n
    by_cases hn : ∃ j, dilate N j = n
    · obtain ⟨j, rfl⟩ := hn
      have hs : dilate N j + (2*N : ℕ) = dilate N (j+2) := by
        unfold dilate
        push_cast
        ring
      rw [hs, pullbackCoeff_at T hN, pullbackCoeff_at T hN]
      have h := hc.step j
      change (oddMultiplier (C.q^N) 1 : K) * oddCoeff T (j+2) =
        (C.q : K)^dilate N j * oddCoeff T j
      rw [scalar_power_substitution C.q N j]
      exact h
    · have hn' : ¬ ∃ j, dilate N j = n+(2*N : ℕ) := by
        rintro ⟨j, hj⟩
        apply hn
        refine ⟨j-2, ?_⟩
        unfold dilate at *
        push_cast at *
        linear_combination hj
      unfold pullbackCoeff
      rw [Function.extend_apply' _ _ _ hn', Function.extend_apply' _ _ _ hn]
      simp

end Iut.SourceFaithful.GateAFiniteThetaSourcePower
#print axioms Iut.SourceFaithful.GateAFiniteThetaSourcePower.pullbackCoeff_value
#print axioms Iut.SourceFaithful.GateAFiniteThetaSourcePower.actualSourcePower_weight
