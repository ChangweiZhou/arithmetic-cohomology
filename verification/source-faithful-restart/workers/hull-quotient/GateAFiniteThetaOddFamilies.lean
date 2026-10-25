import GateAFiniteThetaMonomialFamilies
import TateCurvesTheta.Theta.Inversion
import Iut.SourceFaithful.Algebra.ThetaLibraryBridge

/-!
Literal Laurent coefficients of the original thetaOdd series, embedded at odd
integer exponents. This is coefficient/convergence source work for F_N, not a
finite cover or an assumption that F_N is algebraic. UNVERIFIED draft.
-/
noncomputable section
namespace Iut.SourceFaithful.GateAFiniteThetaOddFamilies
open TateCurvesTheta Function
variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
variable (T : TateParameter K)

def oddEmbedding (r : ℤ) : ℤ := 2*r+1
lemma oddEmbedding_injective : Injective oddEmbedding := by
  intro r s h
  unfold oddEmbedding at h
  omega

def oddCoeff : ℤ → K := Function.extend oddEmbedding (T.thetaBlock (-1)) 0

lemma oddCoeff_at (r : ℤ) : oddCoeff T (oddEmbedding r) = T.thetaBlock (-1) r :=
  oddEmbedding_injective.extend_apply _ _ r

set_option pp.all true in
lemma oddCoeff_eval_extend (u : Kˣ) :
    (fun n : ℤ => oddCoeff T n * (u : K)^n) =
      Function.extend oddEmbedding (fun r : ℤ => (u : K) * T.thetaTerm (-(u^2)) r) 0 := by
  funext n
  by_cases hn : ∃ r, oddEmbedding r = n
  · obtain ⟨r, rfl⟩ := hn
    rw [oddEmbedding_injective.extend_apply, oddCoeff_at]
    simp only [TateParameter.thetaBlock, TateParameter.thetaTerm,
      Units.val_neg, Units.val_pow_eq_pow_val, Units.val_one]
    rw [show -(u : K)^2 = (-1 : K)*(u : K)^2 by ring, mul_zpow]
    simp only [oddEmbedding, zpow_add₀ (Units.ne_zero u), zpow_one,
      zpow_mul, zpow_natCast]
    simp only [mul_assoc, mul_left_comm, mul_comm]
    cases r <;> simp only [zpow_ofNat, zpow_negSucc] <;>
      simp only [mul_assoc, mul_left_comm, mul_comm]
  · rw [Function.extend_apply' _ _ n hn]
    unfold oddCoeff
    rw [Function.extend_apply' _ _ n hn]
    simp

/-- Global convergence is inherited from the literal pinned theta series. -/
lemma oddCoeff_summable (u : Kˣ) :
    Summable (fun n : ℤ => oddCoeff T n * (u : K)^n) := by
  rw [oddCoeff_eval_extend]
  exact (summable_extend_zero oddEmbedding_injective).mpr
    ((T.thetaTerm_summable (-(u^2))).mul_left (u : K))

/-- The embedded series is precisely the original odd theta, with its u factor. -/
lemma oddCoeff_value (u : Kˣ) :
    (∑' n : ℤ, oddCoeff T n * (u : K)^n) = T.thetaOdd u := by
  rw [oddCoeff_eval_extend, tsum_extend_zero oddEmbedding_injective,
    tsum_mul_left]
  rfl

/-- The exact carrier multiplier, retaining the inverse sign exponent. -/
def oddMultiplier (p : Kˣ) (N : ℕ) : Kˣ :=
  (-1 : Kˣ) ^ (-(N : ℤ)) * p ^ (-((N : ℤ)*(N : ℤ)))

/-- Literal unit coefficients obey the carrier p^N, weight-2N recursion. -/
lemma oddUnit_step (p : Kˣ) (hp : p^2 = T.q) (N : ℕ) (r : ℤ) :
    oddMultiplier p N *
      (T.q ^ thetaExp (r+N) * (-1 : Kˣ) ^ (r+N)) =
    (p ^ N) ^ (2*r+1) * (T.q ^ thetaExp r * (-1 : Kˣ)^r) := by
  have hq (s : ℤ) : T.q ^ thetaExp s = p ^ (2*thetaExp s) := by
    rw [← hp, ← zpow_natCast, ← zpow_mul]
    norm_num
  have he : -((N : ℤ)*(N : ℤ)) + 2*thetaExp (r+N) =
      (N : ℤ)*(2*r+1) + 2*thetaExp r := by
    have h1 := two_mul_thetaExp (r+N)
    have h2 := two_mul_thetaExp r
    nlinarith
  rw [hq, hq]
  unfold oddMultiplier
  calc
    (-1 : Kˣ) ^ (-(N : ℤ)) * p ^ (-((N : ℤ)*(N : ℤ))) *
        (p ^ (2*thetaExp (r+N)) * (-1 : Kˣ) ^ (r+N)) =
      (p ^ (-((N : ℤ)*(N : ℤ))) * p ^ (2*thetaExp (r+N))) *
        ((-1 : Kˣ) ^ (-(N : ℤ)) * (-1 : Kˣ) ^ (r+N)) := by ac_rfl
    _ = p ^ ((N : ℤ)*(2*r+1) + 2*thetaExp r) * (-1 : Kˣ)^r := by
      rw [← zpow_add, ← zpow_add, he]
      congr 2
      ring
    _ = (p ^ N) ^ (2*r+1) * (p ^ (2*thetaExp r) * (-1 : Kˣ)^r) := by
      rw [zpow_add, zpow_mul p (N : ℤ) (2*r+1), zpow_natCast]
      simp only [mul_assoc, mul_left_comm, mul_comm]

/-- The original odd theta is an actual weight-2N family on carrier p^N. -/
lemma oddCoeff_weight (C : TateParameter K) (p : Kˣ) (hp : p^2 = T.q)
    (N : ℕ) (hC : C.q = p^N) :
    C.IsWeightFamily (2*N) (oddMultiplier p N) (oddCoeff T) := by
  constructor
  · exact oddCoeff_summable T
  · intro n
    by_cases hn : ∃ r, oddEmbedding r = n
    · obtain ⟨r, rfl⟩ := hn
      have hs : oddEmbedding r + (2*N : ℕ) = oddEmbedding (r+N) := by
        unfold oddEmbedding
        push_cast
        ring
      rw [hs, oddCoeff_at, oddCoeff_at]
      have h := congrArg (fun v : Kˣ => (v : K)) (oddUnit_step T p hp N r)
      simpa only [TateParameter.thetaBlock, hC, oddEmbedding,
        Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_neg, Units.val_one] using h
    · have hn' : ¬ ∃ r, oddEmbedding r = n+(2*N : ℕ) := by
        rintro ⟨r, hr⟩
        apply hn
        refine ⟨r-N, ?_⟩
        unfold oddEmbedding at *
        push_cast at *
        omega
      unfold oddCoeff
      rw [Function.extend_apply' _ _ _ hn', Function.extend_apply' _ _ _ hn]
      simp

/-- Convolution powers for arbitrary literal multiplier, needed for the denominator. -/
lemma power_weight_any {d : ℕ} {A : Kˣ} {c : ℤ → K}
    (hc : T.IsWeightFamily d A c) (n : ℕ) :
    T.IsWeightFamily (d*n) (A^n)
      (GateAFiniteThetaMonomialFamilies.powerCoeff c n) := by
  induction n with
  | zero => simpa [GateAFiniteThetaMonomialFamilies.powerCoeff] using
      GateAFiniteThetaMonomialFamilies.one_weight T
  | succ n ih =>
    have h := ih.conv hc
    change T.IsWeightFamily (d*(n+1)) (A^(n+1))
      (fun j => ∑' m : ℤ,
        GateAFiniteThetaMonomialFamilies.powerCoeff c n (j-m) * c m)
    simpa only [Nat.mul_succ, pow_succ] using h

lemma oddMultiplier_power (p : Kˣ) (N : ℕ) :
    oddMultiplier (p^N) 1 ^ N = oddMultiplier p N := by
  unfold oddMultiplier
  simp only [Nat.cast_one, one_mul]
  rw [mul_pow]
  simp only [← zpow_natCast, ← zpow_mul]
  congr 1 <;> congr 1 <;> ring

/-- N copies of the actual denominator have the exact same weight and multiplier. -/
lemma denominator_weight (TN C : TateParameter K) (p : Kˣ) (N : ℕ)
    (hTN : (p^N)^2 = TN.q) (hC : C.q = p^N) :
    C.IsWeightFamily (2*N) (oddMultiplier p N)
      (GateAFiniteThetaMonomialFamilies.powerCoeff (oddCoeff TN) N) := by
  have hd := oddCoeff_weight TN C (p^N) hTN 1 (by simpa using hC)
  have h := power_weight_any C hd N
  simpa only [Nat.mul_one, oddMultiplier_power] using h

lemma power_value_any {d : ℕ} {A : Kˣ} {c : ℤ → K}
    (hc : T.IsWeightFamily d A c) (n : ℕ) (u : Kˣ) :
    (∑' j : ℤ, GateAFiniteThetaMonomialFamilies.powerCoeff c n j * (u : K)^j) =
      (∑' j : ℤ, c j * (u : K)^j)^n := by
  induction n with
  | zero => simp [GateAFiniteThetaMonomialFamilies.powerCoeff,
      GateAFiniteThetaMonomialFamilies.one_value]
  | succ n ih =>
    have h := ((power_weight_any T hc n).conv_hasSum hc u).tsum_eq
    change (∑' j : ℤ, GateAFiniteThetaMonomialFamilies.powerCoeff c (n+1) j *
      (u : K)^j) = _ at h
    rw [h, ih, pow_succ]

lemma denominator_value (TN C : TateParameter K) (p : Kˣ) (N : ℕ)
    (hTN : (p^N)^2 = TN.q) (hC : C.q = p^N) (u : Kˣ) :
    (∑' j : ℤ, GateAFiniteThetaMonomialFamilies.powerCoeff (oddCoeff TN) N j *
      (u : K)^j) = TN.thetaOdd u ^ N := by
  have hd := oddCoeff_weight TN C (p^N) hTN 1 (by simpa using hC)
  rw [power_value_any C hd, oddCoeff_value]

/-- Literal F_N is the ratio of these two actual same-weight coefficient families. -/
lemma actual_F_as_coefficients (TN C : TateParameter K) (p : Kˣ) (N : ℕ)
    (hp : p^2 = T.q) (hTN : (p^N)^2 = TN.q) (hC : C.q = p^N) (u : Kˣ) :
    Algebra.ThetaAutomorphy.F p N u =
      (∑' j : ℤ, oddCoeff T j * (u : K)^j) /
      (∑' j : ℤ, GateAFiniteThetaMonomialFamilies.powerCoeff (oddCoeff TN) N j *
        (u : K)^j) := by
  rw [Algebra.ThetaLibraryBridge.F_eq_library T TN p N hp hTN,
    oddCoeff_value, denominator_value TN C p N hTN hC]

/-- Carrier refinement by k retains the literal denominator and all N copies. -/
lemma oddMultiplier_power_level (p : Kˣ) (N k : ℕ) :
    oddMultiplier (p^N) k ^ N = oddMultiplier p (N*k) := by
  unfold oddMultiplier
  rw [mul_pow]
  simp only [← zpow_natCast, ← zpow_mul, Nat.cast_mul]
  congr 1 <;> congr 1 <;> ring

/-- Same-weight numerator/denominator on pi^(Nk), including source-compatible
q^N (k=2) and doubled q^(2N) (k=4); no map of mismatched lattices is assumed. -/
lemma denominator_weight_level (TN C : TateParameter K) (p : Kˣ) (N k : ℕ)
    (hTN : (p^N)^2 = TN.q) (hC : C.q = p^(N*k)) :
    C.IsWeightFamily (2*(N*k)) (oddMultiplier p (N*k))
      (GateAFiniteThetaMonomialFamilies.powerCoeff (oddCoeff TN) N) := by
  have hC' : C.q = (p^N)^k := by rw [hC, pow_mul]
  have hd := oddCoeff_weight TN C (p^N) hTN k hC'
  have h := power_weight_any C hd N
  have hw : 2*k*N = 2*(N*k) := by ring
  simpa only [hw, oddMultiplier_power_level] using h

lemma denominator_value_level (TN C : TateParameter K) (p : Kˣ) (N k : ℕ)
    (hTN : (p^N)^2 = TN.q) (hC : C.q = p^(N*k)) (u : Kˣ) :
    (∑' j : ℤ, GateAFiniteThetaMonomialFamilies.powerCoeff (oddCoeff TN) N j *
      (u : K)^j) = TN.thetaOdd u ^ N := by
  have hC' : C.q = (p^N)^k := by rw [hC, pow_mul]
  have hd := oddCoeff_weight TN C (p^N) hTN k hC'
  rw [power_value_any C hd, oddCoeff_value]

lemma actual_F_as_coefficients_level (TN C : TateParameter K) (p : Kˣ) (N k : ℕ)
    (hp : p^2 = T.q) (hTN : (p^N)^2 = TN.q) (hC : C.q = p^(N*k)) (u : Kˣ) :
    Algebra.ThetaAutomorphy.F p N u =
      (∑' j : ℤ, oddCoeff T j * (u : K)^j) /
      (∑' j : ℤ, GateAFiniteThetaMonomialFamilies.powerCoeff (oddCoeff TN) N j *
        (u : K)^j) := by
  rw [Algebra.ThetaLibraryBridge.F_eq_library T TN p N hp hTN,
    oddCoeff_value, denominator_value_level TN C p N k hTN hC]

end Iut.SourceFaithful.GateAFiniteThetaOddFamilies
#print axioms Iut.SourceFaithful.GateAFiniteThetaOddFamilies.oddCoeff_weight
#print axioms Iut.SourceFaithful.GateAFiniteThetaOddFamilies.denominator_weight_level
#print axioms Iut.SourceFaithful.GateAFiniteThetaOddFamilies.actual_F_as_coefficients_level
