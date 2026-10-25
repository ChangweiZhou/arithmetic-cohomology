import GateAFiniteThetaWeightTwo

/-!
# Actual coefficient families of the coordinate monomials

Constructs the Laurent families X^i*Y^e*theta(-u)^(2*i+3*e+m) by
convolution of the pinned coordinate-theta families. No rationality or
coordinate-span hypothesis is introduced. In a weight-k basis one takes e=0
or e=1 and m=k-2*i-3*e. Divisor matching for the particular F_N remains separate.
-/
noncomputable section
namespace Iut.SourceFaithful.GateAFiniteThetaMonomialFamilies
open TateCurvesTheta
variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
variable (T : TateParameter K)

abbrev multiplier : Kˣ := (T.q * (-1))⁻¹
def conv (c d : ℤ → K) : ℤ → K := fun n => ∑' j : ℤ, c (n-j) * d j
def oneCoeff : ℤ → K := fun n => if n = 0 then 1 else 0
def powerCoeff (c : ℤ → K) : ℕ → ℤ → K
  | 0 => oneCoeff
  | n+1 => conv (powerCoeff c n) c

theorem one_weight : T.IsWeightFamily 0 1 (oneCoeff (K := K)) := by
  constructor
  · intro u
    have he : (fun n : ℤ => oneCoeff (K := K) n * (u : K)^n) =
        (fun n : ℤ => if n = 0 then (1 : K) else 0) := by
      funext n
      by_cases hn : n = 0 <;> simp [oneCoeff, hn]
    rw [he]
    exact (hasSum_ite_eq (0 : ℤ) (1 : K)).summable
  · intro n
    by_cases hn : n = 0 <;> simp [oneCoeff, hn]

theorem one_value (u : Kˣ) :
    (∑' n : ℤ, oneCoeff (K := K) n * (u : K) ^ n) = 1 := by simp [oneCoeff, ite_mul]

theorem power_weight {d : ℕ} {c : ℤ → K}
    (hc : T.IsWeightFamily d (multiplier T ^ d) c) (n : ℕ) :
    T.IsWeightFamily (d*n) (multiplier T ^ (d*n)) (powerCoeff c n) := by
  induction n with
  | zero => simpa [powerCoeff] using one_weight T
  | succ n ih =>
    have h := ih.conv hc
    change T.IsWeightFamily (d*(n+1)) (multiplier T ^ (d*(n+1)))
      (fun j => ∑' m : ℤ, powerCoeff c n (j-m) * c m)
    simpa only [Nat.mul_succ, pow_add] using h

theorem power_value {d : ℕ} {c : ℤ → K}
    (hc : T.IsWeightFamily d (multiplier T ^ d) c) (n : ℕ) (u : Kˣ) :
    (∑' j : ℤ, powerCoeff c n j * (u : K) ^ j) =
      (∑' j : ℤ, c j * (u : K) ^ j) ^ n := by
  induction n with
  | zero => simp [powerCoeff, one_value]
  | succ n ih =>
    have h := ((power_weight T hc n).conv_hasSum hc u).tsum_eq
    change (∑' j : ℤ, powerCoeff c (n+1) j * (u : K) ^ j) = _ at h
    rw [h, ih, pow_succ]

def monomialCoeff (i e m : ℕ) : ℤ → K :=
  conv (powerCoeff T.XThetaSqCoeff i)
    (conv (powerCoeff T.YThetaCubeCoeff e) (powerCoeff (T.thetaBlock (-1)) m))

/-- Every padded coordinate monomial is an actual normalized weight family. -/
theorem monomial_weight (i e m : ℕ) :
    T.IsWeightFamily (2*i+3*e+m) (multiplier T ^ (2*i+3*e+m))
      (monomialCoeff T i e m) := by
  have hx := power_weight T T.isWeightFamily_XThetaSq i
  have hy := power_weight T T.isWeightFamily_YThetaCube e
  have ht0 : T.IsWeightFamily 1 (multiplier T ^ 1) (T.thetaBlock (-1)) := by
    simpa only [pow_one] using T.isWeightFamily_thetaBlock (-1)
  have ht := power_weight T ht0 m
  have h := hx.conv (hy.conv ht)
  change T.IsWeightFamily (2*i+3*e+m) (multiplier T ^ (2*i+3*e+m))
    (fun j => ∑' r : ℤ, powerCoeff T.XThetaSqCoeff i (j-r) *
      ∑' s : ℤ, powerCoeff T.YThetaCubeCoeff e (r-s) *
        powerCoeff (T.thetaBlock (-1)) m s)
  simpa only [one_mul, pow_add, add_assoc, mul_assoc] using h

/-- Its literal value is the required polynomial in X,Y times the theta denominator. -/
theorem monomial_value (i e m : ℕ) (u : Kˣ)
    (hu : ∀ n : ℤ, (T.q : K) ^ n * (u : K) ≠ 1) :
    (∑' j : ℤ, monomialCoeff T i e m j * (u : K) ^ j) =
      T.X u ^ i * T.Y u ^ e * T.theta (-u) ^ (2*i+3*e+m) := by
  have ht0 : T.IsWeightFamily 1 (multiplier T ^ 1) (T.thetaBlock (-1)) := by
    simpa only [pow_one] using T.isWeightFamily_thetaBlock (-1)
  have hx := power_weight T T.isWeightFamily_XThetaSq i
  have hy := power_weight T T.isWeightFamily_YThetaCube e
  have ht := power_weight T ht0 m
  have houter := (hx.conv_hasSum (hy.conv ht) u).tsum_eq
  have hinner := (hy.conv_hasSum ht u).tsum_eq
  change (∑' j : ℤ, monomialCoeff T i e m j * (u : K) ^ j) = _ at houter
  rw [houter, hinner, power_value T T.isWeightFamily_XThetaSq,
    power_value T T.isWeightFamily_YThetaCube, power_value T ht0,
    (T.hasSum_XThetaSqCoeff hu).tsum_eq, (T.hasSum_YThetaCubeCoeff hu).tsum_eq,
    T.tsum_thetaBlock, neg_one_mul]
  simp only [mul_pow, ← pow_mul, pow_add]
  ring

end Iut.SourceFaithful.GateAFiniteThetaMonomialFamilies
#print axioms Iut.SourceFaithful.GateAFiniteThetaMonomialFamilies.monomial_weight
#print axioms Iut.SourceFaithful.GateAFiniteThetaMonomialFamilies.monomial_value
