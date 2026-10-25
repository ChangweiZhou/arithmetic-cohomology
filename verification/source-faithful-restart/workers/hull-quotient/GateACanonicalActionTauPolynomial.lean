import GateACanonicalActionConstants
import ActualQuadraticThetaDivisor

/-! SOURCE-ONLY DRAFT. The original quadratic-divisor polynomial under
actual semilinear node scaling. Its multiplier is derived, not supplied
as a tau-line action. Global line/source-action comparison remains open. -/
noncomputable section
namespace Iut.SourceFaithful.GateACanonicalActionTauPolynomial
open MvPolynomial
variable {R S : Type*} [CommRing R] [CommRing S]

/-- Literal universal form of the ORIGINAL regular local tau equation. -/
def tauPolynomial (q : R) (i : ℤ) : MvPolynomial (Fin 2) R :=
  if 0 ≤ i then C (q ^ (i^2).toNat) * X 1 ^ (2*i+1).toNat
  else C (q ^ ((i+1)^2).toNat) * X 0 ^ (-(2*i+1)).toNat

/-- Actual scalar-times-coordinate polynomial substitution. -/
def substitution (φ : R →+* S) (ζ : Sˣ) (i : ℤ) :
    MvPolynomial (Fin 2) R →+* MvPolynomial (Fin 2) S :=
  eval₂Hom (C.comp φ)
    ![C ((ζ ^ i : Sˣ) : S) * X 0, C ((ζ ^ (1-i) : Sˣ) : S) * X 1]

theorem unit_natpow (ζ : Sˣ) (n : ℕ) :
    (ζ : S)^n = ((ζ^(n : ℤ) : Sˣ) : S) := by
  simp only [zpow_natCast, Units.val_pow_eq_pow_val]

theorem unit_zpow_natpow (ζ : Sˣ) (a : ℤ) (n : ℕ) :
    ((ζ^a : Sˣ) : S)^n = ((ζ^(a*(n : ℤ)) : Sˣ) : S) := by
  rw [zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]

theorem unit_powers (ζ : Sˣ) (a : ℤ) (m n : ℕ) :
    (ζ : S)^m * ((ζ^a : Sˣ) : S)^n = ((ζ^((m : ℤ)+a*(n : ℤ)) : Sˣ) : S) := by
  rw [unit_natpow, unit_zpow_natpow, ← Units.val_mul, ← zpow_add]

/-- Exact monomial computation in the actual polynomial ring. -/
theorem scaled_monomial (ζ : Sˣ) (q : S) (a : ℤ) (m n : ℕ) (j : Fin 2) :
    C (((ζ : S)*q)^m) * (C ((ζ^a : Sˣ) : S) * X j)^n =
      C ((ζ^((m : ℤ)+a*(n : ℤ)) : Sˣ) : S) * (C (q^m) * X j^n) := by
  have hc : (C (((ζ : S)*q)^m) : MvPolynomial (Fin 2) S) = C ((ζ : S)^m) * C (q^m) := by rw [mul_pow, map_mul]
  have hx : (C ((ζ^a : Sˣ) : S) * X j)^n = C (((ζ^a : Sˣ) : S)^n) * X j^n := by
    rw [mul_pow, ← map_pow]
  rw [hc, hx]
  calc
    _ = (C ((ζ : S)^m) * C (((ζ^a : Sˣ) : S)^n)) * (C (q^m) * X j^n) := by ring
    _ = C ((ζ : S)^m * ((ζ^a : Sˣ) : S)^n) * (C (q^m) * X j^n) := by rw [map_mul]
    _ = _ := by rw [unit_powers]

/-- BOTH original branches acquire the same forced exponent 1+i-i². -/
theorem tau_scaling (φ : R →+* S) (ζ : Sˣ) (qR : R) (qS : S)
    (hq : φ qR = (ζ : S) * qS) (i : ℤ) :
    substitution φ ζ i (tauPolynomial qR i) =
      C ((ζ^(1+i-i^2) : Sˣ) : S) * tauPolynomial qS i := by
  by_cases hi : 0 ≤ i
  · have hn : 0 ≤ 2*i+1 := by omega
    have he : ((i^2).toNat : ℤ) + (1-i)*((2*i+1).toNat : ℤ) = 1+i-i^2 := by
      rw [Int.toNat_of_nonneg (sq_nonneg i), Int.toNat_of_nonneg hn]
      ring
    have h := scaled_monomial ζ qS (1-i) (i^2).toNat (2*i+1).toNat (1 : Fin 2)
    rw [he] at h
    simpa [tauPolynomial, hi, substitution, hq] using h
  · have hn : 0 ≤ -(2*i+1) := by omega
    have he : (((i+1)^2).toNat : ℤ) + i*((-(2*i+1)).toNat : ℤ) = 1+i-i^2 := by
      rw [Int.toNat_of_nonneg (sq_nonneg (i+1)), Int.toNat_of_nonneg hn]
      ring
    have h := scaled_monomial ζ qS i ((i+1)^2).toNat (-(2*i+1)).toNat (0 : Fin 2)
    rw [he] at h
    simpa [tauPolynomial, hi, substitution, hq] using h

/-- The uniquely forced local line multiplier cancels the actual section factor.
This is a polynomial equality, not a global line/action construction. -/
theorem tau_preserving_multiplier (φ : R →+* S) (ζ : Sˣ) (qR : R) (qS : S)
    (hq : φ qR = (ζ : S) * qS) (i : ℤ) :
    C ((ζ^(i^2-i-1) : Sˣ) : S) * substitution φ ζ i (tauPolynomial qR i) =
      tauPolynomial qS i := by
  rw [tau_scaling φ ζ qR qS hq i, ← mul_assoc, ← map_mul,
    ← Units.val_mul, ← zpow_add]
  have he : (i^2-i-1)+(1+i-i^2) = 0 := by ring
  rw [he]
  simp

/-- Adjacent forced line multipliers agree with the actual quadratic transition.
The exponent remains 2*i, rather than discarding the doubled-line factor. -/
theorem adjacent_multiplier (ζ : Sˣ) (i : ℤ) :
    ζ^((i+1)^2-(i+1)-1) = ζ^(2*i) * ζ^(i^2-i-1) := by
  rw [← zpow_add]
  congr 1
  ring

universe u
/-- The polynomial just used is literally the ORIGINAL marked tau equation. -/
theorem tauPolynomial_original (D : Iut.InitialThetaData.{u})
    (w : NumberField.FinitePlace D.Kt) (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w) (i : ℤ) :
    tauPolynomial (ActualNativeTateBase.parameter D w htwo hw) i =
      ActualQuadraticThetaDivisor.localEquation D w htwo hw i := rfl

end Iut.SourceFaithful.GateACanonicalActionTauPolynomial
#print axioms Iut.SourceFaithful.GateACanonicalActionTauPolynomial.tau_scaling
#print axioms Iut.SourceFaithful.GateACanonicalActionTauPolynomial.tauPolynomial_original
#print axioms Iut.SourceFaithful.GateACanonicalActionTauPolynomial.tau_preserving_multiplier
#print axioms Iut.SourceFaithful.GateACanonicalActionTauPolynomial.adjacent_multiplier
