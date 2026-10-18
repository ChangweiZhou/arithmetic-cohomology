import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 0
namespace ArithCoh.Parshin.ExactNormStress

def realSixth {R : Type*} [CommRing R] (A b : R) : R :=
  A^6+45*A^4*b^2+135*A^2*b^4+27*b^6

def antiSixth {R : Type*} [CommRing R] (A b : R) : R :=
  6*A*b*(A^2+b^2)*(A^2+9*b^2)

/-- Universal norm identity, independent of all search output. -/
theorem norm_sixth {R : Type*} [CommRing R] (A b : R) :
    (realSixth A b)^2-3*(antiSixth A b)^2=(A^2-3*b^2)^6 := by
  unfold realSixth antiSixth
  ring

theorem source_norm {R : Type*} [CommRing R] (A b s : R)
    (hs : 2*s=A*b*(A^2+b^2)*(A^2+9*b^2)) :
    (realSixth A b)^2-432*s^2=(A^2-3*b^2)^6 := by
  have h := norm_sixth A b
  have ha : antiSixth A b=12*s := by
    unfold antiSixth
    calc
      _ = 6*(A*b*(A^2+b^2)*(A^2+9*b^2)) := by ring
      _ = 12*s := by rw [←hs]; ring
  rw [ha] at h
  convert h using 1 <;> ring

/-- The exact source denominator is integral for every integer pair. -/
theorem source_denominator_even (A b : ℤ) :
    (2:ℤ) ∣ A*b*(A^2+b^2)*(A^2+9*b^2) := by
  have hA := Int.emod_nonneg A (by norm_num : (2:ℤ) ≠ 0)
  have hb := Int.emod_nonneg b (by norm_num : (2:ℤ) ≠ 0)
  have ha2 := Int.emod_lt_of_pos A (by norm_num : (0:ℤ)<2)
  have hb2 := Int.emod_lt_of_pos b (by norm_num : (0:ℤ)<2)
  have ha : A%2=0 ∨ A%2=1 := by omega
  have hb' : b%2=0 ∨ b%2=1 := by omega
  rcases ha with ha|ha <;> rcases hb' with hb|hb <;>
    norm_num [Int.dvd_iff_emod_eq_zero, Int.mul_emod, Int.add_emod,
      pow_two, ha, hb]

/-- A factor allocation determines the anti-invariant sixth-power term. -/
theorem allocation_anti {R : Type*} [CommRing R]
    (C0 D0 E0 F0 UC UD UE UF T : R)
    (hT : C0*D0*E0*F0=T)
    (hE : (C0*UC^4)^2+(D0*UD^4)^2=E0*UE^4)
    (hF : (C0*UC^4)^2+9*(D0*UD^4)^2=F0*UF^4) :
    antiSixth (C0*UC^4) (D0*UD^4)=6*T*(UC*UD*UE*UF)^4 := by
  unfold antiSixth
  rw [hE,hF,←hT]
  ring

/-- The fourth-power filter yields the paired norm identity exactly. -/
theorem recovered_norm {R : Type*} [CommRing R]
    (r s U V C D : R)
    (hr : s*V^4=r*U^4-realSixth C D)
    (hi : antiSixth C D=12*s*U^4) :
    (s*V^4-r*U^4)^2-432*s^2*U^8=(C^2-3*D^2)^6 := by
  have h := norm_sixth C D
  rw [hi] at h
  rw [hr]
  convert h using 1 <;> ring

/-- Necessary E-channel divisibility used by the actual finite solver. -/
theorem allocation_requires_E (C0 D0 UC UD UE E0 : ℕ)
    (h : (C0*UC^4)^2+(D0*UD^4)^2=E0*UE^4) :
    UE^4 ∣ (C0*UC^4)^2+(D0*UD^4)^2 := by
  rw [h]
  exact dvd_mul_left _ _

/-- Planning algebra only; this is not a bound on an actual curve's metrics. -/
theorem pressure_equivalence (L H r : ℚ) (hL : 0<L) (hr : 0<r)
    (hd : 0<2*H+L/2) :
    ((25/8*L)/(2*H+L/2) ≤ r ↔ (25/(16*r)-1/4)*L ≤ H) := by
  rw [div_le_iff₀ hd]
  have hpos : (0:ℚ)<16*r := by positivity
  constructor
  · intro h
    apply (le_of_mul_le_mul_left ?_ hpos)
    field_simp
    nlinarith
  · intro h
    have hh := mul_le_mul_of_nonneg_left h (le_of_lt hpos)
    field_simp at hh
    nlinarith

/-- Exact campaign totals; no admission follows from an allocation count. -/
theorem execution_totals :
    128+128+128=384 ∧ 516352+524288+524288=1564928 ∧
    5+1+0=6 ∧ 123+127+128=378 ∧ 6+378=384 := by decide

end ArithCoh.Parshin.ExactNormStress
#print axioms ArithCoh.Parshin.ExactNormStress.norm_sixth
#print axioms ArithCoh.Parshin.ExactNormStress.source_norm
#print axioms ArithCoh.Parshin.ExactNormStress.source_denominator_even
#print axioms ArithCoh.Parshin.ExactNormStress.allocation_anti
#print axioms ArithCoh.Parshin.ExactNormStress.recovered_norm
#print axioms ArithCoh.Parshin.ExactNormStress.allocation_requires_E
#print axioms ArithCoh.Parshin.ExactNormStress.pressure_equivalence
#print axioms ArithCoh.Parshin.ExactNormStress.execution_totals
