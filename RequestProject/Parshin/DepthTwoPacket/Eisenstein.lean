import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.DepthTwoPacket.CM

def norm (a b : ℤ) : ℤ := a^2-a*b+b^2

theorem norm_nonneg (a b : ℤ) : 0 ≤ norm a b := by
  unfold norm
  nlinarith [sq_nonneg (a-b),sq_nonneg a,sq_nonneg b]

theorem norm_zero_iff (a b : ℤ) : norm a b=0 ↔ a=0 ∧ b=0 := by
  unfold norm
  constructor
  · intro h; constructor <;> nlinarith [sq_nonneg (a-b),sq_nonneg a,sq_nonneg b]
  · rintro ⟨rfl,rfl⟩; norm_num

theorem norm_pos (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) : 0<norm a b := by
  have hn := norm_nonneg a b
  have hz := norm_zero_iff a b
  omega

theorem norm_mod_two (a b : ℤ) : norm a b % 2=0 ↔ a%2=0 ∧ b%2=0 := by
  have ha : a%2=0 ∨ a%2=1 := by omega
  have hb : b%2=0 ∨ b%2=1 := by omega
  rcases ha with ha|ha <;> rcases hb with hb|hb <;>
    simp [norm,Int.add_emod,Int.sub_emod,Int.mul_emod,pow_two,ha,hb]

theorem norm_even_coordinates (a b : ℤ) (ha : a%2=0) (hb : b%2=0) :
    norm a b % 4=0 := by
  obtain ⟨a,rfl⟩ := (Int.dvd_iff_emod_eq_zero.mpr ha : (2:ℤ) ∣ a)
  obtain ⟨b,rfl⟩ := (Int.dvd_iff_emod_eq_zero.mpr hb : (2:ℤ) ∣ b)
  have he : norm (2*a) (2*b)=4*norm a b := by unfold norm; ring
  rw [he]
  omega

def primitiveAtTwo (a b c d : ℤ) : Prop :=
  ¬ (a%2=0 ∧ b%2=0 ∧ c%2=0 ∧ d%2=0)
def degree (a b c d : ℤ) : ℤ := 2*norm a b+norm c d

theorem mixed_degree (a b c d : ℤ) (hp : primitiveAtTwo a b c d)
    (ha : a ≠ 0 ∨ b ≠ 0) (hb : c ≠ 0 ∨ d ≠ 0) :
    (degree a b c d % 2=1 ∧ 3 ≤ degree a b c d) ∨
    (degree a b c d % 4=2 ∧ 6 ≤ degree a b c d) := by
  have hna := norm_pos a b ha
  have hnb := norm_pos c d hb
  by_cases hbe : c%2=0 ∧ d%2=0
  · have hane : ¬ (a%2=0 ∧ b%2=0) := by unfold primitiveAtTwo at hp; tauto
    have hm := norm_mod_two a b
    have hmc := norm_even_coordinates c d hbe.1 hbe.2
    unfold degree
    omega
  · have hm := norm_mod_two c d
    unfold degree
    omega

/-- An integer >=3 which is odd, or >=6 and congruent to two mod four,
cannot be a power of two. Only primitivity at two is needed. -/
theorem mixed_not_power_two (a b c d : ℤ) (hp : primitiveAtTwo a b c d)
    (ha : a ≠ 0 ∨ b ≠ 0) (hb : c ≠ 0 ∨ d ≠ 0) (n : ℕ) :
    degree a b c d ≠ 2^n := by
  have hh := mixed_degree a b c d hp ha hb
  intro he
  rcases n with _|n
  · norm_num at he; omega
  rcases n with _|n
  · norm_num at he; omega
  have h4 : (2:ℤ)^(n+1+1)%4=0 := by rw [show n+1+1=n+2 by omega,pow_add]; omega
  omega

/-- The polarization equation and a 2-power kernel intersection cannot
produce degree one in a mixed CM direction. -/
theorem mixed_not_principal (a b c d : ℤ) (hp : primitiveAtTwo a b c d)
    (ha : a ≠ 0 ∨ b ≠ 0) (hb : c ≠ 0 ∨ d ≠ 0) (n : ℕ) :
    4*degree a b c d ≠ 2^n := by
  have hh := mixed_degree a b c d hp ha hb
  intro he
  rcases n with _|n
  · norm_num at he; omega
  rcases n with _|n
  · norm_num at he; omega
  have he' : degree a b c d=2^n := by
    rw [show n+1+1=n+2 by omega,pow_add] at he
    norm_num at he
    nlinarith
  exact mixed_not_power_two a b c d hp ha hb n he'
end ArithCoh.Parshin.DepthTwoPacket.CM
