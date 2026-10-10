import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
set_option autoImplicit false
namespace ArithCoh.Parshin.PicardReducedBoundary

def F (t : ℤ) : ℤ := 256*t^3-27

lemma lift_factor (a q b j : ℤ) (h : F a=q*b) :
    F (a+j*q)=q*(b+768*a^2*j+768*a*j^2*q+256*j^3*q^2) := by
  unfold F at *
  linear_combination h

lemma lift_mod_five (a q b j : ℤ) (ha : a%5=3) (hq : q%5=0) :
    (b+768*a^2*j+768*a*j^2*q+256*j^3*q^2)%5=(b+2*j)%5 := by
  have ha' : (a : ZMod 5)=3 := (ZMod.intCast_eq_intCast_iff' a 3 5).mpr (by simpa using ha)
  have hq' : (q : ZMod 5)=0 := (ZMod.intCast_eq_intCast_iff' q 0 5).mpr (by simpa using hq)
  apply (ZMod.intCast_eq_intCast_iff' _ _ 5).mp
  push_cast
  rw [ha',hq']
  norm_num
  exact congrArg (fun c : ZMod 5 => c*(j : ZMod 5)) (show (6912 : ZMod 5)=2 from by decide)

/-- A genuine induction lifting roots modulo all powers, without a supplied
Hensel tower or computational certificate. -/
theorem roots_all_powers (n : ℕ) (hn : 0<n) :
    ∃ a : ℤ, 0≤a ∧ a<(5:ℤ)^n ∧ a%5=3 ∧ (5:ℤ)^n ∣ F a := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  induction m with
  | zero => exact ⟨3,by norm_num,by norm_num,by norm_num,by norm_num [F]⟩
  | succ m ih =>
    obtain ⟨a,ha,hab,ha5,b,hb⟩ := ih (by omega)
    let q : ℤ := 5^(m+1)
    change a<q at hab
    let j : ℤ := (-3*b)%5
    have hqpos : 0<q := by dsimp [q]; positivity
    have hq5 : q%5=0 := by simp [q,pow_succ,Int.mul_emod]
    have hj : 0≤j ∧ j<5 := ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩
    have hz : (b+2*j)%5=0 := by
      dsimp [j]
      omega
    have hf := lift_factor a q b j hb
    have hd : 5 ∣ b+768*a^2*j+768*a*j^2*q+256*j^3*q^2 := by
      apply Int.dvd_of_emod_eq_zero
      rw [lift_mod_five a q b j ha5 hq5,hz]
    obtain ⟨c,hc⟩ := hd
    refine ⟨a+j*q,?_,?_,?_,?_⟩
    · exact add_nonneg ha (mul_nonneg hj.1 hqpos.le)
    · rw [pow_succ]
      change a+j*q<q*5
      nlinarith
    · simp [Int.add_emod,Int.mul_emod,ha5,hq5]
    · refine ⟨c,?_⟩
      rw [hf,hc,pow_succ]
      dsimp [q]
      ring

/-- Among four positive digits, a mod-three exclusion and one exceptional
mod-five lift cannot exhaust the candidates. -/
lemma choose_digit (a q b : ℤ) (hq : q%3≠0) :
    ∃ j : ℤ, 1≤j ∧ j≤4 ∧ (a+j*q)%3≠0 ∧ (b+2*j)%5≠0 := by
  have ha3 : 0≤a%3 ∧ a%3<3 := ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩
  have hq3 : 0≤q%3 ∧ q%3<3 := ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩
  have hb5 : 0≤b%5 ∧ b%5<5 := ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩
  have hc : ((a+q)%3≠0 ∧ (b+2)%5≠0) ∨
      ((a+2*q)%3≠0 ∧ (b+4)%5≠0) ∨
      ((a+3*q)%3≠0 ∧ (b+6)%5≠0) ∨
      ((a+4*q)%3≠0 ∧ (b+8)%5≠0) := by
    omega
  rcases hc with h|h|h|h
  · exact ⟨1,by omega,by omega,by simpa using h.1,by simpa using h.2⟩
  · exact ⟨2,by omega,by omega,h.1,by simpa using h.2⟩
  · exact ⟨3,by omega,by omega,h.1,by simpa using h.2⟩
  · exact ⟨4,by omega,by omega,h.1,by simpa using h.2⟩

/-- Exact contact of every positive order; divisibility/nondivisibility encodes
v_5(F(t))=n without importing a valuation normalization. -/
theorem exact_contact_tower (n : ℕ) (hn : 0<n) :
    ∃ t : ℤ, (5:ℤ)^n≤t ∧ t<(5:ℤ)^(n+1) ∧ ¬3∣t ∧
      (5:ℤ)^n∣F t ∧ ¬(5:ℤ)^(n+1)∣F t := by
  obtain ⟨a,ha,hab,ha5,b,hb⟩ := roots_all_powers n hn
  let q : ℤ := 5^n
  change a<q at hab
  have hqpos : 0<q := by dsimp [q]; positivity
  have hq5 : q%5=0 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    simp [q,pow_succ,Int.mul_emod]
  have hq3 : q%3≠0 := by
    intro hz
    have h : (3:ℤ)∣q := Int.dvd_of_emod_eq_zero hz
    have hp : Prime (3:ℤ) := by norm_num
    have : (3:ℤ)∣5 := hp.dvd_of_dvd_pow h
    norm_num at this
  obtain ⟨j,hj,hjb,hj3,hj5⟩ := choose_digit a q b hq3
  let c := b+768*a^2*j+768*a*j^2*q+256*j^3*q^2
  have hf : F (a+j*q)=q*c := lift_factor a q b j hb
  refine ⟨a+j*q,?_,?_,?_,⟨c,hf⟩,?_⟩
  · nlinarith
  · rw [pow_succ]; change a+j*q<q*5; nlinarith
  · intro h; exact hj3 (Int.emod_eq_zero_of_dvd h)
  · intro h
    rw [hf,pow_succ] at h
    have hd : 5∣c := (mul_dvd_mul_iff_left (ne_of_gt hqpos)).mp h
    have hz := Int.emod_eq_zero_of_dvd hd
    change (b+768*a^2*j+768*a*j^2*q+256*j^3*q^2)%5=0 at hz
    rw [lift_mod_five a q b j ha5 hq5] at hz
    exact hj5 hz
end ArithCoh.Parshin.PicardReducedBoundary
