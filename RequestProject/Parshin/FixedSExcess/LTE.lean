import RequestProject.Parshin.FixedSExcess.Separation

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.FixedSExcess

lemma five_pow_ge (N : ℕ) (hN : N ≠ 0) : 5≤5^N := by
  cases N with
  | zero => contradiction
  | succ n =>
    have h : 0<5^n := pow_pos (by decide) n
    rw [pow_succ]
    omega

/-- Uniform two-adic LTE, including odd exponents. -/
theorem two_lte (N : ℕ) (hN : N ≠ 0) :
    padicValNat 2 (5^N-1)=2+padicValNat 2 N := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h := Int.two_pow_sub_pow' (x:=5) (y:=1) N (by norm_num) (by norm_num)
  have hc : ((5^N-1:ℕ):ℤ)=(5:ℤ)^N-1 := by
    rw [Int.natCast_sub (by have := five_pow_ge N hN; omega)]
    simp
  have hc4 : (5:ℤ)-1=(4:ℕ) := by norm_num
  rw [one_pow,←hc,hc4] at h
  norm_cast at h
  rw [←padicValNat_eq_emultiplicity (by have := five_pow_ge N hN; omega),
    ←padicValNat_eq_emultiplicity (by decide : (4:ℕ)≠0),
    ←padicValNat_eq_emultiplicity hN] at h
  have hv : padicValNat 2 4=2 := by
    have hlow : 2≤padicValNat 2 4 := (padicValNat_dvd_iff_le (by decide : (4:ℕ)≠0)).mp (by norm_num)
    have hhigh : ¬3≤padicValNat 2 4 := by
      rw [←padicValNat_dvd_iff_le (by decide : (4:ℕ)≠0)]
      norm_num
    omega
  rw [hv,←Nat.cast_add] at h
  exact_mod_cast h

/-- Three-adic LTE with its actual parity split. -/
theorem three_lte (N : ℕ) (hN : N ≠ 0) :
    padicValNat 3 (5^N-1)=if Even N then 1+padicValNat 3 N else 0 := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  by_cases he : Even N
  · rw [if_pos he]
    obtain ⟨k,hk⟩ := he
    have hk0 : k ≠ 0 := by intro hz; simp [hz] at hk; omega
    have hn : N=2*k := by omega
    rw [hn,pow_mul]
    have hv := padicValNat.pow_sub_pow (p:=3) (x:=25) (y:=1)
      (by decide : Odd 3) (by decide) (by norm_num) (by norm_num) hk0
    have h24 : padicValNat 3 24=1 := by
      have hlow : 1≤padicValNat 3 24 := (padicValNat_dvd_iff_le (by decide : (24:ℕ)≠0)).mp (by norm_num)
      have hhigh : ¬2≤padicValNat 3 24 := by
        rw [←padicValNat_dvd_iff_le (by decide : (24:ℕ)≠0)]
        norm_num
      omega
    have h2 : padicValNat 3 2=0 := padicValNat.eq_zero_of_not_dvd (by decide)
    norm_num only [one_pow] at hv
    rw [show (5:ℕ)^2=25 by norm_num,hv,h24]
    rw [padicValNat.mul (by decide : (2:ℕ)≠0) hk0,h2,zero_add]
  · rw [if_neg he]
    have ho : Odd N := (Nat.not_even_iff_odd).mp he
    obtain ⟨k,hk⟩ := ho
    have hn : N=2*k+1 := by omega
    have hm : 5^N%3=2 := by
      rw [hn,pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod]
      norm_num
    apply padicValNat.eq_zero_of_not_dvd
    intro hd
    have hz := Nat.mod_eq_zero_of_dvd hd
    have hx := five_pow_ge N hN
    omega

end ArithCoh.Parshin.FixedSExcess
