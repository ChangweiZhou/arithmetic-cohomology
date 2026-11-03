import RequestProject.Parshin.IterationThirtyThree.PoleValuation
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationThirtyThree
variable {R : Type*} [CommRing R]
def quotientNumerator (t : R) :=
  (parameterN t+parameterB t*factorH (parameterN t))^2+12*(factorH (parameterN t))^2

theorem factor_unit_certificates (t : R) :
    (squareU t)^2-(t-2)*factorH (parameterN t)=1 ∧
    (squareV t)^2-(t+2)*factorH (parameterN t)=1 ∧
    (squareV t)^2-(squareU t)^2=4*factorH (parameterN t) ∧
    quotientNumerator t=(squareU t)^2*(squareV t)^2+16*(factorH (parameterN t))^2 := by
  simp only [quotientNumerator,squareU,squareV,factorH,parameterN,parameterB]
  repeat' constructor
  all_goals ring

theorem prime_not_dvd_small (p : ℕ) [hp : Fact p.Prime] (h : 7≤p) :
    ¬(p:ℤ)∣4 ∧ ¬(p:ℤ)∣16 := by
  have hn : ¬p∣2 := by intro hd;have := Nat.le_of_dvd (by decide : 0<2) hd;omega
  constructor
  · intro hd
    have hd' : p∣2^2 := by norm_num;exact_mod_cast hd
    exact hn (hp.out.dvd_of_dvd_pow hd')
  · intro hd
    have hd' : p∣2^4 := by norm_num;exact_mod_cast hd
    exact hn (hp.out.dvd_of_dvd_pow hd')

/-- The local units are derived from actual integer identities. -/
theorem prime_units_U (p : ℕ) [hp : Fact p.Prime] (hp7 : 7≤p) (t : ℤ)
    (hu : (p:ℤ)∣squareU t) :
    ¬(p:ℤ)∣factorH (parameterN t) ∧ ¬(p:ℤ)∣squareV t ∧
    ¬(p:ℤ)∣quotientNumerator t := by
  have hpi : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hu2 : (p:ℤ)∣(squareU t)^2 := dvd_pow hu (by decide)
  have hH : ¬(p:ℤ)∣factorH (parameterN t) := by
    intro hh
    have hd := dvd_sub hu2 (hh.mul_left (t-2))
    rw [(factor_unit_certificates t).1] at hd
    have hd' : p∣1 := by exact_mod_cast hd
    have := Nat.dvd_one.mp hd'
    omega
  have hV : ¬(p:ℤ)∣squareV t := by
    intro hv
    have hd := dvd_sub (dvd_pow hv (by decide : 2≠0)) hu2
    rw [(factor_unit_certificates t).2.2.1] at hd
    exact hH ((hpi.dvd_mul.mp hd).resolve_left (prime_not_dvd_small p hp7).1)
  refine ⟨hH,hV,?_⟩
  intro hn
  rw [(factor_unit_certificates t).2.2.2] at hn
  have hd : (p:ℤ)∣16*(factorH (parameterN t))^2 :=
    by convert dvd_sub hn (hu2.mul_right ((squareV t)^2)) using 1 <;> ring
  have hd2 := (hpi.dvd_mul.mp hd).resolve_left (prime_not_dvd_small p hp7).2
  exact hH (hpi.dvd_of_dvd_pow hd2)

theorem prime_units_V (p : ℕ) [hp : Fact p.Prime] (hp7 : 7≤p) (t : ℤ)
    (hv : (p:ℤ)∣squareV t) :
    ¬(p:ℤ)∣factorH (parameterN t) ∧ ¬(p:ℤ)∣squareU t ∧
    ¬(p:ℤ)∣quotientNumerator t := by
  have hpi : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hv2 : (p:ℤ)∣(squareV t)^2 := dvd_pow hv (by decide)
  have hH : ¬(p:ℤ)∣factorH (parameterN t) := by
    intro hh
    have hd := dvd_sub hv2 (hh.mul_left (t+2))
    rw [(factor_unit_certificates t).2.1] at hd
    have hd' : p∣1 := by exact_mod_cast hd
    have := Nat.dvd_one.mp hd'
    omega
  have hU : ¬(p:ℤ)∣squareU t := by
    intro hu
    exact (prime_units_U p hp7 t hu).2.1 hv
  refine ⟨hH,hU,?_⟩
  intro hn
  rw [(factor_unit_certificates t).2.2.2] at hn
  have hd : (p:ℤ)∣16*(factorH (parameterN t))^2 :=
    by convert dvd_sub hn (hv2.mul_left ((squareU t)^2)) using 1 <;> ring
  have hd2 := (hpi.dvd_mul.mp hd).resolve_left (prime_not_dvd_small p hp7).2
  exact hH (hpi.dvd_of_dvd_pow hd2)

theorem rational_numerator (t : ℚ) (hh : factorH (parameterN t)≠0) :
    (specializedC t)^2+12=quotientNumerator t/(factorH (parameterN t))^2 := by
  unfold specializedC quotientParameter quotientNumerator
  change (parameterB t+parameterN t/factorH (parameterN t))^2+12=_
  field_simp
  ring

theorem integer_unit_data (p : ℕ) [Fact p.Prime] (t : ℤ)
    (hH : ¬(p:ℤ)∣factorH (parameterN t))
    (hN : ¬(p:ℤ)∣quotientNumerator t) :
    factorH (parameterN (t:ℚ))≠0 ∧ (specializedC (t:ℚ))^2+12≠0 ∧
    padicValRat p (factorH (parameterN (t:ℚ)))=0 ∧
    padicValRat p ((specializedC (t:ℚ))^2+12)=0 := by
  have hHi : factorH (parameterN t)≠0 := by intro hz;exact hH (hz ▸ dvd_zero _)
  have hNi : quotientNumerator t≠0 := by intro hz;exact hN (hz ▸ dvd_zero _)
  have hHq : factorH (parameterN (t:ℚ))≠0 := by
    have hc : ((factorH (parameterN t):ℤ):ℚ)≠0 := Int.cast_ne_zero.mpr hHi
    simpa [factorH,parameterN] using hc
  have hNq : quotientNumerator (t:ℚ)≠0 := by
    have hc : ((quotientNumerator t:ℤ):ℚ)≠0 := Int.cast_ne_zero.mpr hNi
    simpa [quotientNumerator,factorH,parameterN,parameterB] using hc
  have vH : padicValRat p (factorH (parameterN (t:ℚ)))=0 := by
    have hv : padicValRat p ((factorH (parameterN t):ℤ):ℚ)=0 := by
      rw [padicValRat.of_int];exact_mod_cast (padicValInt.eq_zero_of_not_dvd hH)
    simpa [factorH,parameterN] using hv
  have vN : padicValRat p (quotientNumerator (t:ℚ))=0 := by
    have hv : padicValRat p ((quotientNumerator t:ℤ):ℚ)=0 := by
      rw [padicValRat.of_int];exact_mod_cast (padicValInt.eq_zero_of_not_dvd hN)
    simpa [quotientNumerator,factorH,parameterN,parameterB] using hv
  refine ⟨hHq,?_,vH,?_⟩
  · rw [rational_numerator _ hHq]
    exact div_ne_zero hNq (pow_ne_zero _ hHq)
  · rw [rational_numerator _ hHq,padicValRat.div hNq (pow_ne_zero _ hHq),
      padicValRat.pow hHq,vH,vN]
    norm_num

theorem integer_square_roots_nonzero {t : ℤ} (ht : 2≤t) :
    squareU (t:ℚ)≠0 ∧ squareV (t:ℚ)≠0 := by
  have hq : (2:ℚ)≤(t:ℚ) := by exact_mod_cast ht
  constructor
  · unfold squareU;nlinarith
  · unfold squareV;nlinarith

/-- Isolated pole with the unit conditions proved, not supplied. -/
theorem integer_pole_U (p : ℕ) [Fact p.Prime] (hp : 7≤p)
    {t : ℤ} (ht : 2≤t) (hu : (p:ℤ)∣squareU t) :
    padicValRat p (16*((specializedC (t:ℚ))^2+12)^3/((specializedC (t:ℚ))^2-4)^2)=
      -4*padicValRat p ((squareU t:ℤ):ℚ) := by
  have hd := prime_units_U p hp t hu
  have hn := integer_unit_data p t hd.1 hd.2.2
  have hv : padicValRat p (squareV (t:ℚ))=0 := by
    have he : padicValRat p ((squareV t:ℤ):ℚ)=0 := by
      rw [padicValRat.of_int];exact_mod_cast (padicValInt.eq_zero_of_not_dvd hd.2.1)
    simpa [squareV] using he
  have hUV := integer_square_roots_nonzero ht
  have he := pole_at_U p hp (t:ℚ) hn.1 hUV.1 hUV.2 hn.2.1 hn.2.2.1 hv hn.2.2.2
  simpa [squareU] using he

theorem integer_pole_V (p : ℕ) [Fact p.Prime] (hp : 7≤p)
    {t : ℤ} (ht : 2≤t) (hv : (p:ℤ)∣squareV t) :
    padicValRat p (16*((specializedC (t:ℚ))^2+12)^3/((specializedC (t:ℚ))^2-4)^2)=
      -4*padicValRat p ((squareV t:ℤ):ℚ) := by
  have hd := prime_units_V p hp t hv
  have hn := integer_unit_data p t hd.1 hd.2.2
  have hu : padicValRat p (squareU (t:ℚ))=0 := by
    have he : padicValRat p ((squareU t:ℤ):ℚ)=0 := by
      rw [padicValRat.of_int];exact_mod_cast (padicValInt.eq_zero_of_not_dvd hd.2.1)
    simpa [squareU] using he
  have hUV := integer_square_roots_nonzero ht
  have he := pole_at_V p hp (t:ℚ) hn.1 hUV.1 hUV.2 hn.2.1 hn.2.2.1 hu hn.2.2.2
  simpa [squareV] using he

end ArithCoh.Parshin.IterationThirtyThree
