import RequestProject.Parshin.IterationThirtyThree.EllipticModel
import RequestProject.Parshin.IterationThirtyThree.Jacobian
import Mathlib.NumberTheory.Padics.PadicVal.Basic
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationThirtyThree

def specializedC (t : ℚ) := quotientParameter (parameterN t) (parameterB t)

theorem specialized_denominator (t : ℚ) (hh : factorH (parameterN t)≠0) :
    (specializedC t)^2-4=(squareU t)^2*(squareV t)^2/(factorH (parameterN t))^2 := by
  unfold specializedC
  rw [quotient_denominator _ _ hh,(specialization t).2.2.2.1,
    (specialization t).2.2.2.2]
  rfl

theorem specialized_model_isElliptic {t : ℤ} (ht : 2≤t) :
    (quotientModel (specializedC (t:ℚ))).IsElliptic := by
  have hf := specialized_factor_nonzero (K:=ℚ) ht
  have hH : factorH (parameterN (t:ℚ))≠0 := by
    simpa [parameterN,factorH] using hf.2.2.1
  have hP : factorP (parameterN (t:ℚ)) (parameterB (t:ℚ))≠0 := by
    simpa [parameterN,parameterB,factorP] using hf.2.2.2.1
  have hM : factorM (parameterN (t:ℚ)) (parameterB (t:ℚ))≠0 := by
    simpa [parameterN,parameterB,factorM] using hf.2.2.2.2
  apply model_isElliptic
  unfold specializedC
  rw [quotient_denominator _ _ hH]
  exact div_ne_zero (mul_ne_zero hP hM) (pow_ne_zero _ hH)

theorem prime_ge_seven_constant_unit (p : ℕ) [hp : Fact p.Prime] (h : 7≤p) :
    padicValRat p (16:ℚ)=0 := by
  have hn : ¬p∣16 := by
    intro hd
    have h2 : p∣2 := hp.out.dvd_of_dvd_pow (show p∣2^4 by norm_num;exact hd)
    have hle := Nat.le_of_dvd (by decide : 0<2) h2
    omega
  have hv : (padicValNat p 16:ℤ)=0 := by
    exact_mod_cast (padicValNat.eq_zero_of_not_dvd hn)
  have he := padicValRat_of_nat (p:=p) 16
  norm_num at he
  exact he.symm.trans hv

/-- Exact valuation formula for the actual computed Weierstrass j-expression.
The local unit hypotheses in the subsequent pole corollaries are explicit. -/
theorem specialized_j_valuation (p : ℕ) [Fact p.Prime] (t : ℚ)
    (hH : factorH (parameterN t)≠0) (hU : squareU t≠0) (hV : squareV t≠0)
    (hN : (specializedC t)^2+12≠0) :
    padicValRat p (16*((specializedC t)^2+12)^3/((specializedC t)^2-4)^2)=
      padicValRat p 16+3*padicValRat p ((specializedC t)^2+12)+
      4*padicValRat p (factorH (parameterN t))-
      4*padicValRat p (squareU t)-4*padicValRat p (squareV t) := by
  have hD : (specializedC t)^2-4≠0 := by
    rw [specialized_denominator t hH]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hU) (pow_ne_zero _ hV)) (pow_ne_zero _ hH)
  rw [padicValRat.div (mul_ne_zero (by norm_num) (pow_ne_zero _ hN)) (pow_ne_zero _ hD),
    padicValRat.mul (by norm_num) (pow_ne_zero _ hN),padicValRat.pow hN,
    padicValRat.pow hD,specialized_denominator t hH,
    padicValRat.div (mul_ne_zero (pow_ne_zero _ hU) (pow_ne_zero _ hV)) (pow_ne_zero _ hH),
    padicValRat.mul (pow_ne_zero _ hU) (pow_ne_zero _ hV),
    padicValRat.pow hU,padicValRat.pow hV,padicValRat.pow hH]
  ring

theorem pole_at_U (p : ℕ) [Fact p.Prime] (hp : 7≤p) (t : ℚ)
    (hH : factorH (parameterN t)≠0) (hU : squareU t≠0) (hV : squareV t≠0)
    (hN : (specializedC t)^2+12≠0)
    (vH : padicValRat p (factorH (parameterN t))=0)
    (vV : padicValRat p (squareV t)=0)
    (vN : padicValRat p ((specializedC t)^2+12)=0) :
    padicValRat p (16*((specializedC t)^2+12)^3/((specializedC t)^2-4)^2)=
      -4*padicValRat p (squareU t) := by
  rw [specialized_j_valuation p t hH hU hV hN,prime_ge_seven_constant_unit p hp,vH,vV,vN]
  ring

theorem pole_at_V (p : ℕ) [Fact p.Prime] (hp : 7≤p) (t : ℚ)
    (hH : factorH (parameterN t)≠0) (hU : squareU t≠0) (hV : squareV t≠0)
    (hN : (specializedC t)^2+12≠0)
    (vH : padicValRat p (factorH (parameterN t))=0)
    (vU : padicValRat p (squareU t)=0)
    (vN : padicValRat p ((specializedC t)^2+12)=0) :
    padicValRat p (16*((specializedC t)^2+12)^3/((specializedC t)^2-4)^2)=
      -4*padicValRat p (squareV t) := by
  rw [specialized_j_valuation p t hH hU hV hN,prime_ge_seven_constant_unit p hp,vH,vU,vN]
  ring

/-- At either divisor, the numerator reduces to 16 if H remains invertible.
This is the algebraic noncancellation certificate, valid in arbitrary fields. -/
theorem numerator_at_factor {K : Type*} [Field K] (n b : K)
    (hn : n-1≠0) (hf : factorP n b=0 ∨ factorM n b=0) :
    (quotientParameter n b)^2+12=16 := by
  have he := quotient_factor_identities n b hn
  rcases hf with hf | hf
  · rw [hf,zero_div] at he
    have hc : quotientParameter n b=2 := sub_eq_zero.mp he.1
    rw [hc];ring
  · rw [hf,zero_div] at he
    have hc : quotientParameter n b= -2 := by linear_combination he.2
    rw [hc];ring
end ArithCoh.Parshin.IterationThirtyThree
