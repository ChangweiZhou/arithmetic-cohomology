module
public import RequestProject.Parshin.CianiFullThickness.Rotation
public import RequestProject.Parshin.CianiFullThickness.Moving
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.CianiFullThickness
noncomputable section
/-- The standard even binary quartic expression. Its identification with the
geometric quotient j-invariant is a retained geometric input. -/
def evenQuarticJ (A B C : ℝ) : ℝ :=
  16*(B^2+12*A*C)^3/(A*C*(B^2-4*A*C)^2)

theorem rotated_quartic_j (a q : ℝ) :
    evenQuarticJ (16*(1-(a+2)*q)) 16 (2-a) =
      switchedJ ((a+2)*(1+(2-a)*q)/4) := by
  have hc := parameter_complement a q
  have hAC : 16*(1-(a+2)*q)*(2-a) =
      64*(1-(a+2)*(1+(2-a)*q)/4) := by nlinarith [hc]
  unfold evenQuarticJ
  have h12 : 12*(16*(1-(a+2)*q))*(2-a) = 12*(64*(1-(a+2)*(1+(2-a)*q)/4)) := by rw [mul_assoc,hAC]
  have h4 : 4*(16*(1-(a+2)*q))*(2-a) = 4*(64*(1-(a+2)*(1+(2-a)*q)/4)) := by rw [mul_assoc,hAC]
  rw [hAC,h12,h4]
  let x : ℝ := (a+2)*(1+(2-a)*q)/4
  change 16*(16^2+12*(64*(1-x)))^3 / (64*(1-x)*(16^2-4*(64*(1-x)))^2) = switchedJ x
  have hn : 16*(16^2+12*(64*(1-x)))^3 = 4194304*(64*(4-3*x)^3) := by ring
  have hd : 64*(1-x)*(16^2-4*(64*(1-x)))^2 = 4194304*((1-x)*x^2) := by ring
  rw [hn,hd,mul_div_mul_left _ _ (by norm_num : (4194304:ℝ) ≠ 0)]
  rfl

theorem quartic_sign_invariant (A B C : ℝ) :
    evenQuarticJ A (-B) C = evenQuarticJ A B C := by
  simp [evenQuarticJ]

theorem fixed_j_sign_invariant (a : ℝ) :
    16*((-a)^2+12)^3/((-a)^2-4)^2 = 16*(a^2+12)^3/(a^2-4)^2 := by ring

def signY {K : Type*} [Neg K] (p : K × K × K) : K × K × K :=
  (p.1,-p.2.1,p.2.2)
def alternate {K : Type*} [Ring K] (i : K) (p : K × K × K) : K × K × K :=
  (i*p.2.2,p.2.1,-i*p.1)
theorem alternate_commutes_sign {K : Type*} [Ring K] (i : K) (p : K × K × K) :
    alternate i (signY p) = signY (alternate i p) := rfl

/-- The selected parameter stays rational, and can be represented with the
positive primitive numerator and denominator needed by the arithmetic bound. -/
def rationalChoice (x : ℚ) : ℚ := if 1/2 ≤ x then x else 1-x

theorem rational_choice_properties (x : ℚ) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    1/2 ≤ rationalChoice x ∧ rationalChoice x ≠ 1 := by
  unfold rationalChoice
  split_ifs with h
  · exact ⟨h,hx1⟩
  · exact ⟨by linarith, by intro hh; apply hx0; linarith⟩

/-- Canonical reduced numerator/denominator of every selected rational parameter. -/
theorem rational_choice_representation (x : ℚ) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    IsCoprime (rationalChoice x).num ((rationalChoice x).den:ℤ) ∧
    0 < (rationalChoice x).num ∧ 0 < ((rationalChoice x).den:ℤ) ∧
    ((rationalChoice x).den:ℤ) ≤ 2*(rationalChoice x).num ∧
    (rationalChoice x).num ≠ ((rationalChoice x).den:ℤ) := by
  let y := rationalChoice x
  have hp := rational_choice_properties x hx0 hx1
  have hy : (1/2:ℚ) ≤ y := hp.1
  have hn : 0 < y.num := Rat.num_pos.mpr (by linarith)
  have hd : 0 < (y.den:ℤ) := by exact_mod_cast y.den_pos
  have hrepr : (y.num:ℚ)/(y.den:ℚ) = y := y.num_div_den
  have hcross : (y.den:ℚ) ≤ 2*(y.num:ℚ) := by
    rw [← hrepr] at hy
    have hdq : (0:ℚ) < y.den := by exact_mod_cast y.den_pos
    have hh := (le_div_iff₀ hdq).mp hy
    linarith
  have hne : y.num ≠ (y.den:ℤ) := by
    intro hh
    have hhq : (y.num:ℚ) = (y.den:ℚ) := by exact_mod_cast hh
    rw [hhq,div_self (by exact_mod_cast y.den_nz)] at hrepr
    exact hp.2 hrepr.symm
  exact ⟨y.isCoprime_num_den,hn,hd,by exact_mod_cast hcross,hne⟩

theorem moving_fraction_formula (P Q : ℤ) :
    (movingJ P Q:ℝ) =
      64*(4*(Q:ℝ)-3*(P:ℝ))^3/(((Q:ℝ)-(P:ℝ))*(P:ℝ)^2) := by
  simp [movingJ,movingCore,movingRoot,Rat.divInt_eq_div]

theorem moving_parameter_formula (P Q : ℤ) (hQ : Q ≠ 0) :
    switchedJ ((P:ℝ)/(Q:ℝ)) = (movingJ P Q:ℝ) := by
  rw [moving_fraction_formula]
  unfold switchedJ
  have hq : (Q:ℝ) ≠ 0 := by exact_mod_cast hQ
  field_simp
  <;> ring
end
end ArithCoh.Parshin.CianiFullThickness
