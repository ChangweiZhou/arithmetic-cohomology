import RequestProject.Parshin.IntrinsicDescent.EvenRamification
import RequestProject.Parshin.AbsoluteBudgetCorestriction.MainExpressionLog
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.ModularPacketPowerStress.Budget

/-- The mass of the unmixed quarter of the coefficient cover is 1/(4e3).
Even ramification above it contributes at least half this mass. -/
theorem odd_cusp_cost (e3 mass relative : ℝ) (he : 0<e3)
    (hm : 1/(4*e3) ≤ mass) (hd : mass/2 ≤ relative) :
    1/(8*e3) ≤ relative := by
  have h : 1/(8*e3)=(1/(4*e3))/2 := by ring
  linarith

theorem odd_denominator_cost (mass relative : ℝ)
    (hm : 1/6 ≤ mass) (hd : mass/2 ≤ relative) : 1/12 ≤ relative := by linarith

/-- Cusp, denominator and unit-contact contributions share one relative
different account. Supplying separate lower bounds for the same relative
account would not justify adding them; the summed premise here is essential. -/
theorem combined_field_cost (d base relative C3 Aodd Vodd Ounit : ℝ)
    (hbase : (2/3)*C3 ≤ base)
    (hrelative : Aodd/24+Vodd/12+Ounit/24 ≤ relative)
    (htower : base+relative ≤ d) :
    (2/3)*C3+Aodd/24+Vodd/12+Ounit/24 ≤ d := by linarith

theorem absolute_gate (score target d H ell C3 Aodd Vodd Ounit E : ℝ)
    (hscore : score=target-3*d)
    (htarget : target ≤ H-(5/18)*ell+E)
    (hcost : (2/3)*C3+Aodd/24+Vodd/12+Ounit/24 ≤ d) :
    score ≤ H-(5/18)*ell-2*C3-Aodd/8-Vodd/4-Ounit/8+E := by linarith

theorem power_gate (score H ell C3 Aodd Vodd Ounit E K m : ℝ)
    (hm : 0<m) (happrox : (2/m)*H-K ≤ ell)
    (hgate : score ≤ H-(5/18)*ell-2*C3-Aodd/8-Vodd/4-Ounit/8+E) :
    score ≤ (1-5/(9*m))*H-2*C3-Aodd/8-Vodd/4-Ounit/8+E+(5/18)*K := by
  have hh : (1-5/(9*m))*H=H-(5/18)*((2/m)*H) := by ring
  rw [hh]; linarith

theorem relative_gain (relative H ell E K m : ℝ) (hm : 0<m)
    (hrelative : -H/3+5*ell/6-E ≤ relative)
    (happrox : (2/m)*H-K ≤ ell) :
    ((5-m)/(3*m))*H-(E+5*K/6) ≤ relative := by
  have hh : ((5-m)/(3*m))*H= -H/3+5*((2/m)*H)/6 := by field_simp; ring
  rw [hh]; linarith

/-- Necessary square-part threshold, with the fixed and metric losses
retained explicitly. This gives no upper bound for the square part. -/
theorem squarepart_necessary (score H C3 Aodd Vodd Ounit A2 E eB m : ℝ)
    (hm : 0<m) (hs : 0 ≤ score)
    (hg : score ≤ (1-5/(9*m))*H-2*C3-Aodd/8-Vodd/4-Ounit/8+E)
    (hb : 18*H-2*A2-eB ≤ Ounit) :
    (5+20/(9*m))*H+8*C3+Aodd/2+Vodd-4*E-eB/2 ≤ A2 := by
  have hh : (5+20/(9*m))*H=9*H-4*((1-5/(9*m))*H) := by ring
  rw [hh]; linarith

theorem tradeoffs :
    ((5-2)/(3*2):ℚ)=1/2 ∧ (1-5/(9*2):ℚ)=13/18 ∧
    ((5-4)/(3*4):ℚ)=1/12 ∧ (1-5/(9*4):ℚ)=31/36 ∧
    ((5+20/(9*2))/9:ℚ)=55/81 ∧ ((5+20/(9*4))/9:ℚ)=50/81 := by norm_num

theorem costed_main_negative (u v delta C A O : ℝ)
    (hu : 0<u) (hv : 0<v) (hd : delta ≠ 0)
    (hC : 0<C) (hA : 0<A) (hO : 0<O)
    (hsign : v^72*|delta|^20 < u^80*C^144*A^9*O^9) :
    Real.log v-(5/18)*(4*Real.log u-Real.log |delta|)-2*Real.log C-
      Real.log A/8-Real.log O/8 < 0 := by
  have hs : v^72*|delta|^20 < u^80*C^144*(A*O)^9 := by
    simpa only [mul_pow,mul_assoc] using hsign
  have hh := ArithCoh.Parshin.AbsoluteBudgetCorestriction.Logarithm.costed_main_negative
    u v delta C (A*O) hu hv hd hC (mul_pos hA hO) hs
  rw [Real.log_mul (ne_of_gt hA) (ne_of_gt hO)] at hh
  linarith
end ArithCoh.Parshin.ModularPacketPowerStress.Budget
