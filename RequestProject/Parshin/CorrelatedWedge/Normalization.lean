import RequestProject.Parshin.CorrelatedWedge.Scaling

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.CorrelatedWedge

/-- Explicit convention adapter. Equality with the repository's all-function
minor packet requires a separate counting theorem, not assumed by definition. -/
def factorialNormalized (r : ℕ) (p : ℝ) : ℝ := Real.sqrt (Nat.factorial r)*p

lemma factorial_constant :
    Real.sqrt (Nat.factorial 6)/(Real.sqrt (Nat.factorial 3))^4*(1/1728:ℝ)=
      Real.sqrt 5/5184 := by
  have h6 : (Real.sqrt 6)^4=36 := by
    have h : (Real.sqrt 6)^2=6 := Real.sq_sqrt (by norm_num)
    nlinarith [sq_nonneg (Real.sqrt 6)]
  have h720 : Real.sqrt 720=12*Real.sqrt 5 := by
    rw [show (720:ℝ)=12^2*5 by norm_num,Real.sqrt_mul (by positivity),
      Real.sqrt_sq_eq_abs]
    norm_num
  norm_num [Nat.factorial] at *
  rw [h6,h720]
  ring

lemma factorial_ratio (a b : ℝ) :
    factorialNormalized 6 b/(factorialNormalized 3 a)^4=
      (Real.sqrt (Nat.factorial 6)/(Real.sqrt (Nat.factorial 3))^4)*(b/a^4) := by
  unfold factorialNormalized
  rw [mul_pow]
  exact mul_div_mul_comm _ _ _ _

/-- Normalization bridge. The all-function/subset mass conversion is proved in
`LooseEnds.PluckerCounting` (`fullMinorMass_eq_factorial_mul_packetMass`), so the only
remaining input is the ratio `hq`. Packet-level form: `LooseEnds.ordered_constant`. -/
theorem ordered_constant_of_mass_conversion (a b oa ob : ℝ)
    (ha : oa=factorialNormalized 3 a) (hb : ob=factorialNormalized 6 b)
    (hq : b/a^4=1/1728) : oa≠0 → ob/oa^4=Real.sqrt 5/5184 := by
  intro _
  rw [ha,hb,factorial_ratio,hq]
  exact factorial_constant
/-- Cancellation also holds for the repository's actual ordered-function packet,
without presupposing its factorial comparison to increasing subsets. -/
theorem actual_ordered_scale_cancel {m : ℕ}
    (A : Matrix (Fin m) (Fin 3) ℂ) (B : Matrix (Fin m) (Fin 6) ℂ)
    (l : ℂ) (hl : l ≠ 0) :
    Petri_branch.fullPluckerNorm (B*quadraticScale l)/
      (Petri_branch.fullPluckerNorm (A*canonicalScale l))^4=
      Petri_branch.fullPluckerNorm B/(Petri_branch.fullPluckerNorm A)^4 := by
  rw [Petri_branch.full_plucker_norm_mul,Petri_branch.full_plucker_norm_mul,
    canonical_scale_det,quadratic_scale_det,norm_pow,mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hl))
end ArithCoh.Parshin.CorrelatedWedge
