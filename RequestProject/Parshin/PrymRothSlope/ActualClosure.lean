import RequestProject.Parshin.PrymRothSlope.ActualProximity
import RequestProject.Parshin.PrymRothSlope.Closure
import RequestProject.Parshin.PrymDoubleConic.Compatibility
import Mathlib.Data.Rat.Lemmas

/-!
The actual Roth application is transported to primitive coordinates and
combined with the actual rational height-filter witnesses. Only Roth itself
and the stated arithmetic/metric realizations remain independent inputs;
polynomial factorization, global proximity, height and endpoint attainment
are deductions.
-/
set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

namespace ArithCoh.Parshin.PrymRothSlope
open PrymDoubleConicPell PrymFixedModelRealization

def parameterRational (s : PrimitiveSmoothParameter) : ℚ := Rat.divInt s.val.1 s.val.2

theorem parameterRational_num (s : PrimitiveSmoothParameter) :
    (parameterRational s).num = s.val.1 := by
  have hg : Int.gcd s.val.2 s.val.1 = 1 := by
    rw [Int.gcd_comm]
    exact s.property.2.1
  simp [parameterRational,Rat.num_divInt,Int.sign_eq_one_of_pos s.property.1,hg]

theorem parameterRational_den (s : PrimitiveSmoothParameter) :
    ((parameterRational s).den:ℤ) = s.val.2 := by
  have hg : Int.gcd s.val.2 s.val.1 = 1 := by
    rw [Int.gcd_comm]
    exact s.property.2.1
  simp [parameterRational,Rat.den_divInt,s.property.1.ne',hg,
    Int.natCast_natAbs,abs_of_pos s.property.1]

theorem parameterRational_cast (s : PrimitiveSmoothParameter) :
    (parameterRational s:ℝ) = (s.val.1:ℝ)/(s.val.2:ℝ) := by
  rw [Rat.cast_def,parameterRational_num]
  have hd : ((parameterRational s).den:ℝ) = (s.val.2:ℝ) := by
    exact_mod_cast parameterRational_den s
  rw [hd]

theorem parameterRational_height (s : PrimitiveSmoothParameter) :
    rationalRadialHeight (parameterRational s) = parameterHeight s := by
  unfold rationalRadialHeight rationalRadialLength parameterHeight fubiniStudyHeight
  rw [parameterRational_num]
  have hd : ((parameterRational s).den:ℝ) = (s.val.2:ℝ) := by
    exact_mod_cast parameterRational_den s
  rw [hd]

theorem parameter_boundary_eval (s : PrimitiveSmoothParameter) :
    (homogeneousBoundary s.val.1 s.val.2:ℝ) = (s.val.2:ℝ)^26 *
      (PrymDoubleConic.Certificates.boundaryPolynomial (K := ℝ)).eval (parameterRational s:ℝ) := by
  have hv : (0:ℝ) < s.val.2 := by exact_mod_cast s.property.1
  rw [homogeneousBoundary_real _ _ hv.ne',parameterRational_cast]
  have he (x : ℝ) :
      (PrymDoubleConic.Certificates.boundaryPolynomial (K := ℝ)).eval x =
        PrymDoubleConic.criticalReal (x^2) := by
    rw [← PrymDoubleConic.boundaryPolynomial_scalar_map,Polynomial.eval_map,
      PrymDoubleConic.boundaryPolynomial_scalar_eval,PrymDoubleConic.criticalReal_eq_certified]
  rw [he]

theorem parameter_boundary_eval_ne_zero (s : PrimitiveSmoothParameter) :
    (PrymDoubleConic.Certificates.boundaryPolynomial (K := ℝ)).eval (parameterRational s:ℝ) ≠ 0 := by
  intro hz
  have hcast : (homogeneousBoundary s.val.1 s.val.2:ℝ) ≠ 0 := by
    exact_mod_cast s.property.2.2
  apply hcast
  rw [parameter_boundary_eval,hz,mul_zero]

/-- The literal homogeneous normalization agrees with the affine
normalization in the actual Roth theorem. -/
theorem parameter_proximity_affine (s : PrimitiveSmoothParameter) :
    parameterProximity s = -Real.log
      (|(PrymDoubleConic.Certificates.boundaryPolynomial (K := ℝ)).eval (parameterRational s:ℝ)| /
        ((parameterRational s:ℝ)^2+1)^13) := by
  have hv : (0:ℝ) < s.val.2 := by exact_mod_cast s.property.1
  have hR := radialLength_pos (Or.inr hv.ne' : (s.val.1:ℝ) ≠ 0 ∨ (s.val.2:ℝ) ≠ 0)
  have ha : 0 < (parameterRational s:ℝ)^2+1 := by positivity
  have hs : (radialLength (s.val.1:ℝ) (s.val.2:ℝ))^2 =
      (s.val.2:ℝ)^2*((parameterRational s:ℝ)^2+1) := by
    rw [radialLength_sq,parameterRational_cast]
    field_simp <;> ring
  have hlogR := congrArg Real.log hs
  rw [Real.log_pow,Real.log_mul (pow_ne_zero 2 hv.ne') ha.ne',Real.log_pow] at hlogR
  have hp := parameter_boundary_eval_ne_zero s
  have habs : 0 < |(PrymDoubleConic.Certificates.boundaryPolynomial (K := ℝ)).eval (parameterRational s:ℝ)| :=
    abs_pos.mpr hp
  unfold parameterProximity parameterHeight fubiniStudyHeight
  rw [parameter_boundary_eval,abs_mul,abs_of_pos (pow_pos hv 26),
    Real.log_mul (pow_ne_zero 26 hv.ne') habs.ne',Real.log_pow,
    Real.log_div habs.ne' (pow_ne_zero 13 ha.ne'),Real.log_pow]
  norm_num at hlogR ⊢
  linarith

/-- Roth is the sole remaining Diophantine premise, stated independently
of the final proximity bound. -/
theorem actual_parameter_roth_budget (hRoth : Atlas.RothTheorem) :
    ∀ eps > (0:ℝ), ∃ C : ℝ, ∀ s : PrimitiveSmoothParameter,
      normalizedParameterProximity s ≤ (2+eps)*parameterHeight s+C := by
  intro eps heps
  obtain ⟨C,hC⟩ := actual_boundary_roth_proximity hRoth heps
  refine ⟨C+proximityNormalizationConstant,?_⟩
  intro s
  have h := hC (parameterRational s) (parameter_boundary_eval_ne_zero s)
  rw [parameterRational_height,← parameter_proximity_affine] at h
  unfold normalizedParameterProximity
  linarith

/-- Conditional exact rational-parameter slopes. There is no assumed final
ratio estimate, proximity estimate or endpoint witness in this statement. -/
theorem actual_sharp_endpoints_from_roth (hRoth : Atlas.RothTheorem)
    {h W D delta : PrimitiveSmoothParameter → ℝ} {constant Ch CD CF : ℝ}
    (hNoether : ∀ s, 12*h s = W s+D s+delta s+constant)
    (hh : ∀ s, |h s-(3*parameterHeight s-(1/2:ℝ)*Real.log (normalizedParameterProximity s))| ≤ Ch)
    (hd : ∀ s, |D s-(26*parameterHeight s-normalizedParameterProximity s)| ≤ CD)
    (hf : ∀ s, |delta s-((11/9:ℝ)*normalizedParameterProximity s-
      6*Real.log (normalizedParameterProximity s))| ≤ CF) :
    liminf (fun s => W s/D s) rationalHeightFilter = (5/13:ℝ) ∧
    limsup (fun s => W s/D s) rationalHeightFilter = (43/108:ℝ) :=
  actual_sharp_endpoints_from_proximity hNoether hh hd hf (actual_parameter_roth_budget hRoth)

end ArithCoh.Parshin.PrymRothSlope
