import Iut.SourceFaithful.Algebra.DivisionThetaMultiplication
import TateCurvesTheta.TateCurve.Parametrization
import TateCurvesTheta.TateCurve.Weierstrass

/-! SOURCE ONLY. Actual rational Tate summands, exact derivatives and their
summed literal psi2 value. Whole-series differentiability still requires the
nonarchimedean difference-quotient domination proof; no derivative/psi2 or
multiplication identity is assumed or inferred merely from this candidate. -/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaTateCoordinateDerivativeTerms
open TateCurvesTheta
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  (T : TateParameter K)

/-- Literal pinned Xterm with its unit argument written as a field variable. -/
def xSummand (n : ℤ) (x : K) : K :=
  (T.q : K)^n*x/(1-(T.q : K)^n*x)^2

def derivativeTerm (u : Kˣ) (n : ℤ) : K :=
  (T.q : K)^n*(1+(T.q : K)^n*(u : K))/(1-(T.q : K)^n*(u : K))^3

private theorem rational_derivative (a x : K) (hx : 1-a*x≠0) :
    HasDerivAt (fun t : K => a*t/(1-a*t)^2) (a*(1+a*x)/(1-a*x)^3) x := by
  have hn := (hasDerivAt_id x).const_mul a
  have hd := ((hasDerivAt_const x (1 : K)).sub hn).pow 2
  convert hn.div hd (pow_ne_zero 2 hx) using 1
  field_simp [hx]
  <;> ring

/-- Each ACTUAL Tate rational summand has the claimed derivative off the
original identity orbit. -/
theorem xSummand_hasDerivAt (u : Kˣ)
    (hu : ∀ n : ℤ,(T.q : K)^n*(u : K)≠1) (n : ℤ) :
    HasDerivAt (xSummand T n) (derivativeTerm T u n) (u : K) :=
  rational_derivative _ _ (T.one_sub_qzpow_mul_ne_zero hu n)

/-- Exact multiplied difference quotient; h may be zero. This is the
nonarchimedean summation route, without an inapplicable real MVT theorem. -/
theorem xSummand_difference (x h : K) (n : ℤ)
    (hx : 1-(T.q : K)^n*x≠0) (hxh : 1-(T.q : K)^n*(x+h)≠0) :
    (xSummand T n (x+h)-xSummand T n x)*
      (1-(T.q : K)^n*(x+h))^2*(1-(T.q : K)^n*x)^2 =
    (T.q : K)^n*h*(1-((T.q : K)^n)^2*x*(x+h)) := by
  unfold xSummand
  field_simp [hx,hxh]
  <;> ring

/-- Derivative terms give the original Y/X summands with exact Tate a1=1. -/
theorem derivativeTerm_relation (u : Kˣ)
    (hu : ∀ n : ℤ,(T.q : K)^n*(u : K)≠1) (n : ℤ) :
    (u : K)*derivativeTerm T u n=2*T.Yterm u n+T.Xterm u n := by
  unfold derivativeTerm TateParameter.Yterm TateParameter.Xterm
  field_simp [T.one_sub_qzpow_mul_ne_zero hu n]
  <;> ring

theorem derivativeTerm_summable (u : Kˣ)
    (hu : ∀ n : ℤ,(T.q : K)^n*(u : K)≠1) :
    Summable (derivativeTerm T u) := by
  have hs := ((T.Yterm_summable u).mul_left (2 : K)).add (T.Xterm_summable u)
  refine (hs.div_const (u : K)).congr fun n => ?_
  symm
  apply (eq_div_iff u.ne_zero).mpr
  simpa only [mul_comm] using derivativeTerm_relation T u hu n

/-- The actual SUM of derivative terms is exactly the original 2Y+X;
Eisenstein constants cancel instead of being discarded. -/
theorem derivativeTerm_sum (u : Kˣ)
    (hu : ∀ n : ℤ,(T.q : K)^n*(u : K)≠1) :
    (u : K)*(∑' n : ℤ,derivativeTerm T u n)=2*T.Y u+T.X u := by
  calc
    _ = ∑' n : ℤ,(u : K)*derivativeTerm T u n := tsum_mul_left.symm
    _ = ∑' n : ℤ,2*T.Yterm u n+T.Xterm u n :=
      tsum_congr (derivativeTerm_relation T u hu)
    _ = 2*(∑' n : ℤ,T.Yterm u n)+(∑' n : ℤ,T.Xterm u n) := by
      rw [(((T.Yterm_summable u).mul_left (2 : K)).tsum_add (T.Xterm_summable u)),tsum_mul_left]
    _ = _ := by rw [TateParameter.Y_apply,TateParameter.X_apply];ring

/-- Literal standard algebraic psi2 value, with no nonzero-psi2 premise;
this remains valid at the original commonzero's two-torsion point. -/
theorem candidate_sum_literal_psi2 (u : Kˣ)
    (hu : ∀ n : ℤ,(T.q : K)^n*(u : K)≠1) :
    (u : K)*(∑' n : ℤ,derivativeTerm T u n)=
      (T.tateCurve.ψ 2).evalEval (T.X u) (T.Y u) := by
  rw [derivativeTerm_sum T u hu,
    GateAKernels.DivisionThetaMultiplication.psi_two_eval]
  simp only [TateParameter.tateCurve_a₁,TateParameter.tateCurve_a₃,one_mul,add_zero]

end Iut.SourceFaithful.GateANativeThetaTateCoordinateDerivativeTerms
#print axioms Iut.SourceFaithful.GateANativeThetaTateCoordinateDerivativeTerms.xSummand
#print axioms Iut.SourceFaithful.GateANativeThetaTateCoordinateDerivativeTerms.derivativeTerm
#print axioms Iut.SourceFaithful.GateANativeThetaTateCoordinateDerivativeTerms.xSummand_hasDerivAt
#print axioms Iut.SourceFaithful.GateANativeThetaTateCoordinateDerivativeTerms.xSummand_difference
#print axioms Iut.SourceFaithful.GateANativeThetaTateCoordinateDerivativeTerms.derivativeTerm_relation
#print axioms Iut.SourceFaithful.GateANativeThetaTateCoordinateDerivativeTerms.derivativeTerm_summable
#print axioms Iut.SourceFaithful.GateANativeThetaTateCoordinateDerivativeTerms.derivativeTerm_sum
#print axioms Iut.SourceFaithful.GateANativeThetaTateCoordinateDerivativeTerms.candidate_sum_literal_psi2
