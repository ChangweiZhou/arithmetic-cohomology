import RequestProject.Parshin.IterationThirteen.TransverseNode
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.DiscreteValuationRing.Basic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationThirteen
open Polynomial IsLocalRing
variable {R : Type*} [CommRing R] [HenselianLocalRing R]

theorem unit_of_congruent_unit {a b : R} (hb : IsUnit b)
    (hab : a-b∈maximalIdeal R) : IsUnit a := by
  by_contra ha
  have ham : a∈maximalIdeal R := ha
  have hbm := (maximalIdeal R).sub_mem ham hab
  simp only [sub_sub_cancel] at hbm
  exact (show ¬IsUnit b from hbm) hb

/-- A monic change of variable constructs the actual diagonal critical
point by Hensel's lemma. The final critical value is t times a proved unit;
no smoothing order, root, or critical-value lower bound is assumed. -/
theorem hensel_critical_value (t : R) (ht : t∈maximalIdeal R)
    (h2 : IsUnit (2:R)) (h5 : IsUnit (5:R)) :
    ∃ q U : R, criticalH q t=0 ∧ q-1∈maximalIdeal R ∧
      smoothingDx t q q 1=0 ∧ smoothingDy t q q 1=0 ∧
      IsUnit U ∧ smoothing t q q 1=t*U := by
  let A : R := 4+2*t
  have h4 : IsUnit (4:R) := by convert h2.mul h2 using 1 <;> norm_num
  have hA : IsUnit A := unit_of_congruent_unit h4 (by
    simpa [A] using (maximalIdeal R).mul_mem_left 2 ht)
  obtain ⟨L,hL⟩ := hA
  let f : Polynomial R := X^2-(C 3*X+C A)
  have hf : f.Monic := by
    apply monic_X_pow_sub
    have hb : (C (3:R)*X+C A).degree≤1 :=
      (degree_add_le _ _).trans (max_le (degree_C_mul_X_le _) (degree_C_le.trans (by decide)))
    exact hb.trans_lt (by decide)
  have heval : f.eval 4∈maximalIdeal R := by
    have hh := (maximalIdeal R).mul_mem_left (-2) ht
    convert hh using 1 <;> simp [f,A] <;> ring
  have hderivative : IsUnit (f.derivative.eval 4) := by
    have heq : f.derivative.eval 4=(5:R) := by
      simp [f,derivative_mul,derivative_pow]
      ring
    rw [heq]
    exact h5
  obtain ⟨r,hr,hr4⟩ := HenselianLocalRing.is_henselian f hf 4 heval hderivative
  have hr' : r^2-3*r-A=0 := by
    simpa [Polynomial.IsRoot,f,sub_sub] using hr
  let q : R := r*(↑L⁻¹:R)
  have hLq : A*q=r := by
    rw [← hL]
    simp [q,mul_left_comm,mul_assoc]
  have hinv : (↑L⁻¹:R)*A=1 := by rw [← hL]; simp
  have hHmul : A*criticalH q t=0 := by
    rw [← hLq] at hr'
    unfold criticalH
    dsimp [A] at *
    linear_combination hr'
  have hH : criticalH q t=0 := by
    have hh := congrArg (fun a : R => (↑L⁻¹:R)*a) hHmul
    simpa only [← mul_assoc,hinv,one_mul,mul_zero] using hh
  have hrA : r-A∈maximalIdeal R := by
    have hh := (maximalIdeal R).sub_mem hr4 ((maximalIdeal R).mul_mem_left 2 ht)
    convert hh using 1 <;> dsimp [A] <;> ring
  have hq1 : q-1∈maximalIdeal R := by
    have hh := (maximalIdeal R).mul_mem_left (↑L⁻¹:R) hrA
    have heq : q-1=(↑L⁻¹:R)*(r-A) := by
      dsimp [q]
      linear_combination hinv
    rwa [← heq] at hh
  have hB : IsUnit (4*q+1) := unit_of_congruent_unit h5 (by
    have hh := (maximalIdeal R).mul_mem_left 4 hq1
    convert hh using 1 <;> ring)
  obtain ⟨B,hB⟩ := hB
  have hinvB : (↑B⁻¹:R)*(4*q+1)=1 := by rw [← hB]; simp
  let b : R := -2*q^2*(↑B⁻¹:R)
  have hdq : q-1=t*b := by
    have heq : (q-1)*(4*q+1)+2*t*q^2=0 := by
      rw [← (critical_taylor q t).1]
      exact hH
    dsimp [b]
    linear_combination (↑B⁻¹:R)*heq-(q-1)*hinvB
  let U : R := q^4+t*b^2*(2*q^2+2*q+1)
  have hUm : U-1∈maximalIdeal R := by
    have hpow := (maximalIdeal R).mul_mem_right (q^3+q^2+q+1) hq1
    have ht' := (maximalIdeal R).mul_mem_right (b^2*(2*q^2+2*q+1)) ht
    have hh := (maximalIdeal R).add_mem hpow ht'
    convert hh using 1 <;> dsimp [U] <;> ring
  have hU : IsUnit U := unit_of_congruent_unit isUnit_one hUm
  have hvalue : smoothing t q q 1=t*U := by
    rw [(critical_taylor q t).2,hdq]
    dsimp [U]
    ring
  obtain ⟨ex,ey⟩ := diagonal_critical q t
  refine ⟨q,U,hH,hq1,?_,?_,hU,hvalue⟩
  · rw [ex,hH,mul_zero]
  · rw [ey,hH,mul_zero]

/-- In any Henselian DVR, positive uniformizer contact of order n gives
exactly order n for the constructed critical value. This is a statement
about an actual value of the quartic; a completed UV chart is not assumed
or manufactured by this theorem. -/
theorem hensel_critical_uniformizer_order [IsDomain R] [IsDiscreteValuationRing R]
    (pi : R) (hpi : Irreducible pi) (n : ℕ) (hn : 0<n)
    (h2 : IsUnit (2:R)) (h5 : IsUnit (5:R)) :
    ∃ q : R, criticalH q (pi^n)=0 ∧ q-1∈maximalIdeal R ∧
      smoothingDx (pi^n) q q 1=0 ∧ smoothingDy (pi^n) q q 1=0 ∧
      IsDiscreteValuationRing.addVal R (smoothing (pi^n) q q 1)=n := by
  have hpm : pi∈maximalIdeal R := hpi.not_isUnit
  have ht : pi^n∈maximalIdeal R := (maximalIdeal R).pow_mem_of_mem hpm n hn
  obtain ⟨q,U,hH,hq,hx,hy,hU,hv⟩ := hensel_critical_value (pi^n) ht h2 h5
  obtain ⟨u,hu⟩ := hU
  have heq : smoothing (pi^n) q q 1=(u:R)*pi^n := by
    rw [hv,← hu,mul_comm]
  exact ⟨q,hH,hq,hx,hy,IsDiscreteValuationRing.addVal_def _ u hpi n heq⟩

end ArithCoh.Parshin.IterationThirteen
