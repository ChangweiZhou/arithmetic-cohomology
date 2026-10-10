import RequestProject.Parshin.IterationThirtyThree.FamilyAlgebra
import Mathlib.Algebra.Polynomial.Derivative
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationThirtyThree
open Polynomial
variable {R : Type*} [CommRing R]
def rowU (n b u v w : R) := factorA n b*u^2+(-n+b-6)*v^2-n*w^2
def rowV (n b u v w : R) := (-n+b-6)*u^2+factorA n b*v^2+n*w^2
def rowW (n u v w : R) := -n*u^2+n*v^2+factorH n*w^2

theorem actual_partial_derivatives (n b u v w : R) :
    (cianiEquation (C n) (C b) (X:R[X]) (C v) (C w)).derivative.eval u=4*u*rowU n b u v w ∧
    (cianiEquation (C n) (C b) (C u) X (C w)).derivative.eval v=4*v*rowV n b u v w ∧
    (cianiEquation (C n) (C b) (C u) (C v) X).derivative.eval w=4*w*rowW n u v w := by
  simp [cianiEquation,rowU,rowV,rowW,factorA,factorH,derivative_pow]
  repeat' constructor
  all_goals ring

/-- Direct homogeneous Jacobian exclusion, proved by all coordinate-support
cases. The nonsingularity criterion is not a discriminant premise. -/
theorem critical_coordinates_zero {K : Type*} [Field K] [CharZero K]
    {n b u v w : K} (ha : factorA n b≠0) (hc : factorC n b≠0)
    (hh : factorH n≠0) (hp : factorP n b≠0) (hm : factorM n b≠0)
    (hu : u*rowU n b u v w=0) (hv : v*rowV n b u v w=0)
    (hw : w*rowW n u v w=0) : u=0 ∧ v=0 ∧ w=0 := by
  by_cases hu0 : u=0
  · subst u
    by_cases hv0 : v=0
    · subst v
      simp [rowW] at hw
      have hw0 : w=0 := by
        rcases hw with h | h | h
        · exact h
        · exact False.elim (hh h)
        · exact h
      exact ⟨rfl,rfl,hw0⟩
    · have rv := (mul_eq_zero.mp hv).resolve_left hv0
      by_cases hw0 : w=0
      · subst w
        simp [rowV] at rv
        exact False.elim (hv0 (rv.resolve_left ha))
      · have rw := (mul_eq_zero.mp hw).resolve_left hw0
        have he : -factorM n b*v^2=0 := by
          simp only [rowV,rowW,factorA,factorH,factorM] at *
          linear_combination (n-1)*rv-n*rw
        have := (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr hm)
        exact False.elim (hv0 (eq_zero_of_pow_eq_zero this))
  · have ru := (mul_eq_zero.mp hu).resolve_left hu0
    by_cases hv0 : v=0
    · subst v
      by_cases hw0 : w=0
      · subst w
        simp [rowU] at ru
        exact False.elim (hu0 (ru.resolve_left ha))
      · have rw := (mul_eq_zero.mp hw).resolve_left hw0
        have he : -factorM n b*u^2=0 := by
          simp only [rowU,rowW,factorA,factorH,factorM] at *
          linear_combination (n-1)*ru+n*rw
        exact False.elim (hu0 (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr hm))))
    · have rv := (mul_eq_zero.mp hv).resolve_left hv0
      have he : u^2+v^2=0 := by
        simp only [rowU,rowV,factorA] at ru rv
        linear_combination -(1/8:K)*ru-(1/8:K)*rv
      by_cases hw0 : w=0
      · subst w
        have hz : 2*factorC n b*u^2=0 := by
          simp only [rowU,factorA,factorC] at *
          linear_combination ru+(n-b+6)*he
        exact False.elim (hu0 (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) hc))))
      · have rw := (mul_eq_zero.mp hw).resolve_left hw0
        have hz : -2*factorP n b*u^2=0 := by
          simp only [rowU,rowW,factorA,factorH,factorP] at *
          linear_combination (n-1)*ru+n*rw-((n-1)*(-n+b-6)+n^2)*he
        exact False.elim (hu0 (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) hp))))

theorem specialized_factor_nonzero {K : Type*} [Field K] [CharZero K]
    {t : ℤ} (ht : 2≤t) :
    factorA ((parameterN t:ℤ):K) ((parameterB t:ℤ):K)≠0 ∧
    factorC ((parameterN t:ℤ):K) ((parameterB t:ℤ):K)≠0 ∧
    factorH ((parameterN t:ℤ):K)≠0 ∧
    factorP ((parameterN t:ℤ):K) ((parameterB t:ℤ):K)≠0 ∧
    factorM ((parameterN t:ℤ):K) ((parameterB t:ℤ):K)≠0 := by
  have h := specialized_positive ht
  have hA : ((factorA (parameterN t) (parameterB t):ℤ):K)≠0 :=
    Int.cast_ne_zero.mpr (ne_of_gt h.1)
  have hC : ((factorC (parameterN t) (parameterB t):ℤ):K)≠0 :=
    Int.cast_ne_zero.mpr (ne_of_gt h.2.1)
  have hH : ((factorH (parameterN t):ℤ):K)≠0 :=
    Int.cast_ne_zero.mpr (ne_of_gt h.2.2.1)
  have hP : ((factorP (parameterN t) (parameterB t):ℤ):K)≠0 :=
    Int.cast_ne_zero.mpr (ne_of_gt h.2.2.2.1)
  have hM : ((factorM (parameterN t) (parameterB t):ℤ):K)≠0 :=
    Int.cast_ne_zero.mpr (ne_of_gt h.2.2.2.2)
  repeat' constructor
  · simpa [factorA] using hA
  · simpa [factorC] using hC
  · simpa [factorH] using hH
  · simpa [factorP] using hP
  · simpa [factorM] using hM

/-- No simultaneous zero of the actual three partial derivatives at a
nonzero homogeneous coordinate vector, over any characteristic-zero field. -/
theorem specialized_no_projective_critical {K : Type*} [Field K] [CharZero K]
    {t : ℤ} (ht : 2≤t) (u v w : K) (hpoint : ¬(u=0 ∧ v=0 ∧ w=0)) :
    let n : K := (parameterN t:ℤ)
    let b : K := (parameterB t:ℤ)
    ¬((cianiEquation (C n) (C b) (X:K[X]) (C v) (C w)).derivative.eval u=0 ∧
      (cianiEquation (C n) (C b) (C u) X (C w)).derivative.eval v=0 ∧
      (cianiEquation (C n) (C b) (C u) (C v) X).derivative.eval w=0) := by
  dsimp only
  rintro ⟨hu,hv,hw⟩
  have hf := specialized_factor_nonzero (K:=K) ht
  have he := actual_partial_derivatives ((parameterN t:ℤ):K) ((parameterB t:ℤ):K) u v w
  rw [he.1] at hu
  rw [he.2.1] at hv
  rw [he.2.2] at hw
  have h4 : (4:K)≠0 := by norm_num
  have ru := (mul_eq_zero.mp (show 4*(u*rowU _ _ u v w)=0 by simpa [mul_assoc] using hu)).resolve_left h4
  have rv := (mul_eq_zero.mp (show 4*(v*rowV _ _ u v w)=0 by simpa [mul_assoc] using hv)).resolve_left h4
  have rw := (mul_eq_zero.mp (show 4*(w*rowW _ u v w)=0 by simpa [mul_assoc] using hw)).resolve_left h4
  exact hpoint (critical_coordinates_zero hf.1 hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2 ru rv rw)

end ArithCoh.Parshin.IterationThirtyThree
