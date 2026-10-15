import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ArithCoh.Parshin.DivisorCuspEscape.Orbit
open Polynomial
local instance : Fact (Nat.Prime 5) := ⟨by decide +kernel⟩
local instance : Fact (Nat.Prime 19) := ⟨by decide +kernel⟩

def cubic5 : Polynomial (ZMod 5) := X^3+4*X^2+144*X+64

theorem cubic5_no_root : ∀ x : ZMod 5, cubic5.eval x ≠ 0 := by
  have hh : ∀ x : ZMod 5, x^3+4*x^2+144*x+64 ≠ 0 := by decide +kernel
  simpa [cubic5] using hh

theorem cubic5_irreducible : Irreducible cubic5 := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · show cubic5.natDegree ∈ Finset.Icc 1 3
    have hdeg : cubic5.natDegree=3 := by unfold cubic5; compute_degree!
    rw [hdeg]; decide +kernel
  · exact cubic5_no_root

theorem cubic19_simple_root :
    (15:ZMod 19)^3+15^2+144*15+16=0 ∧
    3*(15:ZMod 19)^2+2*15+144 ≠ 0 := by decide +kernel

/-- The original quartic divided by its leading coefficient modulo 19. -/
theorem quartic19_normalization (x : ZMod 19) :
    8*(31*x^4+88*x^3-48*x^2+304*x+4)=x^4+x^3+15*x^2+13 := by
  revert x
  decide +kernel

theorem quartic19_no_linear_factor :
    ∀ x : ZMod 19, x^4+x^3+15*x^2+13 ≠ 0 := by decide +kernel

/-- Every monic quadratic factor has complementary coefficients
c=1-a and d=15-b-a*c. The two remaining equations are incompatible. -/
theorem quartic19_no_quadratic_factor : ∀ a b : ZMod 19,
    b*(15-b-a*(1-a)) ≠ 13 ∨ a*(15-b-a*(1-a))+b*(1-a) ≠ 0 := by
  decide +kernel

/-- This is an exhaustive coefficient obstruction, rather than a sample of
points. Applying it to monic factors excludes every quadratic factorization. -/
theorem quartic19_no_quadratic_product (a b c d : ZMod 19)
    (h3 : a+c=1) (h2 : b+d+a*c=15)
    (h1 : a*d+b*c=0) (h0 : b*d=13) : False := by
  have hc : c=1-a := by linear_combination h3
  have hd : d=15-b-a*(1-a) := by rw [hc] at h2; linear_combination h2
  subst c; subst d
  exact (quartic19_no_quadratic_factor a b).elim (fun h => h h0) (fun h => h h1)
def quartic19 : Polynomial (ZMod 19) := X^4+X^3+15*X^2+13

theorem monic_quadratic_form {K : Type*} [Field K] (Q : Polynomial K)
    (hm : Q.Monic) (hd : Q.natDegree=2) :
    Q=X^2+C (Q.coeff 1)*X+C (Q.coeff 0) := by
  have hc : Q.coeff 2=1 := by simpa [hd] using hm.coeff_natDegree
  calc
    Q = ∑ j ∈ Finset.range (Q.natDegree+1), C (Q.coeff j)*X^j := Q.as_sum_range_C_mul_X_pow
    _ = X^2+C (Q.coeff 1)*X+C (Q.coeff 0) := by
      simp [hd,Finset.sum_range_succ,hc]
      ring

theorem quartic19_irreducible : Irreducible quartic19 := by
  have hm : quartic19.Monic := by unfold quartic19; monicity <;> norm_num
  have hd : quartic19.natDegree=4 := by unfold quartic19; compute_degree!
  have hn : quartic19 ≠ 1 := by
    intro he
    have hh := congrArg Polynomial.natDegree he
    rw [hd,Polynomial.natDegree_one] at hh
    contradiction
  apply (hm.irreducible_iff_lt_natDegree_lt hn).mpr
  intro Q hQ hdeg hdiv
  rw [hd] at hdeg
  simp only [Finset.mem_Ioc] at hdeg
  have hc : Q.natDegree=1 ∨ Q.natDegree=2 := by omega
  rcases hc with hc|hc
  · have hroot : Q.IsRoot (-Q.coeff 0) := by rw [hQ.eq_X_add_C hc]; simp
    have hrootF := hroot.dvd hdiv
    exact quartic19_no_linear_factor (-Q.coeff 0) (by simpa [quartic19,Polynomial.IsRoot] using hrootF)
  · obtain ⟨R,hR⟩ := hdiv
    have hRm : R.Monic := hQ.of_mul_monic_left (by rw [← hR]; exact hm)
    have hRd : R.natDegree=2 := by
      have hh := hQ.natDegree_mul hRm
      rw [← hR,hd,hc] at hh
      omega
    have heq : (X^2+C (Q.coeff 1)*X+C (Q.coeff 0))*
        (X^2+C (R.coeff 1)*X+C (R.coeff 0))=quartic19 := by
      rw [← monic_quadratic_form Q hQ hc,← monic_quadratic_form R hRm hRd]
      exact hR.symm
    have h3 := congrArg (fun T : Polynomial (ZMod 19) => T.coeff 3) heq
    have h2 := congrArg (fun T : Polynomial (ZMod 19) => T.coeff 2) heq
    have h1 := congrArg (fun T : Polynomial (ZMod 19) => T.coeff 1) heq
    have h0 := congrArg (fun T : Polynomial (ZMod 19) => T.coeff 0) heq
    norm_num [quartic19,mul_add,add_mul,Polynomial.coeff_mul,Polynomial.coeff_X,Polynomial.coeff_C,Finset.Nat.sum_antidiagonal_succ] at h3 h2 h1 h0
    apply quartic19_no_quadratic_product (Q.coeff 1) (Q.coeff 0) (R.coeff 1) (R.coeff 0)
    · linear_combination h3
    · linear_combination h2
    · linear_combination h1
    · exact h0
end ArithCoh.Parshin.DivisorCuspEscape.Orbit
