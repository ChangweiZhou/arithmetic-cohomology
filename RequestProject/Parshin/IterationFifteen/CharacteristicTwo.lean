import RequestProject.Parshin.IterationFifteen.PencilAlgebra
import Mathlib.Algebra.CharP.Two

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationFifteen
open IterationThirteen

variable {K : Type*} [Field K] [CharP K 2]

theorem characteristic_two_partials (t x y z : K) :
    smoothingDx t x y z=y*z*(y+z) ∧
    smoothingDy t x y z=x*z*(x+z) ∧ nodeDz x y z=x*y*(x+y) := by
  have h2 : (2:K)=0 := CharTwo.two_eq_zero
  have h4 : (4:K)=0 := by linear_combination 2*h2
  unfold smoothingDx smoothingDy nodeDx nodeDy nodeDz
  simp [h2,h4,CharTwo.neg_eq]

theorem characteristic_two_all_nonzero {t x y z : K}
    (hx : x≠0) (hy : y≠0) (hz : z≠0)
    (hpx : smoothingDx t x y z=0) (hpy : smoothingDy t x y z=0) :
    x=z ∧ y=z := by
  rw [(characteristic_two_partials t x y z).1] at hpx
  rw [(characteristic_two_partials t x y z).2.1] at hpy
  have hyz : y+z=0 := (mul_eq_zero.mp hpx).resolve_left (mul_ne_zero hy hz)
  have hxz : x+z=0 := (mul_eq_zero.mp hpy).resolve_left (mul_ne_zero hx hz)
  exact ⟨CharTwo.add_eq_zero.mp hxz,CharTwo.add_eq_zero.mp hyz⟩

/-- For odd parameter reduction t=1, the actual curve and gradient equations
have only the two projective classes, over every characteristic-two field. -/
theorem characteristic_two_critical_classification {x y z : K}
    (hnz : x≠0 ∨ y≠0 ∨ z≠0) (hf : smoothing 1 x y z=0)
    (hx : smoothingDx 1 x y z=0) (hy : smoothingDy 1 x y z=0)
    (hz : nodeDz x y z=0) :
    (x=0 ∧ y=z ∧ z≠0) ∨ (y=0 ∧ x=z ∧ z≠0) := by
  have h2 : (2:K)=0 := CharTwo.two_eq_zero
  have h3 : (3:K)=1 := by linear_combination h2
  by_cases hxx : x=0
  · subst x
    have hyy : y≠0 := by
      intro h
      subst y
      have hzz : z=0 := by
        have he : z^4=0 := by simpa [smoothing,node] using hf
        exact eq_zero_of_pow_eq_zero he
      exact hnz.elim (fun h => h rfl) (fun h => h.elim (fun h => h rfl) (fun h => h hzz))
    have hxy : y=z := by
      have he : y^4+z^4=0 := by simpa [smoothing,node] using hf
      have hp : (y+z)^4=0 := by
        rw [show (y+z)^4=((y+z)^2)^2 by ring,CharTwo.add_sq,CharTwo.add_sq]
        convert he using 1 <;> ring
      exact CharTwo.add_eq_zero.mp (eq_zero_of_pow_eq_zero hp)
    exact Or.inl ⟨rfl,hxy,hxy ▸ hyy⟩
  by_cases hyy : y=0
  · subst y
    have hxz : x=z := by
      have he : x^4+z^4=0 := by simpa [smoothing,node] using hf
      have hp : (x+z)^4=0 := by
        rw [show (x+z)^4=((x+z)^2)^2 by ring,CharTwo.add_sq,CharTwo.add_sq]
        convert he using 1 <;> ring
      exact CharTwo.add_eq_zero.mp (eq_zero_of_pow_eq_zero hp)
    exact Or.inr ⟨rfl,hxz,hxz ▸ hxx⟩
  have hzz : z≠0 := by
    intro h
    rw [h,(characteristic_two_partials 1 x y 0).2.2] at hz
    have he : x+y=0 := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hxx hyy)
    have hxy := CharTwo.add_eq_zero.mp he
    have hh : x^4=0 := by
      rw [← hxy,h] at hf
      unfold smoothing node at hf
      linear_combination hf-x^4*h2
    exact hxx (eq_zero_of_pow_eq_zero hh)
  obtain ⟨ex,ey⟩ := characteristic_two_all_nonzero hxx hyy hzz hx hy
  have he : z^4=0 := by
    rw [ex,ey] at hf
    unfold smoothing node at hf
    linear_combination hf-z^4*h2+z^4*(h3)
  exact False.elim (hzz (eq_zero_of_pow_eq_zero he))

/-- Integral shifts around [0:1:1] leave the constant equal to 2 mod 4.
This is a polynomial identity; a mixed-characteristic node chart is separate. -/
def twoLiftRemainder {R : Type*} [CommRing R] (t a b : R) : R :=
  4*a^4+2*b+6*b^2+8*b^3+4*b^4-a*(1+2*b)*(a+1+b)+t*a^2

theorem two_lift_value {R : Type*} [CommRing R] (t a b : R) :
    smoothing t (2*a) 1 (1+2*b)=2+4*twoLiftRemainder t a b := by
  unfold smoothing node twoLiftRemainder
  ring


theorem actual_two_local_equation (u v : K) :
    smoothing 1 u 1 (1+v)=u*v+u^2*v+u*v^2+u^4+v^4 := by
  have h2 : (2:K)=0 := CharTwo.two_eq_zero
  unfold smoothing node
  linear_combination (1+2*v+3*v^2+2*v^3-u-2*u*v-u^2*v-u*v^2)*h2

/-- A value statement on the actual p-adic ring, valid for every lift.
It does not assert the existence of a mixed-characteristic UV chart. -/
theorem padic_two_all_lift_order (t a b : ℤ_[2]) :
    IsDiscreteValuationRing.addVal ℤ_[2] (smoothing t (2*a) 1 (1+2*b))=1 := by
  letI : HenselianLocalRing ℤ_[2] := provedPadicHenselian 2
  let r := twoLiftRemainder t a b
  have h2m : (2:ℤ_[2])∈IsLocalRing.maximalIdeal ℤ_[2] :=
    PadicInt.irreducible_p.not_isUnit
  have hu : IsUnit (1+2*r) := unit_of_congruent_unit isUnit_one (by
    simpa using (IsLocalRing.maximalIdeal ℤ_[2]).mul_mem_right r h2m)
  obtain ⟨u,hu⟩ := hu
  apply IsDiscreteValuationRing.addVal_def _ u PadicInt.irreducible_p 1
  rw [pow_one,hu,two_lift_value]
  dsimp [r]
  ring

end ArithCoh.Parshin.IterationFifteen
