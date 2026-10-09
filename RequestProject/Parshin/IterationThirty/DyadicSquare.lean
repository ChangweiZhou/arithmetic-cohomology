import Mathlib.NumberTheory.Padics.Hensel
import RequestProject.Parshin.IterationTwentySeven.DyadicCompact

/-! Actual dyadic polynomial bijection, with existence from mathlib's proved
Hensel lemma. This is not a hypothesis asserting liftability. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationThirty

def dyadicQuadratic (a : ℤ_[2]) : ℤ_[2] := 3*a+4*a^2

theorem odd_norm_one (b : ℤ_[2]) : ‖(3:ℤ_[2])+2*b‖=1 := by
  have h3 : ‖(3:ℤ_[2])‖=1 := (PadicInt.norm_natCast_eq_one_iff).mpr (by decide)
  have h2 : ‖(2:ℤ_[2])‖=(1/2:ℝ) := by simpa using (PadicInt.norm_p (p := 2))
  have hb : ‖(2:ℤ_[2])*b‖<1 := by rw [norm_mul,h2]; nlinarith [PadicInt.norm_le_one b]
  rw [PadicInt.norm_add_eq_max_of_ne (by rw [h3];exact ne_of_gt hb),h3,max_eq_left (le_of_lt hb)]

theorem dyadicQuadratic_injective : Function.Injective dyadicQuadratic := by
  intro a b h
  have hf : (a-b)*(3+4*(a+b))=0 := by unfold dyadicQuadratic at h;linear_combination h
  have hn : 3+4*(a+b)≠(0:ℤ_[2]) := by
    have ho := odd_norm_one (2*(a+b))
    rw [show (3:ℤ_[2])+2*(2*(a+b))=3+4*(a+b) by ring] at ho
    intro hz;rw [hz,norm_zero] at ho;norm_num at ho
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right hn)

def liftingPolynomial (b : ℤ_[2]) : Polynomial ℤ_[2] :=
  3*Polynomial.X+4*Polynomial.X^2-Polynomial.C b

theorem lifting_values (b a : ℤ_[2]) :
    (liftingPolynomial b).aeval a=dyadicQuadratic a-b ∧
    (liftingPolynomial b).derivative.aeval a=3+8*a := by
  simp [liftingPolynomial,dyadicQuadratic,Polynomial.derivative_pow]
  ring

theorem dyadicQuadratic_surjective : Function.Surjective dyadicQuadratic := by
  intro b
  have hder : ‖(liftingPolynomial b).derivative.aeval b‖=1 := by
    rw [(lifting_values b b).2]
    rw [show (3:ℤ_[2])+8*b=3+2*(4*b) by ring]
    exact odd_norm_one (4*b)
  have hnorm : ‖(liftingPolynomial b).aeval b‖<‖(liftingPolynomial b).derivative.aeval b‖^2 := by
    rw [(lifting_values b b).1,hder]
    have he : dyadicQuadratic b-b=2*(b+2*b^2) := by unfold dyadicQuadratic;ring
    rw [he,norm_mul]
    have h2 : ‖(2:ℤ_[2])‖=(1/2:ℝ) := by simpa using (PadicInt.norm_p (p := 2))
    rw [h2]
    nlinarith [PadicInt.norm_le_one (b+2*b^2)]
  obtain ⟨a,ha,_,_,_⟩ := hensels_lemma hnorm
  refine ⟨a,?_⟩
  rw [(lifting_values b a).1] at ha
  exact sub_eq_zero.mp ha

def dyadicQuadraticEquiv : ℤ_[2] ≃ ℤ_[2] :=
  Equiv.ofBijective dyadicQuadratic ⟨dyadicQuadratic_injective,dyadicQuadratic_surjective⟩

/-- Equality of actual set images, stronger than inclusion or sample checks. -/
theorem dyadic_square_image :
    (fun u : ℤ_[2] => u^2) '' IterationTwentySeven.dyadicParameterSet =
      Set.range (fun b : ℤ_[2] => 9+16*b) := by
  ext n
  constructor
  · rintro ⟨u,⟨a,rfl⟩,rfl⟩
    exact ⟨dyadicQuadratic a,by unfold dyadicQuadratic;ring⟩
  · rintro ⟨b,rfl⟩
    obtain ⟨a,ha⟩ := dyadicQuadratic_surjective b
    refine ⟨3+8*a,⟨a,rfl⟩,?_⟩
    rw [← ha]
    unfold dyadicQuadratic
    ring

end ArithCoh.Parshin.IterationThirty
