module
public import RequestProject.Parshin.Transition.Geometry
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.Transition
open ArithCoh.Parshin.Horikawa

def primitiveDiscriminant (u v : ℤ) : ℤ := 2^36*u^28*v^18*(P u v)^2

theorem primitive_discriminant_order {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    {u v : ℤ} (hu : u ≠ 0) (hv : 0 < v) :
    padicValInt p (primitiveDiscriminant u v) =
      28*padicValInt p u+18*padicValInt p v+2*padicValInt p (P u v) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hv0 := ne_of_gt hv
  have hB : B u v ≠ 0 := by have h := (norm_form_bounds hu hv).2.1; exact_mod_cast h.ne'
  have hP : P u v ≠ 0 := by rw [factorization]; exact mul_ne_zero (A_ne_zero hu) hB
  unfold primitiveDiscriminant
  rw [padicValInt.mul (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hu)) (pow_ne_zero _ hv0)) (pow_ne_zero _ hP),
    padicValInt.mul (mul_ne_zero (by norm_num) (pow_ne_zero _ hu)) (pow_ne_zero _ hv0),
    padicValInt.mul (by norm_num) (pow_ne_zero _ hu),
    integer_power_order hp (by norm_num : (2:ℤ) ≠ 0),integer_power_order hp hu,
    integer_power_order hp hv0,integer_power_order hp hP,odd_prime_two_order hp hodd]
  omega

theorem normalized_presentation_index {J q Δ I U V M N rq r0 r1 rH : ℝ}
    (hq : q = 36*Real.log 2+28*U+18*V+2*(M+N)+rq)
    (hδ : Δ = 2*(M+N)+r0+r1) (hi : I = U+rH+2*r1)
    (hexact : q = Δ+9*J+I) :
    J = 3*U+2*V+4*Real.log 2+(rq-r0-3*r1-rH)/9 := by linarith
end ArithCoh.Parshin.Transition
