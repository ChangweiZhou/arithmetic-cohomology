import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.KummerStrictLoss.Algebra
variable {F : Type*} [Field F] [CharZero F]

def A (z : F) := z^2-48
def B (z : F) := z^2+16
def C (z : F) := z^2+144
def N (z : F) := (z^2-16*z-48)*(z^2+16*z-48)
def w (z : F) := -z*C z/B z
def cusp (z : F) := (A z)^3/(B z)^2
def xP (z : F) := -48*z/A z
def xDouble (z : F) := -3*(N z)^2/(64*z*A z*B z*C z)

theorem numerator_expansion (z : F) : N z=z^4-352*z^2+2304 := by unfold N; ring
theorem numerator_at_A (z : F) : N z=(A z)^2-256*z^2 := by unfold N A; ring
theorem numerator_at_B (z : F) : N z=B z*(z^2-368)+8192 := by unfold N B; ring
theorem numerator_at_C (z : F) : N z=C z*(z^2-496)+73728 := by unfold N C; ring
theorem A_B_difference (z : F) : B z-A z=64 := by unfold A B; ring
theorem A_C_difference (z : F) : C z-A z=192 := by unfold A C; ring
theorem B_C_difference (z : F) : C z-B z=128 := by unfold B C; ring

theorem cusp_identity (z : F) (hB : B z ≠ 0) : (w z)^2-432=cusp z := by
  unfold w cusp A B C at *
  field_simp
  <;> ring

theorem duplication_identity (z : F) (hz : z ≠ 0) (hA : A z ≠ 0)
    (hB : B z ≠ 0) (hC : C z ≠ 0) :
    (xP z^2-9)^2/(4*xP z*(xP z^2+9))=xDouble z := by
  have hx : xP z ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hz) hA
  have hs : xP z^2+9=9*B z*C z/(A z)^2 := by
    unfold xP A B C at *
    field_simp
    <;> ring
  have hsne : xP z^2+9 ≠ 0 := by
    rw [hs]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hB) hC) (pow_ne_zero _ hA)
  rw [hs]
  unfold xDouble xP N A B C at *
  field_simp
  <;> ring

theorem k_cusp_identity (z k : F) (hB : B z ≠ 0) (hk : k^2=w z) :
    k^4-432=cusp z := by
  rw [show k^4=(k^2)^2 by ring,hk,cusp_identity z hB]

theorem untwisted_equation (z k κ : F) (hB : B z ≠ 0) (hA : A z ≠ 0)
    (hk : k^2=w z) (hκ : κ^2=3*A z) :
    (108*k*B z/((3*A z)*κ))^2=(xP z)^3+9*xP z := by
  have hκne : κ ≠ 0 := by intro h; rw [h,zero_pow (by decide)] at hκ; apply hA; linear_combination (-1/3:F)*hκ
  have hsource : k^2*B z= -z*C z := (eq_div_iff hB).mp hk
  unfold xP
  field_simp
  rw [hκ]
  unfold A B C at *
  linear_combination 11664*(z^2-48)*(z^2+16)*hsource
end ArithCoh.Parshin.KummerStrictLoss.Algebra
