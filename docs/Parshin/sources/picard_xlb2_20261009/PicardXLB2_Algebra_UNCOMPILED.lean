import Mathlib.Tactic

/-!
Universal Picard XL-B2 normalization/gluing algebra certificates.
UNCOMPILED: the current execution environment has no Lean/lake toolchain.
No statement below asserts a globally proper or normal stable model.
-/
set_option autoImplicit false
namespace ArithCoh.Parshin.PicardXLB2
variable {R : Type*} [CommRing R]

def nodeUnit (z q alpha beta : R) : R :=
  (1-q^2)*(z^2+alpha*z+beta)

theorem blowup_syzygy (z q s u v C : R) :
    z*q-s^3 =
      z*(q-C^2*v^3)+v^3*(z*C^2-u^3)+
      (u*v-s)*((u*v)^2+s*(u*v)+s^2) := by
  ring

theorem cover_syzygy (z y u C : R) :
    C^3*(y^3-z^2*C) =
      (y*C-u^2)*((y*C)^2+(y*C)*u^2+u^4)-
      (z*C^2-u^3)*(z*C^2+u^3) := by
  ring

theorem overlap_z_syzygy (s M Y : R) :
    s^3*(M^2-Y^6)=-s^3*(Y^3-M)*(Y^3+M) := by
  ring

theorem overlap_q_syzygy (M Y : R) :
    Y^6-M^2=(Y^3-M)*(Y^3+M) := by
  ring

theorem overlap_y_syzygy (s M Y : R) :
    s^2*Y*(M-Y^3)=-s^2*Y*(Y^3-M) := by
  ring

theorem inverse_cubic_syzygy (C v q : R) :
    C^4*v^6-q^2 = (C^2*v^3-q)*(C^2*v^3+q) := by
  ring

theorem inverse_y_syzygy (y C v u s : R) :
    y*C*v^2-s^2 =
      (y*C-u^2)*v^2+(u*v-s)*(u*v+s) := by
  ring

end ArithCoh.Parshin.PicardXLB2
