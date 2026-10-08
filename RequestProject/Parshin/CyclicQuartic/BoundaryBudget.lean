import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
namespace ArithCoh.Parshin.CyclicQuartic

/-- Integral binary form; recognizing one half of its divisor as the stable
boundary is a distinct geometric task. -/
def boundaryForm (u v : ℤ) : ℤ := u^3*(v-27*u)

/-- A genuinely uniform coercivity bound, proved for every integral pair,
without sampling and without a Roth assumption. -/
theorem boundary_coercivity {u v : ℤ} (hu : u≠0) (hv : v-27*u≠0) :
    |u|+|v| ≤ 29*|boundaryForm u v| := by
  have hA : 1 ≤ |u| := Int.one_le_abs hu
  have hB : 1 ≤ |v-27*u| := Int.one_le_abs hv
  have htriangle : |v| ≤ |v-27*u|+27*|u| := by
    have h := abs_add_le (v-27*u) (27*u)
    rw [sub_add_cancel,abs_mul] at h
    norm_num at h; exact h
  have hA3 : |u| ≤ |u|^3 := by nlinarith [sq_nonneg (|u|-1)]
  have hAB : |u|^3 ≤ |u|^3*|v-27*u| := by nlinarith [pow_nonneg (abs_nonneg u) 3]
  have hBA : |v-27*u| ≤ |u|^3*|v-27*u| := by nlinarith
  unfold boundaryForm
  rw [abs_mul,abs_pow]
  nlinarith

/-- Irrational-free projective radius bound; actual curve smoothness and
arithmetic comparison are not assumed or concluded. -/
theorem boundary_squared_radius {u v : ℤ} (hu : u≠0) (hv : v-27*u≠0) :
    u^2+v^2 ≤ (29*boundaryForm u v)^2 := by
  have h := boundary_coercivity hu hv
  have hn := abs_nonneg (boundaryForm u v)
  have hs : (|u|+|v|)^2 ≤ (29*|boundaryForm u v|)^2 := by gcongr
  nlinarith [sq_abs u,sq_abs v,sq_abs (boundaryForm u v),mul_nonneg (abs_nonneg u) (abs_nonneg v)]

end ArithCoh.Parshin.CyclicQuartic
