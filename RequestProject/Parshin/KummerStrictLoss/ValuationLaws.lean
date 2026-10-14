import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.Order.WithTop.Untop0
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.KummerStrictLoss.Valuation
variable {F : Type*} [Field F] [CharZero F]
def ord (v : AddValuation F (WithTop ℝ)) (x : F) : ℝ := (v x).untop₀
variable (v : AddValuation F (WithTop ℝ))

theorem finite_value {x : F} (hx : x ≠ 0) : (ord v x : WithTop ℝ)=v x :=
  WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr hx)
@[simp] theorem ord_zero : ord v 0=0 := by simp [ord]
@[simp] theorem ord_one : ord v 1=0 := by simp [ord]
@[simp] theorem ord_neg (x : F) : ord v (-x)=ord v x := by simp [ord]
theorem ord_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    ord v (x*y)=ord v x+ord v y := by
  simp [ord,WithTop.untop₀_add (v.ne_top_iff.mpr hx) (v.ne_top_iff.mpr hy)]
theorem ord_inv (x : F) : ord v x⁻¹= -ord v x := by simp [ord]
theorem ord_div {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    ord v (x/y)=ord v x-ord v y := by
  rw [div_eq_mul_inv,ord_mul v hx (inv_ne_zero hy),ord_inv,sub_eq_add_neg]
theorem ord_pow {x : F} (hx : x ≠ 0) (n : ℕ) : ord v (x^n)=(n:ℝ)*ord v x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,ord_mul v (pow_ne_zero _ hx) hx,ih]; push_cast; ring

theorem sum_nonneg {x y : F} (hx : 0 ≤ ord v x) (hy : 0 ≤ ord v y) :
    0 ≤ ord v (x+y) := by
  apply WithTop.untop₀_nonneg.mpr
  exact v.map_le_add (WithTop.untop₀_nonneg.mp hx) (WithTop.untop₀_nonneg.mp hy)
theorem sub_nonneg {x y : F} (hx : 0 ≤ ord v x) (hy : 0 ≤ ord v y) :
    0 ≤ ord v (x-y) := by
  rw [sub_eq_add_neg]
  exact sum_nonneg v hx (by simpa using hy)
theorem nat_nonneg (n : ℕ) : 0 ≤ ord v (n:F) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact sum_nonneg v ih (by simp)

theorem sum_eq_left {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ord v x < ord v y) : ord v (x+y)=ord v x := by
  have hh : v x < v y := by rw [← finite_value v hx,← finite_value v hy]; exact_mod_cast h
  unfold ord
  rw [v.map_add_eq_of_lt_left hh]
theorem sum_eq_right {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ord v y < ord v x) : ord v (x+y)=ord v y := by
  rw [add_comm]; exact sum_eq_left v hy hx h
theorem sub_eq_left {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ord v x < ord v y) : ord v (x-y)=ord v x := by
  rw [sub_eq_add_neg]
  exact sum_eq_left v hx (neg_ne_zero.mpr hy) (by simpa using h)
theorem sub_eq_right {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ord v y < ord v x) : ord v (x-y)=ord v y := by
  rw [sub_eq_add_neg]
  simpa using sum_eq_right v hx (neg_ne_zero.mpr hy) (by simpa using h)

theorem nat_unit_product {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : ord v ((m*n:ℕ):F)=0) : ord v (m:F)=0 ∧ ord v (n:F)=0 := by
  rw [Nat.cast_mul,ord_mul v (by exact_mod_cast hm) (by exact_mod_cast hn)] at h
  have h1 := nat_nonneg v m
  have h2 := nat_nonneg v n
  constructor <;> linarith
end ArithCoh.Parshin.KummerStrictLoss.Valuation
