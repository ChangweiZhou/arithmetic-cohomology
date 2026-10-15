import RequestProject.Parshin.KummerStrictLoss.ValuationLaws
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.AbsoluteBudgetCorestriction.Newton
open KummerStrictLoss.Valuation
variable {F : Type*} [Field F] [CharZero F]
/-- Root valuation for X^3-A X+B=0 when ord(A)=ord(B)=N>0.
This proves the single Newton slope directly using an actual AddValuation. -/
theorem depressed_root_order (v : AddValuation F (WithTop ℝ)) (X A B : F) (N : ℝ)
    (hA : A ≠ 0) (hB : B ≠ 0) (hN : 0<N)
    (hordA : ord v A=N) (hordB : ord v B=N)
    (hroot : X^3-A*X+B=0) : 3*ord v X=N := by
  have hX : X ≠ 0 := by intro hz; simp [hz] at hroot; exact hB hroot
  have hmul := ord_mul v hA hX
  rw [hordA] at hmul
  have heq : X^3=A*X-B := by linear_combination hroot
  by_cases hx : ord v X ≤ 0
  · have hsmall : ord v (X^3)<ord v (A*X) := by rw [ord_pow v hX,hmul]; norm_num; linarith
    have hsub := sub_eq_left v (pow_ne_zero 3 hX) (mul_ne_zero hA hX) hsmall
    have hz : X^3-A*X= -B := by linear_combination hroot
    rw [hz,ord_neg,hordB,ord_pow v hX] at hsub
    norm_num at hsub
    linarith
  · have hlt : ord v B<ord v (A*X) := by rw [hordB,hmul]; linarith
    have hh := sub_eq_right v (mul_ne_zero hA hX) hB hlt
    rw [← heq,ord_pow v hX,hordB] at hh
    norm_num at hh
    exact hh

/-- Fractional root order forces cubic inertia for every completion containing
this root. The integral root valuation m and index e are explicit local inputs. -/
theorem cubic_inertia (N e m : ℤ) (h : 3*m=e*N) (hN : ¬ 3 ∣ N) : 3 ∣ e := by
  have hh : (3:ℤ) ∣ e*N := by rw [← h]; exact dvd_mul_right _ _
  exact ((Int.prime_three).dvd_mul.mp hh).resolve_right hN

theorem normalized_different (e d : ℝ) (he : 3 ≤ e) (hd : e-1 ≤ d) :
    (2/3)*e ≤ d := by linarith
end ArithCoh.Parshin.AbsoluteBudgetCorestriction.Newton
