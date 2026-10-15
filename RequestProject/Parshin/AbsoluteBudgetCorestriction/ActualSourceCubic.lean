import RequestProject.Parshin.AbsoluteBudgetCorestriction.NewtonCubic
import RequestProject.Parshin.AbsoluteBudgetCorestriction.SquareWitness
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.AbsoluteBudgetCorestriction.Source
open KummerStrictLoss.Valuation
variable {F : Type*} [Field F] [CharZero F]

theorem shifted_actual_root (z w : F)
    (hroot : z^3+w*z^2+144*z+16*w=0) :
    (z+w/3)^3-((w^2-432)/3)*(z+w/3)+(2*w/27)*(w^2-432)=0 := by
  have hh := Squares.depressed_cubic (z+w/3) w
  have hz : z+w/3-w/3=z := by ring
  rw [hz] at hh
  linear_combination hroot-hh

/-- Actual source cubic at a tame cusp: only the rational units 2,3, the
primitive parameter w and the order of the cusp polynomial are supplied. -/
theorem actual_cusp_root_order (v : AddValuation F (WithTop ℝ)) (z w : F) (N : ℝ)
    (hw : w ≠ 0) (hdelta : w^2-432 ≠ 0) (hN : 0<N)
    (h2 : ord v (2:F)=0) (h3 : ord v (3:F)=0) (hunit : ord v w=0)
    (hord : ord v (w^2-432)=N)
    (hroot : z^3+w*z^2+144*z+16*w=0) : 3*ord v (z+w/3)=N := by
  have hn2 : (2:F) ≠ 0 := by norm_num
  have hn3 : (3:F) ≠ 0 := by norm_num
  have hn27 : (27:F) ≠ 0 := by norm_num
  have h27 : ord v (27:F)=0 := by
    have heq : (27:F)=(3:F)^3 := by norm_num
    rw [heq,ord_pow v hn3,h3]; ring
  have h2w : ord v (2*w)=0 := by rw [ord_mul v hn2 hw,h2,hunit]; ring
  apply Newton.depressed_root_order v (z+w/3) ((w^2-432)/3) ((2*w/27)*(w^2-432)) N
    (div_ne_zero hdelta hn3) (mul_ne_zero (div_ne_zero (mul_ne_zero hn2 hw) hn27) hdelta) hN
  · rw [ord_div v hdelta hn3,hord,h3]; ring
  · rw [ord_mul v (div_ne_zero (mul_ne_zero hn2 hw) hn27) hdelta,
      ord_div v (mul_ne_zero hn2 hw) hn27,h2w,h27,hord]; ring
  · exact shifted_actual_root z w hroot

/-- Positive cusp order itself forces w to be a unit; no separate primitive
parameter-unit assumption is needed for this local Newton calculation. -/
theorem tame_source_cusp_order (v : AddValuation F (WithTop ℝ)) (z w : F) (N : ℝ)
    (hN : 0<N) (h2 : ord v (2:F)=0) (h3 : ord v (3:F)=0)
    (hord : ord v (w^2-432)=N) (hroot : z^3+w*z^2+144*z+16*w=0) :
    3*ord v (z+w/3)=N := by
  have hn2 : (2:F) ≠ 0 := by norm_num
  have hn3 : (3:F) ≠ 0 := by norm_num
  have hn432 : (432:F) ≠ 0 := by norm_num
  have h432 : ord v (432:F)=0 := by
    have hh : (432:F)=(2:F)^4*(3:F)^3 := by norm_num
    rw [hh,ord_mul v (pow_ne_zero _ hn2) (pow_ne_zero _ hn3),ord_pow v hn2,
      ord_pow v hn3,h2,h3]
    ring
  have hw : w ≠ 0 := by
    intro hz
    simp only [hz,zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_sub,ord_neg] at hord
    rw [h432] at hord
    linarith
  have hd : w^2-432 ≠ 0 := by
    intro hz
    rw [hz,ord_zero] at hord
    linarith
  have hh := sum_eq_right v hd hn432 (by rw [h432,hord]; exact hN)
  have heq : w^2-432+432=w^2 := by ring
  rw [heq,ord_pow v hw,h432] at hh
  have hunit : ord v w=0 := by norm_num at hh; linarith
  exact actual_cusp_root_order v z w N hw hd hN h2 h3 hunit hord hroot

/-- Passing from normalized root order to an integral completion valuation
is enough to force the actual ramification-index divisibility. -/
theorem completion_cubic_inertia (rootOrder : ℝ) (N m : ℤ) (e : ℕ)
    (he : 0<e) (horder : 3*rootOrder=(N:ℝ))
    (hintegral : rootOrder=(m:ℝ)/(e:ℝ)) (hN : ¬ 3 ∣ N) : 3 ∣ e := by
  have he0 : (e:ℝ) ≠ 0 := by exact_mod_cast he.ne'
  have hm : (3:ℝ)*m=(e:ℝ)*N := by rw [hintegral] at horder; field_simp at horder; linarith
  have hi : (3:ℤ)*m=(e:ℤ)*N := by exact_mod_cast hm
  have hd := Newton.cubic_inertia N (e:ℤ) m hi hN
  exact_mod_cast hd
end ArithCoh.Parshin.AbsoluteBudgetCorestriction.Source
