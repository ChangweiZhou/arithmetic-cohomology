module
public import RequestProject.Parshin.Tangential.Chart
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.Tangential

def A (u v m n : ℤ) : ℤ := n*v^2-(m+2*n)*u^2
def B (u v m n : ℤ) : ℤ := n*v^2-(m-2*n)*u^2
def P (u v m n : ℤ) : ℤ := A u v m n*B u v m n
def G (m n : ℤ) : ℤ := n*(m^2-4*n^2)
def shape (s a : ℝ) : ℝ := (1-(a+2)*s^2)*(1-(a-2)*s^2)

theorem boundary_expansion (u v m n : ℤ) :
    P u v m n = n^2*v^4-2*m*n*u^2*v^2+(m^2-4*n^2)*u^4 := by unfold P A B; ring

theorem boundary_bidegree (u v m n l k : ℤ) :
    P (l*u) (l*v) (k*m) (k*n) = l^4*k^2*P u v m n := by unfold P A B; ring

theorem bad_divisor_degree (m n k : ℤ) : G (k*m) (k*n) = k^3*G m n := by unfold G; ring

theorem shape_bounds {s a : ℝ} (hs : |s| ≤ 1/4) (ha : |a| ≤ 1) :
    13/16 ≤ 1-(a+2)*s^2 ∧ 1-(a+2)*s^2 ≤ 1 ∧
    1 ≤ 1-(a-2)*s^2 ∧ 1-(a-2)*s^2 ≤ 19/16 ∧
    13/16 ≤ shape s a ∧ shape s a ≤ 19/16 := by
  obtain ⟨hal,hau⟩ := abs_le.mp ha
  have hs2 : s^2 ≤ 1/16 := by nlinarith [sq_abs s,abs_nonneg s]
  have hasl := mul_le_mul_of_nonneg_right hal (sq_nonneg s)
  have hasu := mul_le_mul_of_nonneg_right hau (sq_nonneg s)
  have hf0 : 13/16 ≤ 1-(a+2)*s^2 := by nlinarith
  have hf1 : 1-(a+2)*s^2 ≤ 1 := by nlinarith [sq_nonneg s]
  have hg0 : 1 ≤ 1-(a-2)*s^2 := by nlinarith [sq_nonneg s]
  have hg1 : 1-(a-2)*s^2 ≤ 19/16 := by nlinarith
  refine ⟨hf0,hf1,hg0,hg1,?_,?_⟩
  · unfold shape; nlinarith [mul_nonneg (show 0 ≤ 1-(a+2)*s^2 by linarith) (show 0 ≤ (1-(a-2)*s^2)-1 by linarith)]
  · unfold shape; nlinarith [mul_nonneg (show 0 ≤ 1-(1-(a+2)*s^2) by linarith) (show 0 ≤ 1-(a-2)*s^2 by linarith)]

theorem shape_log_bound {s a : ℝ} (hs : |s| ≤ 1/4) (ha : |a| ≤ 1) :
    |Real.log (shape s a)| ≤ Real.log 2 := by
  have h := shape_bounds hs ha
  have hp : 0 < shape s a := by linarith [h.2.2.2.2.1]
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 1/2) (show (1/2:ℝ) ≤ shape s a by linarith [h.2.2.2.2.1])
  have hu := Real.log_le_log hp (show shape s a ≤ 2 by linarith [h.2.2.2.2.2])
  norm_num [Real.log_div] at hl
  exact abs_le.mpr ⟨by linarith,hu⟩

theorem rational_shape {u v m n : ℤ} (hv : 0 < v) (hn : 0 < n) :
    (P u v m n:ℝ) = (n:ℝ)^2*(v:ℝ)^4*shape ((u:ℝ)/(v:ℝ)) ((m:ℝ)/(n:ℝ)) := by
  have hvR : (v:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hv)
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
  norm_num [P,A,B,shape]
  field_simp <;> ring

theorem boundary_log {u v m n : ℤ} (hv : 0 < v) (hn : 0 < n)
    (hs : |(u:ℝ)/(v:ℝ)| ≤ 1/4) (ha : |(m:ℝ)/(n:ℝ)| ≤ 1) :
    2*Real.log |(P u v m n:ℝ)| = 8*Real.log (v:ℝ)+4*Real.log (n:ℝ)+
      2*Real.log (shape ((u:ℝ)/(v:ℝ)) ((m:ℝ)/(n:ℝ))) := by
  have hvR : (0:ℝ) < v := by exact_mod_cast hv
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hp : 0 < shape ((u:ℝ)/(v:ℝ)) ((m:ℝ)/(n:ℝ)) := by have h := shape_bounds hs ha; linarith [h.2.2.2.2.1]
  rw [rational_shape hv hn,abs_of_pos (by positivity),Real.log_mul (by positivity) hp.ne',
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  norm_num; ring

theorem cost_log {m n : ℤ} (hn : 0 < n) (ha : |(m:ℝ)/(n:ℝ)| ≤ 1) :
    Real.log |(G m n:ℝ)| = 3*Real.log (n:ℝ)+Real.log (4-((m:ℝ)/(n:ℝ))^2) ∧
    3*Real.log (n:ℝ)+Real.log 3 ≤ Real.log |(G m n:ℝ)| ∧
    Real.log |(G m n:ℝ)| ≤ 3*Real.log (n:ℝ)+Real.log 4 := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hs2 : ((m:ℝ)/(n:ℝ))^2 ≤ 1 := by nlinarith [sq_abs ((m:ℝ)/(n:ℝ)),abs_nonneg ((m:ℝ)/(n:ℝ))]
  have ht : 0 < 4-((m:ℝ)/(n:ℝ))^2 := by linarith
  have hg : |(G m n:ℝ)| = (n:ℝ)^3*(4-((m:ℝ)/(n:ℝ))^2) := by
    have h : (G m n:ℝ) = -(n:ℝ)^3*(4-((m:ℝ)/(n:ℝ))^2) := by norm_num [G]; field_simp; ring
    rw [h,abs_mul,abs_neg,abs_of_pos (by positivity),abs_of_pos ht]
  have he : Real.log |(G m n:ℝ)| = 3*Real.log (n:ℝ)+Real.log (4-((m:ℝ)/(n:ℝ))^2) := by
    rw [hg,Real.log_mul (by positivity) ht.ne',Real.log_pow]; norm_num
  have hl := Real.log_le_log (by norm_num : (0:ℝ) < 3) (show 3 ≤ 4-((m:ℝ)/(n:ℝ))^2 by linarith)
  have hu := Real.log_le_log ht (show 4-((m:ℝ)/(n:ℝ))^2 ≤ 4 by nlinarith [sq_nonneg ((m:ℝ)/(n:ℝ))])
  exact ⟨he,by linarith,by linarith⟩

theorem denominator_height {m n : ℤ} (hn : 0 < n) (ha : |(m:ℝ)/(n:ℝ)| ≤ 1) :
    max |(m:ℝ)| (n:ℝ) = (n:ℝ) ∧ 0 ≤ Real.log (n:ℝ) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hm : |(m:ℝ)| ≤ (n:ℝ) := by rw [abs_div,abs_of_pos hnR] at ha; exact (div_le_one hnR).mp ha
  refine ⟨max_eq_right hm,Real.log_nonneg ?_⟩
  exact_mod_cast (show 1 ≤ n by omega)

theorem normal_proximity {u v : ℤ} (hu : u ≠ 0) (hv : 0 < v)
    (hs : |(u:ℝ)/(v:ℝ)| ≤ 1/4) :
    Real.log |((u:ℝ)/(v:ℝ))|⁻¹ = Real.log (v:ℝ)-Real.log |(u:ℝ)| ∧
    0 ≤ Real.log (v:ℝ)-Real.log |(u:ℝ)| := by
  have huR : (u:ℝ) ≠ 0 := by exact_mod_cast hu
  have hvR : (0:ℝ) < v := by exact_mod_cast hv
  have he : Real.log |((u:ℝ)/(v:ℝ))|⁻¹ = Real.log (v:ℝ)-Real.log |(u:ℝ)| := by
    rw [Real.log_inv,abs_div,abs_of_pos hvR,Real.log_div (abs_ne_zero.mpr huR) hvR.ne']; ring
  have hd : |(u:ℝ)| ≤ (v:ℝ) := by
    rw [abs_div,abs_of_pos hvR] at hs
    have h := (div_le_iff₀ hvR).mp hs; linarith
  have hl := Real.log_le_log (abs_pos.mpr huR) hd
  exact ⟨he,by linarith⟩
end ArithCoh.Parshin.Tangential
