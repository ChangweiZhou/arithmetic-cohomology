module
public import RequestProject.Parshin.AllPrime.Comparison
public import RequestProject.Parshin.AllPrime.Compact
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators ComplexOrder
namespace ArithCoh.Parshin.AllPrime
open ArithCoh.Parshin.K4Pencil

def tailConstant (C : ℝ) := 12/7*(C-Real.log 10)-6*Real.log (2*Real.pi)
def compactConstant (C m : ℝ) :=
  4/3*(C-Real.log compactMargin)-6*Real.log m+12*Real.log (2*Real.pi)

theorem rational_tail_height {u v h J : ℝ} {l : Fin 6 → ℝ}
    {A E : Matrix (Fin 3) (Fin 3) ℂ}
    (ht : 1 < u/v) (hl : ∀ i, Real.log (u/v)/2 ≤ l i)
    (hA : 1/2 ≤ Complex.normSq A.det) (hE : E.PosSemidef)
    (hh : h = 3*Real.log u-J-1/2*Real.log (collarGram l A+E).det.re) :
    h ≤ 3*Real.log u-3/2*Real.log (Real.log (u/v))-3/2*Real.log (2*Real.pi)-J := by
  have hlog := Real.log_pos ht
  have hg := collar_gram_bound hlog.le hl hA hE
  have h := Real.log_le_log (by positivity : 0 < (2*Real.pi)^3*(Real.log (u/v))^3) hg
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at h
  norm_num at h
  linarith

theorem tail_discriminant {u v Δ C : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ht : 1024 ≤ u/v) (hcomparison : |Δ-Real.log (|boundary u v|)| ≤ C) :
    21*Real.log u+6*Real.log v+Real.log 10-C ≤ Δ := by
  have h := (abs_le.mp hcomparison).1
  have hg := tail_boundary_log hu hv ht
  rw [abs_of_pos (tail_boundary_positive hu hv ht)] at h
  linarith

theorem rational_tail_closing {u v h e Δ δ J C : ℝ}
    (hN : noether 3 h e Δ δ)
    (hH : h ≤ 3*Real.log u-3/2*Real.log (Real.log (u/v))-3/2*Real.log (2*Real.pi)-J)
    (hD : 21*Real.log u+6*Real.log v+Real.log 10-C ≤ Δ) :
    e ≤ 5/7*Δ-δ-72/7*Real.log v-18*Real.log (Real.log (u/v))-12*J+tailConstant C := by
  unfold noether at hN
  unfold tailConstant
  linarith

theorem rational_tail_bound {u v h e Δ δ J C : ℝ} {l : Fin 6 → ℝ}
    {A E : Matrix (Fin 3) (Fin 3) ℂ}
    (hu : 0 < u) (hv : 0 < v) (ht : 1024 ≤ u/v)
    (hN : noether 3 h e Δ δ) (hl : ∀ i, Real.log (u/v)/2 ≤ l i)
    (hA : 1/2 ≤ Complex.normSq A.det) (hE : E.PosSemidef)
    (hh : h = 3*Real.log u-J-1/2*Real.log (collarGram l A+E).det.re)
    (hcomparison : |Δ-Real.log (|boundary u v|)| ≤ C) :
    e ≤ 5/7*Δ-δ-72/7*Real.log v-18*Real.log (Real.log (u/v))-12*J+tailConstant C := by
  exact rational_tail_closing hN
    (rational_tail_height (by linarith : 1 < u/v) hl hA hE hh)
    (tail_discriminant hu hv ht hcomparison)

theorem compact_height {v h J G m : ℝ} (hm : 0 < m) (hG : m ≤ G)
    (hh : h = 3*Real.log v-J-1/2*Real.log G) :
    h ≤ 3*Real.log v-1/2*Real.log m-J := by
  linarith [Real.log_le_log hm hG]

theorem compact_discriminant {u v Δ C : ℝ} (hv : 0 < v)
    (h0 : 0 ≤ u/v) (h1 : u/v ≤ 1)
    (hcomparison : |Δ-Real.log (|boundary u v|)| ≤ C) :
    27*Real.log v+Real.log compactMargin-C ≤ Δ := by
  have h := (abs_le.mp hcomparison).1
  linarith [compact_boundary_log hv h0 h1]

theorem compact_closing {v h e Δ δ J C m : ℝ}
    (hN : noether 3 h e Δ δ)
    (hH : h ≤ 3*Real.log v-1/2*Real.log m-J)
    (hD : 27*Real.log v+Real.log compactMargin-C ≤ Δ) :
    e ≤ 1/3*Δ-δ-12*J+compactConstant C m := by
  unfold noether at hN
  unfold compactConstant
  linarith

theorem compact_chart_bound {u v h e Δ δ J C G m : ℝ}
    (hv : 0 < v) (h0 : 0 ≤ u/v) (h1 : u/v ≤ 1)
    (hN : noether 3 h e Δ δ) (hm : 0 < m) (hG : m ≤ G)
    (hh : h = 3*Real.log v-J-1/2*Real.log G)
    (hcomparison : |Δ-Real.log (|boundary u v|)| ≤ C) :
    e ≤ 1/3*Δ-δ-12*J+compactConstant C m :=
  compact_closing hN (compact_height hm hG hh) (compact_discriminant hv h0 h1 hcomparison)

theorem compact_unsigned {e Δ δ J K mδ : ℝ}
    (h : e ≤ 1/3*Δ-δ-12*J+K) (hδ : mδ ≤ δ) (hJ : 0 ≤ J) :
    e ≤ 1/3*Δ+(K-mδ) := by linarith

theorem frame_height_transition {u v G J : ℝ} (hu : 0 < u) (hv : 0 < v) (hG : 0 < G) :
    3*Real.log u-J-1/2*Real.log ((u/v)^6*G) = 3*Real.log v-J-1/2*Real.log G := by
  rw [Real.log_mul (by positivity) (ne_of_gt hG),Real.log_pow,
    Real.log_div (ne_of_gt hu) (ne_of_gt hv)]
  norm_num
  ring

def slope (θ : ℝ) := 36/(21+6*θ)-1

theorem slope_formula {θ : ℝ} (hθ : 0 ≤ θ) : slope θ = (15-6*θ)/(21+6*θ) := by
  have h : 21+6*θ ≠ 0 := by linarith
  unfold slope
  field_simp
  <;> ring

theorem slope_endpoints : slope 0 = 5/7 ∧ slope 1 = 1/3 := by norm_num [slope]

theorem slope_strictAnti : StrictAntiOn slope (Set.Ici 0) := by
  intro x hx y hy hxy
  unfold slope
  have hx0 : 0 < 21+6*x := by simp only [Set.mem_Ici] at hx; linarith
  have hy0 : 0 < 21+6*y := by simp only [Set.mem_Ici] at hy; linarith
  have h := div_lt_div_of_pos_left (by norm_num : (0:ℝ) < 36) hx0 (by linarith : 21+6*x < 21+6*y)
  linarith

theorem interpolating_closing {u v θ h e Δ δ J C : ℝ} (hθ : 0 ≤ θ)
    (hN : noether 3 h e Δ δ) (hv : Real.log v = θ*Real.log u)
    (hH : h ≤ 3*Real.log u-3/2*Real.log (Real.log (u/v))-3/2*Real.log (2*Real.pi)-J)
    (hD : 21*Real.log u+6*Real.log v+Real.log 10-C ≤ Δ) :
    e ≤ slope θ*Δ-δ-18*Real.log (Real.log (u/v))-12*J+
      36*(C-Real.log 10)/(21+6*θ)-6*Real.log (2*Real.pi) := by
  rw [hv] at hD
  have hp : 0 < 21+6*θ := by linarith
  unfold noether at hN
  unfold slope
  apply (mul_le_mul_iff_of_pos_right hp).mp
  field_simp
  nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hH)]
end ArithCoh.Parshin.AllPrime
