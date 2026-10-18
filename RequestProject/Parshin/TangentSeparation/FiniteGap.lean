module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.TangentSeparation
open scoped BigOperators

/-- Finite weighted version of the averaged tangent-field mechanism, on an
actual real inner-product space. Isotropy and tangent constraints are explicit;
no canonical measure or curve is manufactured by this theorem. -/
theorem finite_projector_gap {I E : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : I → ℝ) (P : I → E →ₗ[ℝ] E) (v : I → E) (g : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hg : 0 < g)
    (hself : ∀ i x y, inner ℝ (P i x) y = inner ℝ x (P i y))
    (htan : ∀ i, P i (v i) = v i)
    (hiso : ∀ x, ∑ i, w i * ‖P i x‖^2 = ‖x‖^2/g) :
    ‖∑ i, w i • v i‖^2 ≤ (∑ i, w i * ‖v i‖^2)/g := by
  let m := ∑ i, w i • v i
  have hcross : (∑ i, w i * inner ℝ (v i) (P i m)) = ‖m‖^2 := by
    simp_rw [← hself, htan]
    simp_rw [← real_inner_smul_left]
    rw [← sum_inner]
    exact real_inner_self_eq_norm_sq _
  have hn : 0 ≤ ∑ i, w i * ‖v i - g • P i m‖^2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  have he : (∑ i, w i * ‖v i-g • P i m‖^2) =
      (∑ i, w i * ‖v i‖^2)-g*‖m‖^2 := by
    simp_rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    calc
      (∑ i, w i * (‖v i‖^2-2*(g*inner ℝ (v i) (P i m))+g^2*‖P i m‖^2)) =
          (∑ i, w i * ‖v i‖^2)-2*g*(∑ i, w i*inner ℝ (v i) (P i m))+
            g^2*(∑ i, w i*‖P i m‖^2) := by
        calc
          _ = ∑ i, (w i*‖v i‖^2-(2*g)*(w i*inner ℝ (v i) (P i m))+
            g^2*(w i*‖P i m‖^2)) := by apply Finset.sum_congr rfl; intro i _; ring
          _ = _ := by simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = _ := by rw [hcross, hiso]; field_simp; ring
  rw [he] at hn
  apply (le_div_iff₀ hg).mpr
  dsimp [m] at hn ⊢
  nlinarith

/-- Variance-to-energy consumer, keeping the variance identity explicit. -/
theorem retained_energy (N meanSquare energy g : ℝ)
    (hmean : meanSquare ≤ N/g) (hvariance : energy = N-meanSquare) :
    (1-1/g)*N ≤ energy := by
  have he : (1-1/g)*N = N-N/g := by ring
  rw [he, hvariance]
  linarith

theorem genus_three_retained_energy (N meanSquare energy : ℝ)
    (hmean : meanSquare ≤ N/3) (hvariance : energy = N-meanSquare) :
    (2/3)*N ≤ energy := by linarith

theorem genus_three_sharpness (a : ℝ) :
    a/3-a/9 = (2/3)*(a/3) := by ring

/-- Exact finite variance formula, with weights summing to one. -/
theorem finite_variance {I E : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : I → ℝ) (v : I → E) (hw : ∑ i, w i = 1) :
    (1/2:ℝ)*(∑ i, ∑ j, w i*w j*‖v i-v j‖^2) =
      (∑ i, w i*‖v i‖^2)-‖∑ i, w i • v i‖^2 := by
  have hc : (∑ i, ∑ j, w i*w j*inner ℝ (v i) (v j)) =
      ‖∑ i, w i • v i‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    simp_rw [mul_assoc]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_comm (v i) (v j)]
  have hl : (∑ i, ∑ j, w i*w j*‖v i‖^2) = ∑ i, w i*‖v i‖^2 := by
    simp_rw [mul_right_comm (w _) (w _) _, ← Finset.mul_sum, hw, mul_one]
  have hr : (∑ i, ∑ j, w i*w j*‖v j‖^2) = ∑ j, w j*‖v j‖^2 := by
    rw [Finset.sum_comm]
    simp_rw [mul_comm (w _) (w _)]
    exact hl
  have he : (∑ i, ∑ j, w i*w j*‖v i-v j‖^2) =
      (∑ i, ∑ j, w i*w j*‖v i‖^2)-
      2*(∑ i, ∑ j, w i*w j*inner ℝ (v i) (v j))+
      (∑ i, ∑ j, w i*w j*‖v j‖^2) := by
    simp_rw [norm_sub_sq_real, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    congr 2
    simp_rw [mul_left_comm (w _*w _) 2 _, ← Finset.mul_sum]
  rw [he, hl, hr, hc]
  ring

/-- The finite weighted good mechanism, without an assumed variance identity. -/
theorem finite_genus_three_difference_gap {I E : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : I → ℝ) (P : I → E →ₗ[ℝ] E) (v : I → E)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hself : ∀ i x y, inner ℝ (P i x) y = inner ℝ x (P i y))
    (htan : ∀ i, P i (v i) = v i)
    (hiso : ∀ x, ∑ i, w i*‖P i x‖^2 = ‖x‖^2/3) :
    (2/3:ℝ)*(∑ i, w i*‖v i‖^2) ≤
      (1/2:ℝ)*(∑ i, ∑ j, w i*w j*‖v i-v j‖^2) := by
  exact genus_three_retained_energy _ _ _
    (finite_projector_gap w P v 3 hw (by norm_num) hself htan hiso)
    (finite_variance w v hsum)

end ArithCoh.Parshin.TangentSeparation
