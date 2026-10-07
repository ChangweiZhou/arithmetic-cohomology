module
public import RequestProject.Parshin.PrymOneNodeMetric.Limits
set_option autoImplicit false
set_option maxHeartbeats 2000000
@[expose] public section
noncomputable section
open scoped BigOperators ComplexOrder
open Filter Topology

namespace ArithCoh.Parshin.PrymBoundaryAnalytic

open PrymOneNodeMetric

/-- Real target-coordinate scales. Their geometric interpretation is external. -/
def targetScale {n : ℕ} (w : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun i => (w i : ℂ))

def scaleProduct {n : ℕ} (w : Fin n → ℝ) : ℝ := ∏ i, w i

theorem targetScale_det {n : ℕ} (w : Fin n → ℝ) :
    (targetScale w).det = (scaleProduct w : ℂ) := by
  simp [targetScale,scaleProduct,Matrix.det_diagonal]

theorem targetScale_conjTranspose {n : ℕ} (w : Fin n → ℝ) :
    (targetScale w).conjTranspose = targetScale w := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [targetScale,Matrix.conjTranspose_apply,Matrix.diagonal]
  · simp [targetScale,Matrix.conjTranspose_apply,Matrix.diagonal,hij,Ne.symm hij]

theorem scaleProduct_pos {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    0 < scaleProduct w := by
  exact Finset.prod_pos (fun i _ => hw i)

theorem targetScale_isUnit {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    IsUnit (targetScale w) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [targetScale_det]
  exact isUnit_iff_ne_zero.mpr (by
    exact_mod_cast (ne_of_gt (scaleProduct_pos w hw)))

theorem target_rescale_det {n : ℕ} (w : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℂ) :
    (targetScale w * Q * targetScale w).det.re = scaleProduct w ^ 2 * Q.det.re := by
  rw [Matrix.det_mul,Matrix.det_mul,targetScale_det]
  simp [Complex.mul_re]
  ring

/-- Exact covariance keeps the original, possibly nondiagonal source Gram
matrix. The target scale need not be invertible for this identity. -/
theorem weighted_quotient_identity {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℂ) (G D : Matrix (Fin m) (Fin m) ℂ)
    (w : Fin n → ℝ) (hD : IsUnit D) (hstar : D.conjTranspose = D) :
    quotientCometric (targetScale w * A * D) (D * G * D) =
      targetScale w * quotientCometric A G * targetScale w := by
  have hd := (Matrix.isUnit_iff_isUnit_det D).mp hD
  unfold quotientCometric
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul,hstar,targetScale_conjTranspose]
  calc
    _ = targetScale w * A * (D * D⁻¹) * G⁻¹ * (D⁻¹ * D) *
        A.conjTranspose * targetScale w := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [Matrix.mul_nonsing_inv D hd,Matrix.nonsing_inv_mul D hd]
      simp [Matrix.mul_assoc]

/-- Matrix limits imply the scaled determinant limit for arbitrary real
diagonal target scales. No determinant exponent is assumed. -/
theorem weighted_determinant_limit {X : Type*} {l : Filter X} {n m : ℕ}
    (A : X → Matrix (Fin n) (Fin m) ℂ) (G D : X → Matrix (Fin m) (Fin m) ℂ)
    (w : X → Fin n → ℝ) (Z : Matrix (Fin n) (Fin m) ℂ)
    (G₀ : Matrix (Fin m) (Fin m) ℂ)
    (hD : ∀ x, IsUnit (D x)) (hstar : ∀ x, (D x).conjTranspose = D x)
    (hA : Tendsto (fun x => targetScale (w x) * A x * D x) l (𝓝 Z))
    (hG : Tendsto (fun x => D x * G x * D x) l (𝓝 G₀)) (hunit : IsUnit G₀) :
    Tendsto (fun x => scaleProduct (w x) ^ 2 * (quotientCometric (A x) (G x)).det.re)
      l (𝓝 (quotientCometric Z G₀).det.re) := by
  have hq := quotientCometric_limit _ _ Z G₀ hA hG hunit
  have hd := (continuous_id.matrix_det.tendsto (quotientCometric Z G₀)).comp hq
  have hr := (Complex.continuous_re.tendsto _).comp hd
  simpa only [Function.comp_def,id_eq,
    weighted_quotient_identity _ _ _ _ (hD _) (hstar _),target_rescale_det] using hr

theorem weighted_leading_determinant_pos {n m : ℕ}
    (Z : Matrix (Fin n) (Fin m) ℂ) (G₀ : Matrix (Fin m) (Fin m) ℂ)
    (hG : G₀.PosDef) (s : Fin n → Fin m) (hs : IsUnit (Z.submatrix id s)) :
    0 < (quotientCometric Z G₀).det.re := by
  exact PrymIndependent.sourceCometricGram_det_re_pos Z G₀⁻¹ hG.inv
    (vecMul_injective_of_selected_minor Z s hs)

theorem weighted_quotient_norm_limit {X : Type*} {l : Filter X} {n : ℕ}
    (Q : X → Matrix (Fin n) (Fin n) ℂ) (k : X → ℝ) (c : ℝ)
    (hc : 0 < c) (hk : ∀ᶠ x in l, 0 < k x)
    (hdet : Tendsto (fun x => k x ^ 2 * (Q x).det.re) l (𝓝 c)) :
    Tendsto (fun x => determinantQuotientNorm (Q x) / k x) l
      (𝓝 ((Real.sqrt c)⁻¹)) := by
  have hs := (Real.continuous_sqrt.tendsto c).comp hdet
  have hi := hs.inv₀ (ne_of_gt (Real.sqrt_pos.2 hc))
  apply hi.congr'
  filter_upwards [hk] with x hx
  exact inverse_sqrt_scaled (k x) (Q x).det.re hx

theorem weighted_quotient_log_limit {X : Type*} {l : Filter X} {n : ℕ}
    (Q : X → Matrix (Fin n) (Fin n) ℂ) (k : X → ℝ) (c : ℝ)
    (hc : 0 < c) (hk : ∀ᶠ x in l, 0 < k x)
    (hdet : Tendsto (fun x => k x ^ 2 * (Q x).det.re) l (𝓝 c)) :
    Tendsto (fun x => Real.log (determinantQuotientNorm (Q x)) - Real.log (k x)) l
      (𝓝 (-(1/2)*Real.log c)) := by
  have hn := weighted_quotient_norm_limit Q k c hc hk hdet
  have hcp : 0 < (Real.sqrt c)⁻¹ := inv_pos.mpr (Real.sqrt_pos.2 hc)
  have hl := (Real.continuousAt_log (ne_of_gt hcp)).tendsto.comp hn
  have hev : ∀ᶠ x in l, 0 < determinantQuotientNorm (Q x) / k x :=
    hn.eventually (eventually_gt_nhds hcp)
  have heq : (fun x => Real.log (determinantQuotientNorm (Q x) / k x)) =ᶠ[l]
      (fun x => Real.log (determinantQuotientNorm (Q x)) - Real.log (k x)) := by
    filter_upwards [hev,hk] with x hx hxl
    have hnz : determinantQuotientNorm (Q x) ≠ 0 := by
      intro hz
      simp [hz] at hx
    exact Real.log_div hnz (ne_of_gt hxl)
  have hconst : Real.log ((Real.sqrt c)⁻¹) = -(1/2)*Real.log c := by
    rw [Real.log_inv,Real.log_sqrt hc.le]
    ring
  rw [hconst] at hl
  exact hl.congr' heq

/-- Analytic-input adapter. Positivity and all determinant/norm/logarithmic
asymptotics are derived from the actual normalized matrices and a unit selected
minor. Geometric construction of those matrices and their limits is external. -/
theorem weighted_metric_asymptotics {X : Type*} {l : Filter X} {n m : ℕ}
    (A : X → Matrix (Fin n) (Fin m) ℂ) (G D : X → Matrix (Fin m) (Fin m) ℂ)
    (w : X → Fin n → ℝ) (Z : Matrix (Fin n) (Fin m) ℂ)
    (G₀ : Matrix (Fin m) (Fin m) ℂ)
    (hD : ∀ x, IsUnit (D x)) (hstar : ∀ x, (D x).conjTranspose = D x)
    (hw : ∀ᶠ x in l, ∀ i, 0 < w x i)
    (hA : Tendsto (fun x => targetScale (w x) * A x * D x) l (𝓝 Z))
    (hG : Tendsto (fun x => D x * G x * D x) l (𝓝 G₀))
    (hpositive : G₀.PosDef) (s : Fin n → Fin m) (hs : IsUnit (Z.submatrix id s)) :
    let c := (quotientCometric Z G₀).det.re
    0 < c ∧
    Tendsto (fun x => scaleProduct (w x)^2 * (quotientCometric (A x) (G x)).det.re)
      l (𝓝 c) ∧
    Tendsto (fun x => determinantQuotientNorm (quotientCometric (A x) (G x)) /
      scaleProduct (w x)) l (𝓝 ((Real.sqrt c)⁻¹)) ∧
    Tendsto (fun x => Real.log (determinantQuotientNorm (quotientCometric (A x) (G x))) -
      Real.log (scaleProduct (w x))) l (𝓝 (-(1/2)*Real.log c)) := by
  dsimp only
  have hc := weighted_leading_determinant_pos Z G₀ hpositive s hs
  have hd := weighted_determinant_limit A G D w Z G₀ hD hstar hA hG hpositive.isUnit
  have hk : ∀ᶠ x in l, 0 < scaleProduct (w x) := by
    filter_upwards [hw] with x hx
    exact scaleProduct_pos _ hx
  exact ⟨hc,hd,weighted_quotient_norm_limit _ _ _ hc hk hd,
    weighted_quotient_log_limit _ _ _ hc hk hd⟩

end ArithCoh.Parshin.PrymBoundaryAnalytic
