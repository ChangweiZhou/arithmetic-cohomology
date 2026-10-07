import RequestProject.Parshin.PrymSeparating.AnalyticVanishing
import RequestProject.Parshin.PrymM3.CompactType
import RequestProject.Parshin.PrymBoundaryAnalytic.WeightedLimits
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace ArithCoh.Parshin.PrymSeparating

/-- The associated-graded multiplication retains precisely equal weights. -/
def gradedLeading {n m : ℕ} (wF : Fin n → ℝ) (wE : Fin m → ℝ)
    (A₀ : Matrix (Fin n) (Fin m) ℂ) : Matrix (Fin n) (Fin m) ℂ :=
  fun i j => if wF i=wE j then A₀ i j else 0

/-- Normalized multiplication limit proved from actual analytic entry germs,
filtration compatibility at the central fibre and a plumbing path. The final
weighted matrix limit is a conclusion, not a hypothesis. -/
theorem analytic_graded_matrix_limit {X : Type*} {l : Filter X} {n m : ℕ}
    (A : ℂ → Matrix (Fin n) (Fin m) ℂ) (wF : Fin n → ℝ) (wE : Fin m → ℝ)
    (hA : ∀ i j, AnalyticAt ℂ (fun z => A z i j) 0)
    (hfiltered : ∀ i j, wE j < wF i → A 0 i j=0)
    (z : X → ℂ) (L : X → ℝ) (hL : Tendsto L l atTop)
    (hz : Tendsto z l (𝓝 0))
    (hnorm : ∀ᶠ x in l, ‖z x‖=Real.exp (-L x)) :
    Tendsto (fun x => fun i j =>
      (Real.rpow (L x) (wF i-wE j) : ℂ)*A (z x) i j) l
      (𝓝 (gradedLeading wF wE (A 0))) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  by_cases he : wF i=wE j
  · simpa [gradedLeading,he] using (hA i j).continuousAt.tendsto.comp hz
  · by_cases hl : wE j < wF i
    · simpa [gradedLeading,he,one_mul] using
        analytic_weighted_vanishing (fun z => A z i j) (hA i j)
          (hfiltered i j hl) z L 1 (wF i-wE j) zero_lt_one hL hz
          (hnorm.mono (fun x hx => by simpa using hx))
    · have hd : 0 < wE j-wF i := by
        have hlt : wF i < wE j := lt_of_le_of_ne (le_of_not_gt hl) he
        linarith
      have hr := (tendsto_rpow_neg_atTop hd).comp hL
      have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hr
      have ht := hc.mul ((hA i j).continuousAt.tendsto.comp hz)
      simpa [gradedLeading,he,neg_sub] using ht

/-- Covariance with the actual diagonal source/target scaling matrices. -/
theorem weighted_product_entries {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ)
    (wF : Fin n → ℝ) (wE : Fin m → ℝ) (L : ℝ) (hL : 0 < L) :
    PrymBoundaryAnalytic.targetScale (fun i => L^(wF i))*A*
      PrymBoundaryAnalytic.targetScale (fun j => L^(-wE j)) =
      fun i j => (Real.rpow L (wF i-wE j) : ℂ)*A i j := by
  ext i j
  simp only [PrymBoundaryAnalytic.targetScale,Matrix.diagonal_mul,Matrix.mul_diagonal]
  rw [mul_right_comm,←Complex.ofReal_mul,←Real.rpow_add hL]
  simp only [sub_eq_add_neg]
  rfl

/-- Matrix-level rescaling limit, for arbitrary ranks and real weights. -/
theorem analytic_rescaled_matrix_limit {X : Type*} {l : Filter X} {n m : ℕ}
    (A : ℂ → Matrix (Fin n) (Fin m) ℂ) (wF : Fin n → ℝ) (wE : Fin m → ℝ)
    (hA : ∀ i j, AnalyticAt ℂ (fun z => A z i j) 0)
    (hfiltered : ∀ i j, wE j < wF i → A 0 i j=0)
    (z : X → ℂ) (L : X → ℝ) (hL : Tendsto L l atTop)
    (hz : Tendsto z l (𝓝 0))
    (hnorm : ∀ᶠ x in l, ‖z x‖=Real.exp (-L x)) :
    Tendsto (fun x => PrymBoundaryAnalytic.targetScale (fun i => (L x)^(wF i)) *
      A (z x) * PrymBoundaryAnalytic.targetScale (fun j => (L x)^(-wE j))) l
      (𝓝 (gradedLeading wF wE (A 0))) := by
  apply (analytic_graded_matrix_limit A wF wE hA hfiltered z L hL hz hnorm).congr'
  filter_upwards [hL.eventually (eventually_gt_atTop (0:ℝ))] with x hx
  exact (weighted_product_entries (A (z x)) wF wE (L x) hx).symm

def separatingTargetWeights : Fin 6 → ℝ := ![0,0,0,0,1/2,1]

/-- The six central products prove the selected leading determinant,
including removal of all lower-filtration coefficients. -/
theorem separating_selected_leading (a e h : ℂ) (s p : Fin 3 → ℂ) :
    gradedLeading separatingTargetWeights separatingTargetWeights
      (ArithCoh.Parshin.PrymM3.compactProductMatrix a e h s p) =
      Matrix.diagonal ![1,1,1,1,a,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gradedLeading,separatingTargetWeights,
      ArithCoh.Parshin.PrymM3.compactProductMatrix,Matrix.diagonal]

theorem separating_selected_leading_det (a e h : ℂ) (s p : Fin 3 → ℂ) :
    (gradedLeading separatingTargetWeights separatingTargetWeights
      (ArithCoh.Parshin.PrymM3.compactProductMatrix a e h s p)).det=a := by
  rw [separating_selected_leading]
  simp [Matrix.det_diagonal,Fin.prod_univ_succ]

/-- For an analytic six-product family with the stated central coordinates,
the leading unit minor is proved from those coordinates. -/
theorem separating_six_product_limit {X : Type*} {l : Filter X}
    (A : ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (hA : ∀ i j, AnalyticAt ℂ (fun z => A z i j) 0)
    (a e h : ℂ) (s p : Fin 3 → ℂ)
    (hcentral : A 0=ArithCoh.Parshin.PrymM3.compactProductMatrix a e h s p)
    (z : X → ℂ) (L : X → ℝ) (hL : Tendsto L l atTop)
    (hz : Tendsto z l (𝓝 0)) (hnorm : ∀ᶠ x in l, ‖z x‖=Real.exp (-L x)) :
    Tendsto (fun x => PrymBoundaryAnalytic.targetScale
      (fun i => (L x)^(separatingTargetWeights i)) * A (z x) *
      PrymBoundaryAnalytic.targetScale (fun j => (L x)^(-separatingTargetWeights j))) l
      (𝓝 (Matrix.diagonal ![1,1,1,1,a,1])) := by
  have hf : ∀ i j, separatingTargetWeights j < separatingTargetWeights i → A 0 i j=0 := by
    rw [hcentral]
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [separatingTargetWeights,ArithCoh.Parshin.PrymM3.compactProductMatrix]
  have ht := analytic_rescaled_matrix_limit A separatingTargetWeights separatingTargetWeights
    hA hf z L hL hz hnorm
  simpa only [hcentral,separating_selected_leading] using ht

end ArithCoh.Parshin.PrymSeparating
