import RequestProject.Parshin.HodgePatch.C3Branches
import RequestProject.Parshin.HodgePatch.GramIntegral
import RequestProject.Parshin.HodgePatch.C3Arithmetic
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators
open MeasureTheory

namespace ArithCoh.Parshin.HodgePatch

/-- Actual adjunction residue coefficient functions on the affine equation. -/
def c3Residues (x y : ℂ) (i : Fin 3) : ℂ := ![x,y,1] i / c3Fy x y

theorem residue_evaluation_det (xp xm x0 yp ym y0 : ℂ)
    (hp : c3Fy xp yp ≠ 0) (hm : c3Fy xm ym ≠ 0) (h0 : c3Fy x0 y0 ≠ 0) :
    (evaluationMatrix (fun (i : Fin 3) (p : ℂ × ℂ) => c3Residues p.1 p.2 i)
      ![(xp,yp),(xm,ym),(x0,y0)]).det =
      -((xp-xm)*y0+yp*(xm-x0)+ym*(x0-xp))/(c3Fy xp yp*c3Fy xm ym*c3Fy x0 y0) := by
  simp [Matrix.det_fin_three, evaluationMatrix, c3Residues]
  field_simp [hp, hm, h0]
  ring

/-- The uniform residue determinant separation is produced from the quartic
coordinates and its proved derivative bounds, not supplied as a metric input. -/
theorem c3_residue_det_lower {a : ℝ} {xp xm x0 yp ym y0 : ℂ}
    (ha : 21/25 ≤ a) (hb : a ≤ 43/50)
    (hxp : ‖xp-Complex.I‖ ≤ 1/10) (hxm : ‖xm+Complex.I‖ ≤ 1/10)
    (hx0 : ‖x0‖ ≤ 9/200) (hyp : ‖yp‖ ≤ 3/100) (hym : ‖ym‖ ≤ 3/100)
    (hy0 : ‖y0-(a:ℂ)‖ ≤ 2/25) :
    1/680 < ‖(evaluationMatrix (fun (i : Fin 3) (p : ℂ × ℂ) => c3Residues p.1 p.2 i)
      ![(xp,yp),(xm,ym),(x0,y0)]).det‖ := by
  have he : Complex.I+(xp-Complex.I) = xp := by ring
  have hp := c3_plus_Fy_ne hxp hyp
  have hpBound := c3_plus_Fy_bound hxp hyp
  rw [he] at hp hpBound
  have hm := c3_minus_Fy_ne hxm hym
  have hmBound := c3_minus_Fy_bound hxm hym
  have h0 := c3_center_Fy_ne ha hb hx0 hy0
  have h0Bound := c3_center_Fy_bound ha hb hx0 hy0
  have hnum := evaluation_det_lower ha hb hxp hxm hx0 hyp hym hy0
  rw [residue_evaluation_det xp xm x0 yp ym y0 hp hm h0, norm_div, norm_neg]
  have hprodPos : 0 < ‖c3Fy xp yp*c3Fy xm ym*c3Fy x0 y0‖ := by
    exact norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero hp hm) h0)
  apply (lt_div_iff₀ hprodPos).mpr
  have hprod : ‖c3Fy xp yp*c3Fy xm ym*c3Fy x0 y0‖ ≤ 5*5*34 := by
    simp only [norm_mul]
    gcongr
  nlinarith

/-- The product-space patch estimate already suffices with just one box.
The remaining geometric input is to realize such a measured patch in the
actual compact curve's Hodge integral. -/
theorem c3_integralGram_single_patch {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : Fin 3 → X → ℂ)
    (hf : ∀ i j, Integrable (fun x => star (f i x)*f j x) μ)
    (s : Set (Fin 3 → X)) (hs : MeasurableSet s)
    (hdet : ∀ x ∈ s, (1:ℝ)/680 ≤ ‖(evaluationMatrix f x).det‖)
    (harea : 27*((1:ℝ)/10)^4*((9:ℝ)/200)^2 ≤
      (Measure.pi (fun _ : Fin 3 => μ)).real s) :
    c3GramLower/6 ≤ (integralGram μ f).det.re := by
  have h := gram_lower_from_product_patch μ f hf s hs (by norm_num : (0:ℝ) ≤ 1/680) hdet
  norm_num [Fintype.card_perm] at h
  have hm : (1/680:ℝ)^2*(27*(1/10)^4*(9/200)^2) ≤
      (1/680)^2*(Measure.pi (fun _ : Fin 3 => μ)).real s := by gcongr
  unfold c3GramLower
  nlinarith

/-- Composition of actual integral Gram control with the standard arithmetic
inputs. This is not a producer of the stable model or integral Hodge basis. -/
theorem c3_bmy_from_integral_patch {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : Fin 3 → X → ℂ)
    (hf : ∀ i j, Integrable (fun x => star (f i x)*f j x) μ)
    (s : Set (Fin 3 → X)) (hs : MeasurableSet s)
    (hdet : ∀ x ∈ s, (1:ℝ)/680 ≤ ‖(evaluationMatrix f x).det‖)
    (harea : 27*((1:ℝ)/10)^4*((9:ℝ)/200)^2 ≤
      (Measure.pi (fun _ : Fin 3 => μ)).real s)
    {h W D δ : ℝ}
    (hh : h = -(1/2)*Real.log (integralGram μ f).det.re)
    (hD : Real.log (c3NodeInteger:ℝ) ≤ D)
    (hNoether : 12*h = W+D+δ-12*Real.log (2*Real.pi))
    (hWilms : -6*Real.log (2*Real.pi^4) < δ) : W < 3*D :=
  c3_bmy_of_single_patch (c3_integralGram_single_patch μ f hf s hs hdet harea)
    hh hD hNoether hWilms

/-- The measured patch is defined by actual coordinate discs on the affine
plane. Identifying its measure inside the compact curve is a separate bridge. -/
def c3PatchProduct (a : ℝ) : Set (Fin 3 → ℂ × ℂ) :=
  {p | ‖(p 0).1-Complex.I‖ ≤ 1/10 ∧ ‖(p 1).1+Complex.I‖ ≤ 1/10 ∧
       ‖(p 2).1‖ ≤ 9/200 ∧ ‖(p 0).2‖ ≤ 3/100 ∧ ‖(p 1).2‖ ≤ 3/100 ∧
       ‖(p 2).2-(a:ℂ)‖ ≤ 2/25}

theorem measurableSet_c3PatchProduct (a : ℝ) : MeasurableSet (c3PatchProduct a) := by
  unfold c3PatchProduct
  measurability

/-- The determinant hypothesis in the generic patch theorem is discharged for
actual quartic residue coefficients on the explicitly defined coordinate patch. -/
theorem c3_coordinateGram_lower (μ : Measure (ℂ × ℂ)) [IsFiniteMeasure μ]
    {a : ℝ} (ha : 21/25 ≤ a) (hb : a ≤ 43/50)
    (hf : ∀ i j : Fin 3, Integrable (fun p => star (c3Residues p.1 p.2 i)*
      c3Residues p.1 p.2 j) μ)
    (harea : 27*((1:ℝ)/10)^4*((9:ℝ)/200)^2 ≤
      (Measure.pi (fun _ : Fin 3 => μ)).real (c3PatchProduct a)) :
    c3GramLower/6 ≤ (integralGram μ (fun i p => c3Residues p.1 p.2 i)).det.re := by
  apply c3_integralGram_single_patch μ _ hf (c3PatchProduct a)
    (measurableSet_c3PatchProduct a) ?_ harea
  intro p hp
  obtain ⟨hxp, hxm, hx0, hyp, hym, hy0⟩ := hp
  have h := c3_residue_det_lower ha hb hxp hxm hx0 hyp hym hy0
  have he : ![p 0,p 1,p 2] = p := by funext i; fin_cases i <;> rfl
  rw [he] at h
  exact h.le

end ArithCoh.Parshin.HodgePatch
