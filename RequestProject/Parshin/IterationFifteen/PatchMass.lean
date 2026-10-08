import RequestProject.Parshin.IterationFifteen.ConditionalBudget
import RequestProject.Parshin.HodgePatch.GramIntegral

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace ArithCoh.Parshin.IterationFifteen
open IterationThirteen HodgePatch

variable {R : Type*} [CommRing R]
def outerEquation (e x z : R) : R :=
  x^4+1+x^2*z^2-e*x*z*(x+1)-e^2*x*z^2+e^4*z^4
def innerEquation (e u z : R) : R :=
  z^4+1+u^2*z^2-e*u*z*(z+1)-e^2*u^2*z+e^4*u^4

theorem actual_outer_chart {K : Type*} [Field K] (e x z : K) (he : e≠0) :
    smoothing (e⁻¹^2) x (e*z) 1=outerEquation e x z := by
  unfold smoothing node outerEquation
  field_simp
  ring

theorem actual_inner_chart {K : Type*} [Field K] (e u z : K) (he : e≠0) :
    smoothing (e⁻¹^2) (e*u) z 1=innerEquation e u z := by
  unfold smoothing node innerEquation
  field_simp
  ring

theorem outer_scaled_actual_gradient {K : Type*} [Field K] (e x z : K) (he : e≠0) :
    e*smoothingDy (e⁻¹^2) x (e*z) 1=
      2*x^2*z-e*x*(x+1)-2*e^2*x*z+4*e^4*z^3 := by
  unfold smoothingDy nodeDy
  field_simp
  all_goals ring

theorem inner_actual_gradient {K : Type*} [Field K] (e u z : K) (he : e≠0) :
    smoothingDy (e⁻¹^2) (e*u) z 1=4*z^3-e*u*(e*u+2*z+1)+2*u^2*z := by
  unfold smoothingDy nodeDy
  field_simp
  all_goals ring

def pencilResidues (t : ℝ) (i : Fin 3) (p : ℂ × ℂ) : ℂ :=
  ![p.1,p.2,1] i/smoothingDy (t:ℂ) p.1 p.2 1

/-- Measured three-patch consumer of the six-permutation area estimate.
The finite measure must be constructed from the analytic graph patches;
it is not asserted to be a global affine-plane or compact Hodge measure. -/
theorem six_patch_gram {X : Type*} [MeasurableSpace X]
    (mu : Measure X) [IsFiniteMeasure mu] (f : Fin 3 → X → ℂ)
    (hf : ∀ i j, Integrable (fun x => star (f i x)*f j x) mu)
    (s : Set (Fin 3 → X)) (hs : MeasurableSet s) (e : ℝ) (he : 0≤e)
    (harea : 6*Real.pi^3*(1/100:ℝ)^6*e^2≤(Measure.pi (fun _ : Fin 3 => mu)).real s)
    (hdet : ∀ x∈s, e^2/96≤‖(evaluationMatrix f x).det‖) :
    patchGramConstant*e^6≤(integralGram mu f).det.re := by
  have h := gram_lower_from_product_patch mu f hf s hs
    (by positivity : 0≤e^2/96) hdet
  have hc : (Fintype.card (Equiv.Perm (Fin 3)):ℝ)=6 := by norm_num [Fintype.card_perm]
  rw [hc] at h
  have ha := mul_le_mul_of_nonneg_left harea (sq_nonneg (e^2/96))
  have hp : 27≤Real.pi^3 := by
    calc (27:ℝ) = 3^3 := by norm_num
         _ ≤ Real.pi^3 := by gcongr;linarith [Real.pi_gt_three]
  have ht : patchGramConstant*e^6≤(e^2/96)^2*(6*Real.pi^3*(1/100:ℝ)^6*e^2)/6 := by
    unfold patchGramConstant
    nlinarith [mul_nonneg (by linarith : 0≤Real.pi^3-27) (pow_nonneg he 6)]
  nlinarith

end ArithCoh.Parshin.IterationFifteen
