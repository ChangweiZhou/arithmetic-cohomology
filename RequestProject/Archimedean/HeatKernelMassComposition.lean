module

public import RequestProject.Archimedean.HeatKernelMassSupConvolution

/-! Reconstructed spatial kernel composition and literal row/column masses. -/

@[expose] public noncomputable section

open MeasureTheory Filter

namespace ArithCoh.Archimedean

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]

private theorem composition_row_product {K L : X → X → ℂ}
    (hK : KernelJointMeasurable K) (hL : KernelJointMeasurable L) (x : X)
    (hKx : Integrable (K x) μ) (hLi : ∀ z, Integrable (L z) μ) {B : ℝ}
    (hLb : ∀ z, (∫ y, ‖L z y‖ ∂μ) ≤ B) :
    Integrable (fun v : X × X => K x v.1 * L v.1 v.2) (μ.prod μ) := by
  have hm : Measurable (fun v : X × X => K x v.1 * L v.1 v.2) :=
    (hK.comp (show Measurable (fun v : X × X => (x, v.1)) from by fun_prop)).mul hL
  apply integrable_prod_of_integral_norm_le μ μ _ (fun z => ‖K x z‖ * B)
    hm.stronglyMeasurable
  · exact Eventually.of_forall fun z => (hLi z).const_mul (K x z)
  · exact hKx.norm.mul_const B
  · exact Eventually.of_forall fun z => by
      simp only [norm_mul, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hLb z) (norm_nonneg _)

theorem integrable_spatialKernelCompose_row {K L : X → X → ℂ}
    (hK : KernelJointMeasurable K) (hL : KernelJointMeasurable L) (x : X)
    (hKx : Integrable (K x) μ) (hLi : ∀ z, Integrable (L z) μ) {B : ℝ}
    (hLb : ∀ z, (∫ y, ‖L z y‖ ∂μ) ≤ B) :
    Integrable (spatialKernelCompose μ K L x) μ :=
  (composition_row_product μ hK hL x hKx hLi hLb).integral_prod_right

theorem spatialKernelCompose_row_mass_le {K L : X → X → ℂ}
    (hK : KernelJointMeasurable K) (hL : KernelJointMeasurable L) (x : X)
    (hKx : Integrable (K x) μ) (hLi : ∀ z, Integrable (L z) μ) {B : ℝ}
    (hLb : ∀ z, (∫ y, ‖L z y‖ ∂μ) ≤ B) :
    (∫ y, ‖spatialKernelCompose μ K L x y‖ ∂μ) ≤ (∫ z, ‖K x z‖ ∂μ) * B := by
  have hi := composition_row_product μ hK hL x hKx hLi hLb
  refine (integral_norm_integral_swap_le μ μ _ hi).trans ?_
  calc
    _ ≤ ∫ z, ‖K x z‖ * B ∂μ := by
      apply integral_mono hi.norm.integral_prod_left (hKx.norm.mul_const B)
      intro z
      simp only [norm_mul, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hLb z) (norm_nonneg _)
    _ = _ := integral_mul_const B _

omit [SFinite μ] in
private theorem spatialKernelCompose_flip (K L : X → X → ℂ) (x y : X) :
    spatialKernelCompose μ (fun a b => L b a) (fun a b => K b a) y x =
      spatialKernelCompose μ K L x y := by
  unfold spatialKernelCompose
  exact integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)

theorem integrable_spatialKernelCompose_column {K L : X → X → ℂ}
    (hK : KernelJointMeasurable K) (hL : KernelJointMeasurable L) (y : X)
    (hKi : ∀ z, Integrable (fun x => K x z) μ)
    (hLy : Integrable (fun z => L z y) μ) {A : ℝ}
    (hKb : ∀ z, (∫ x, ‖K x z‖ ∂μ) ≤ A) :
    Integrable (fun x => spatialKernelCompose μ K L x y) μ := by
  have hi := integrable_spatialKernelCompose_row μ
    (K := fun a b => L b a) (L := fun a b => K b a)
    (hL.comp measurable_swap) (hK.comp measurable_swap) y hLy hKi hKb
  change Integrable (fun x => spatialKernelCompose μ (fun a b => L b a)
    (fun a b => K b a) y x) μ at hi
  simpa only [spatialKernelCompose_flip] using hi

theorem spatialKernelCompose_column_mass_le {K L : X → X → ℂ}
    (hK : KernelJointMeasurable K) (hL : KernelJointMeasurable L) (y : X)
    (hKi : ∀ z, Integrable (fun x => K x z) μ)
    (hLy : Integrable (fun z => L z y) μ) {A : ℝ}
    (hKb : ∀ z, (∫ x, ‖K x z‖ ∂μ) ≤ A) :
    (∫ x, ‖spatialKernelCompose μ K L x y‖ ∂μ) ≤ A * (∫ z, ‖L z y‖ ∂μ) := by
  have hi := spatialKernelCompose_row_mass_le μ
    (K := fun a b => L b a) (L := fun a b => K b a)
    (hL.comp measurable_swap) (hK.comp measurable_swap) y hLy hKi hKb
  simpa only [spatialKernelCompose_flip, mul_comm] using hi

end ArithCoh.Archimedean
