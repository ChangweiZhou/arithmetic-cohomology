module
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Integrating complex polarization of a PRODUCED real energy representation.
Actual geometric consumers must supply the proved original energy identity. -/
@[expose] public noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration
variable {M E F : Type*} [MeasurableSpace M] [AddCommGroup E] [Module ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def polarizedRealEnergy (q : E → M → ℝ) (f g : E) (p : M) : ℂ :=
  (((q (f+g) p - q (f-g) p : ℝ) : ℂ) +
    ((q (f-Complex.I • g) p - q (f+Complex.I • g) p : ℝ) : ℂ) * Complex.I) / 4

theorem polarizedRealEnergy_integrable (μ : Measure M) (q : E → M → ℝ)
    (hq : ∀ h, Integrable (q h) μ) (f g : E) :
    Integrable (polarizedRealEnergy q f g) μ := by
  have h1 : Integrable (fun p => ((q (f+g) p - q (f-g) p : ℝ) : ℂ)) μ :=
    Complex.ofRealCLM.integrable_comp ((hq (f+g)).sub (hq (f-g)))
  have h2 : Integrable (fun p => ((q (f-Complex.I • g) p - q (f+Complex.I • g) p : ℝ) : ℂ)) μ :=
    Complex.ofRealCLM.integrable_comp ((hq (f-Complex.I • g)).sub (hq (f+Complex.I • g)))
  exact (h1.add (h2.mul_const Complex.I)).div_const 4

theorem polarizedRealEnergy_integral (μ : Measure M) (q : E → M → ℝ)
    (hq : ∀ h, Integrable (q h) μ) (U : E →ₗ[ℂ] F)
    (hn : ∀ h, (∫ p, q h p ∂μ) = ‖U h‖ ^ 2) (f g : E) :
    (∫ p, polarizedRealEnergy q f g p ∂μ) = ⟪U f,U g⟫_ℂ := by
  have h1 : Integrable (fun p => ((q (f+g) p - q (f-g) p : ℝ) : ℂ)) μ :=
    Complex.ofRealCLM.integrable_comp ((hq (f+g)).sub (hq (f-g)))
  have h2 : Integrable (fun p => ((q (f-Complex.I • g) p - q (f+Complex.I • g) p : ℝ) : ℂ)) μ :=
    Complex.ofRealCLM.integrable_comp ((hq (f-Complex.I • g)).sub (hq (f+Complex.I • g)))
  unfold polarizedRealEnergy
  rw [integral_div,integral_add h1 (h2.mul_const Complex.I),integral_mul_const]
  have hi1 : (∫ p, ((q (f+g) p - q (f-g) p : ℝ) : ℂ) ∂μ) =
      ((∫ p, q (f+g) p - q (f-g) p ∂μ : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm ((hq (f+g)).sub (hq (f-g)))
  have hi2 : (∫ p, ((q (f-Complex.I • g) p - q (f+Complex.I • g) p : ℝ) : ℂ) ∂μ) =
      ((∫ p, q (f-Complex.I • g) p - q (f+Complex.I • g) p ∂μ : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm ((hq (f-Complex.I • g)).sub (hq (f+Complex.I • g)))
  rw [hi1,hi2]
  rw [integral_sub (hq (f+g)) (hq (f-g)),integral_sub (hq (f-Complex.I • g)) (hq (f+Complex.I • g))]
  rw [hn,hn,hn,hn,inner_eq_sum_norm_sq_div_four]
  simp only [map_add,map_sub,map_smul]
  push_cast
  rfl

end ArithCoh.Jorgenson.Degeneration
