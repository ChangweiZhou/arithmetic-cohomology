module

public import RequestProject.Archimedean.HeatKernelMassSupProfile
public import RequestProject.Archimedean.HeatKernelSchurOperator

/-! A time slice of a proved kernel envelope is a genuine Schur kernel,
with its literal kernel and explicit profile as both mass constants. -/

@[expose] public noncomputable section

open MeasureTheory

namespace ArithCoh.Archimedean

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  {K : ℝ → X → X → ℂ} {p : ℝ → ℝ} {T t : ℝ}
  (hK : MeasureHeatKernelEnvelope μ K p T) (ht : 0 < t) (htT : t ≤ T)

def measureHeatEnvelopeSchurKernel : L2SchurKernel μ μ where
  kernel := K t
  measurable := MeasureHeatKernelEnvelope.joint_at μ hK t
  rowConstant := p t
  columnConstant := p t
  rowConstant_nonneg := hK.nonneg t ht htT
  columnConstant_nonneg := hK.nonneg t ht htT
  row_integrable := fun x => (hK.row_integrable t ht htT x).norm
  column_integrable := fun y => (hK.column_integrable t ht htT y).norm
  row_bound := hK.row_mass t ht htT
  column_bound := hK.column_mass t ht htT

@[simp] theorem measureHeatEnvelopeSchurKernel_kernel :
    (measureHeatEnvelopeSchurKernel μ hK ht htT).kernel = K t := rfl

@[simp] theorem measureHeatEnvelopeSchurKernel_rowConstant :
    (measureHeatEnvelopeSchurKernel μ hK ht htT).rowConstant = p t := rfl

@[simp] theorem measureHeatEnvelopeSchurKernel_columnConstant :
    (measureHeatEnvelopeSchurKernel μ hK ht htT).columnConstant = p t := rfl

theorem measureHeatEnvelopeSchurKernel_norm_le :
    ‖(measureHeatEnvelopeSchurKernel μ hK ht htT).operator‖ ≤ p t := by
  have h := (measureHeatEnvelopeSchurKernel μ hK ht htT).operator_norm_le
  change ‖_‖ ≤ Real.sqrt (p t * p t) at h
  rwa [Real.sqrt_mul_self (hK.nonneg t ht htT)] at h

end ArithCoh.Archimedean
