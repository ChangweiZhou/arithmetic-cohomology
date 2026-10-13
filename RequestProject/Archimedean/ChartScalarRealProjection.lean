module

public import Mathlib.Analysis.Complex.Basic

/-! Exact pointwise scalar projection used by original geometric trace maps. -/
@[expose] public noncomputable section
namespace ArithCoh.Archimedean

/-- The actual real-part projection, with values still in the original
complex scalar carrier. -/
def scalarRealProjection : ℂ →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp Complex.reCLM

@[simp] theorem scalarRealProjection_apply (z : ℂ) :
    scalarRealProjection z = (z.re : ℂ) := rfl

end ArithCoh.Archimedean
