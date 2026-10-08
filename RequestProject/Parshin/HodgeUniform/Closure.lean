import RequestProject.Parshin.HodgeUniform.Residues
import RequestProject.Parshin.HodgeUniform.FamilyBudget

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
namespace ArithCoh.Parshin.HodgeUniform
open MeasureTheory HodgePatch

/-- The uniform residue producer is connected to the fixed-family arithmetic
consumer. The remaining measured-curve and arithmetic identifications are
explicit theorem arguments, not asserted geometric realizations. -/
theorem measured_family_gap (μ : Measure (ℂ × ℂ)) [IsFiniteMeasure μ]
    {k h W D δ CH CD : ℝ} (hk : 400 ≤ k)
    (hf : ∀ i j, Integrable (fun p => star (residues k i p)*residues k j p) μ)
    (harea : (27/1000000:ℝ)*((Real.sqrt k)⁻¹)^12 ≤
      (Measure.pi (fun _ : Fin 3 => μ)).real (patch (Real.sqrt k)⁻¹))
    (hcomparison : h+(1/2)*Real.log (integralGram μ (residues k)).det.re ≤ CH)
    (hD : 30*Real.log k-CD ≤ D)
    (hNoether : 12*h=W+D+δ-12*Real.log (2*Real.pi))
    (hWilms : -6*Real.log (2*Real.pi^4)<δ) :
    W-3*D < -72*Real.log k-6*Real.log gramConstant+12*CH+4*CD+
      18*Real.log 2+36*Real.log Real.pi := by
  apply integer_family_gap (by linarith : 0<k) (by norm_num [gramConstant])
    (uniform_integralGram_k μ hk hf harea) hcomparison hD hNoether hWilms

end ArithCoh.Parshin.HodgeUniform
