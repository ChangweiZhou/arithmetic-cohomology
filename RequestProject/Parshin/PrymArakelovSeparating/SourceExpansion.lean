import RequestProject.Parshin.PrymArakelovSeparating.LocalBudget
import RequestProject.Parshin.PrymSeparating.GramScaling
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Instances.Matrix
set_option autoImplicit false
noncomputable section
open Filter Topology
namespace ArithCoh.Parshin.PrymArakelovSeparating

/-- The source norm expansion is a conclusion for the actual graded Gram
matrix. The normalized Gram limit is explicit; its geometric production is
not asserted by this coordinate theorem. -/
theorem separating_source_log_expansion {X : Type*} {l : Filter X}
    (L : X → ℝ) (hL : Tendsto L l atTop)
    (G : X → Matrix (Fin 99 ⊕ (Fin 45 ⊕ Fin 45))
      (Fin 99 ⊕ (Fin 45 ⊕ Fin 45)) ℂ)
    (G₀ : Matrix (Fin 99 ⊕ (Fin 45 ⊕ Fin 45))
      (Fin 99 ⊕ (Fin 45 ⊕ Fin 45)) ℂ)
    (hG : Tendsto G l (𝓝 G₀)) (hpositive : 0<G₀.det.re) :
    LogExpansion l L (fun x => Real.log (PrymSeparating.gramDeterminantNorm
      (PrymSeparating.gradedGram 99 45 45 (Real.sqrt (L x):ℂ) (G x)))) 0 (135/2) := by
  have hcont : Continuous (fun A : Matrix (Fin 99 ⊕ (Fin 45 ⊕ Fin 45))
      (Fin 99 ⊕ (Fin 45 ⊕ Fin 45)) ℂ => A.det) := continuous_id.matrix_det
  have hdet : Tendsto (fun x => (G x).det.re) l (𝓝 G₀.det.re) :=
    (Complex.continuous_re.tendsto _).comp ((hcont.tendsto G₀).comp hG)
  have hlog := (Real.continuousAt_log (ne_of_gt hpositive)).tendsto.comp hdet
  apply logExpansion_of_remainder_limit (r:=(1/2)*Real.log G₀.det.re)
  apply ((tendsto_const_nhds (x:=(1/2:ℝ))).mul hlog).congr'
  filter_upwards [hL.eventually (eventually_gt_atTop (0:ℝ)),
    hdet.eventually (eventually_gt_nhds hpositive)] with x hx hd
  rw [PrymSeparating.graded_gram_log_norm 99 45 45 (Real.sqrt (L x))
    (Real.sqrt_pos.mpr hx) (G x) hd,Real.log_sqrt (le_of_lt hx)]
  norm_num
  ring

end ArithCoh.Parshin.PrymArakelovSeparating
