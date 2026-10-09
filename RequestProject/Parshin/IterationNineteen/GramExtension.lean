import RequestProject.Parshin.IterationNineteen.DeltaThreshold
import RequestProject.Parshin.PrymArakelovSeparating.PatchBounds
import RequestProject.Parshin.K4Pencil.Gram

/-! Positivity and determinant monotonicity for actual patch integrals plus
an actual complementary measure. Global Hodge identification is not assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open MeasureTheory
open scoped ComplexOrder
namespace ArithCoh.Parshin.IterationNineteen
open IterationFifteen IterationSixteen IterationSeventeen HodgePatch

theorem actual_parameter_gram_psd (t : ℝ) (ht : 10000≤t) :
    (actualParameterGram t ht).PosSemidef :=
  PrymArakelovSeparating.patch_gram_posSemidef _ _
    (graph_residue_products_integrable _ _ _)

def extendedParameterGram (t : ℝ) (ht : 10000≤t) (nu : Measure (ℂ × ℂ)) :
    Matrix (Fin 3) (Fin 3) ℂ := actualParameterGram t ht+integralGram nu (pencilResidues t)

theorem parameter_residue_integrable (t : ℝ) (ht : 10000≤t) (i j : Fin 3) :
    Integrable (fun z => star (pencilResidues t i z)*pencilResidues t j z)
      (graphPatchMeasure (parameterScale t) (parameter_scale_bounds ht).1 (parameter_scale_bounds ht).2) := by
  have h := graph_residue_products_integrable (parameterScale t)
    (parameter_scale_bounds ht).1 (parameter_scale_bounds ht).2 i j
  rw [parameter_scale_inv_square (by linarith : 0≤t)] at h
  exact h

/-- The matrix really is integration over a sum of measures. -/
theorem extended_gram_integral (t : ℝ) (ht : 10000≤t) (nu : Measure (ℂ × ℂ))
    (hpair : ∀ i j, Integrable (fun z => star (pencilResidues t i z)*pencilResidues t j z) nu) :
    extendedParameterGram t ht nu=integralGram
      (graphPatchMeasure (parameterScale t) (parameter_scale_bounds ht).1 (parameter_scale_bounds ht).2+nu)
      (pencilResidues t) := by
  ext i j
  change (actualParameterGram t ht) i j+integralGram nu (pencilResidues t) i j=_
  unfold actualParameterGram actualPatchGram
  rw [parameter_scale_inv_square (by linarith : 0≤t)]
  exact (integral_add_measure (parameter_residue_integrable t ht i j) (hpair i j)).symm

theorem extended_gram_determinant_lower (t : ℝ) (ht : 10000≤t) (nu : Measure (ℂ × ℂ))
    (hpair : ∀ i j, Integrable (fun z => star (pencilResidues t i z)*pencilResidues t j z) nu) :
    patchGramConstant*t⁻¹^3<(extendedParameterGram t ht nu).det.re := by
  apply lt_of_lt_of_le (actual_parameter_gram_strict_lower t ht)
  exact K4Pencil.gram_det_mono (actual_parameter_gram_psd t ht)
    (PrymArakelovSeparating.patch_gram_posSemidef nu (pencilResidues t) hpair)

/-- Conditional arithmetic gate requiring only the actual extended Gram's
Hodge identification, the stable boundary identification and Noether; the
local analytic bound and determinant monotonicity are already proved. -/
theorem complementary_measure_delta_gate (nu : Measure (ℂ × ℂ))
    (hpair : ∀ i j, Integrable
      (fun z => star (pencilResidues (parameter:ℝ) i z)*pencilResidues (parameter:ℝ) j z) nu)
    {h W D delta : ℝ}
    (hIntegralHodge : h+(1/2)*Real.log
      (extendedParameterGram (parameter:ℝ) (by norm_num [parameter]) nu).det.re≤0)
    (hStableBoundary : logarithmicNodeLedger≤D)
    (hArithmeticNoether : 12*h=W+D+delta-12*Real.log (2*Real.pi)) :
    W-3*D< -118-delta := by
  apply actual_patch_delta_only_bound _ hIntegralHodge hStableBoundary hArithmeticNoether
  exact K4Pencil.gram_det_mono (actual_parameter_gram_psd _ _)
    (PrymArakelovSeparating.patch_gram_posSemidef nu (pencilResidues (parameter:ℝ)) hpair)

end ArithCoh.Parshin.IterationNineteen
