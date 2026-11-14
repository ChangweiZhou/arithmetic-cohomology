module

public import RequestProject.Archimedean.XSigmaSurfaceData

/-!
# `xSigmaJ` on `XSigmaSurfaceData`: unfolding lemmas

For `D : XSigmaSurfaceData C σ hSmooth κ`, `D.J` is `xSigmaJ` of the bundled data, and

  `D.J = 4 * (D.paperLogDetS + (D.paperLogDetO - log D.vol) / 2 - log D.thetaTerm)`  (`J_eq`, `rfl`)

with `paperLogDet = logDet + log 4 · zetaZero` on each side (`J_eq_expanded`, `rfl`).

**Atlas-level** (expressed through shared objects only):
* `D.thetaTerm = √(det Im D.period) · ‖thetaChar D.charα D.charβ D.period 0‖²` (`thetaTerm_def`);
* `D.vol = Σₖ ∫ ρₖ · D.metricO.weight k` over `D.atlasO`, `ρₖ` the chart-read partition weight of
  `D.PO` (`vol_eq_sum_integral`, `partitionWeightO_of_mem`).

**X_σ-specific** (operator spectra): `logDetS/O` unfold to `Real.log` of
`complexFibreIntegratedZetaDeterminant` (`rfl`), `zetaZeroS/O` to
`(complexFibreIntegratedSpectralZeta … 0).re` (`rfl`), which equals the explicit heat formula
`−areaLog/(24π) − lineLog/(8π) − #zero modes` (`zetaZero_formula`).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

local instance xSigmaSurfaceDataJTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- `ζ(0)` of the repository operator, as the explicit heat-coefficient formula. -/
theorem xSigma_zetaZero_formula (L : C.X.Modules)
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L) :
    (complexFibreIntegratedSpectralZeta C σ hSmooth L P A H 0).re =
      -(complexFibrePartitionHeatAreaLogIntegral C σ hSmooth L P A).re / (24 * Real.pi) -
        (complexFibrePartitionHeatLineLogIntegral C σ hSmooth L P H).re / (8 * Real.pi) -
        (Nat.card (HeatZetaBridge.ZeroIndex
          (complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H)) : ℝ) := by
  rw [complexFibreIntegratedSpectralZeta_zero]
  norm_cast

namespace XSigmaSurfaceData

variable {κ : Type} [Fintype κ] [DecidableEq κ] (D : XSigmaSurfaceData C σ hSmooth κ)

/-- **Jorgenson's `J` of the bundled data.** -/
def J : ℝ := xSigmaJ C σ hSmooth D.L D.P D.S D.PO D.A D.m

/-! ### The ingredients -/

/-- The area density on `L` (`= D.metric.weight` chartwise, `metric_weight`). -/
abbrev areaL : ComplexFibreSmoothAreaDensity C σ hSmooth D.L := xSigmaAreaToLine C σ hSmooth D.L D.A

/-- The `S`-metric (`= D.spinWeight` chartwise, `spinWeight_eq`). -/
abbrev metricS : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth D.L :=
  xSigmaSpinMetric D.S D.areaL

/-- `log det′(D*D)` on `S`. -/
def logDetS : ℝ := Real.log (complexFibreIntegratedZetaDeterminant C σ hSmooth D.L D.P D.areaL D.metricS)

/-- `ζ_S(0)`. -/
def zetaZeroS : ℝ := (complexFibreIntegratedSpectralZeta C σ hSmooth D.L D.P D.areaL D.metricS 0).re

/-- `log det*(D*D)` on `O` (canonical unit metric). -/
def logDetO : ℝ := Real.log (complexFibreIntegratedZetaDeterminant C σ hSmooth O D.PO D.A
  (complexFibreCanonicalUnitMetric C σ hSmooth))

/-- `ζ_O(0)`. -/
def zetaZeroO : ℝ := (complexFibreIntegratedSpectralZeta C σ hSmooth O D.PO D.A
  (complexFibreCanonicalUnitMetric C σ hSmooth) 0).re

/-- `log det′(4 D*D)` on `S`. -/
def paperLogDetS : ℝ := D.logDetS + Real.log 4 * D.zetaZeroS

/-- `log det*(4 D*D)` on `O`. -/
def paperLogDetO : ℝ := D.logDetO + Real.log 4 * D.zetaZeroO

/-- `vol`, the unnormalized total area of `A`. -/
def vol : ℝ := (complexFibrePartitionHeatAreaIntegral C σ hSmooth O D.PO D.A).re

/-- `‖θ[ε]‖²(0, Ω) = (det Im Ω)^{1/2} |θ[α, β](0, Ω)|²`. -/
def thetaTerm : ℝ :=
  Real.sqrt (D.period.map Complex.im).det * ‖ArithCoh.Theta.thetaChar D.charα D.charβ D.period 0‖ ^ 2

/-! ### Unfolding to the `complexFibre*` / `xSigma*` definitions -/

theorem paperLogDetS_eq :
    D.paperLogDetS = xSigmaPaperLogDet C σ hSmooth D.L D.P D.areaL D.metricS := rfl

theorem paperLogDetO_eq : D.paperLogDetO =
    xSigmaPaperLogDet C σ hSmooth O D.PO D.A (complexFibreCanonicalUnitMetric C σ hSmooth) := rfl

theorem thetaTerm_eq : D.thetaTerm = xSigmaThetaCharNormSq D.period D.char := rfl

theorem zetaZeroS_formula : D.zetaZeroS =
    -(complexFibrePartitionHeatAreaLogIntegral C σ hSmooth D.L D.P D.areaL).re / (24 * Real.pi) -
      (complexFibrePartitionHeatLineLogIntegral C σ hSmooth D.L D.P D.metricS).re / (8 * Real.pi) -
      (Nat.card (HeatZetaBridge.ZeroIndex (complexFibreIntegratedResolventBasisLaplacianEigenvalue
        C σ hSmooth D.L D.P D.areaL D.metricS)) : ℝ) :=
  xSigma_zetaZero_formula _ _ _ _

theorem zetaZeroO_formula : D.zetaZeroO =
    -(complexFibrePartitionHeatAreaLogIntegral C σ hSmooth O D.PO D.A).re / (24 * Real.pi) -
      (complexFibrePartitionHeatLineLogIntegral C σ hSmooth O D.PO
        (complexFibreCanonicalUnitMetric C σ hSmooth)).re / (8 * Real.pi) -
      (Nat.card (HeatZetaBridge.ZeroIndex (complexFibreIntegratedResolventBasisLaplacianEigenvalue
        C σ hSmooth O D.PO D.A (complexFibreCanonicalUnitMetric C σ hSmooth))) : ℝ) :=
  xSigma_zetaZero_formula _ _ _ _

/-- **The unfolding theorem.** -/
theorem J_eq : D.J =
    4 * (D.paperLogDetS + (D.paperLogDetO - Real.log D.vol) / 2 - Real.log D.thetaTerm) := rfl

theorem J_eq_expanded : D.J = 4 * (D.logDetS + Real.log 4 * D.zetaZeroS +
    (D.logDetO + Real.log 4 * D.zetaZeroO - Real.log D.vol) / 2 - Real.log D.thetaTerm) := rfl

/-! ### `vol` at atlas level -/

/-- The partition weight of `D.PO` read in the chart `k` of `D.atlasO`. -/
def partitionWeightO (k : D.atlasO.ι) (z : ℂ) : ℝ := complexFibrePartitionChartWeight C σ hSmooth O D.PO k z

theorem partitionWeightO_of_mem (k : D.atlasO.ι) {z : ℂ} (hz : z ∈ (D.atlasO.chart k).target) :
    D.partitionWeightO k z = D.PO.weight k ((D.atlasO.chart k).symm z) :=
  complexFibrePartitionChartWeight_apply C σ hSmooth O D.PO k hz

theorem partitionWeightO_of_not_mem (k : D.atlasO.ι) {z : ℂ}
    (hz : z ∉ (D.atlasO.chart k).target) : D.partitionWeightO k z = 0 := by
  classical
  unfold partitionWeightO complexFibrePartitionChartWeight
  exact if_neg hz

/-- **`vol = Σₖ ∫ ρₖ Aₖ`** on `D.atlasO`, with `Aₖ = D.metricO.weight k`. -/
theorem vol_eq_sum_integral :
    letI := D.atlasO.fintype
    D.vol = ∑ k : D.atlasO.ι, ∫ z : ℂ, D.partitionWeightO k z * D.metricO.weight k z := by
  unfold vol complexFibrePartitionHeatAreaIntegral
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : (fun z : ℂ => complexFibrePartitionComplexWeightTest C σ hSmooth O D.PO k z *
      (D.A.weight k.val z : ℂ)) =
      fun z => ((D.partitionWeightO k z * D.metricO.weight k z : ℝ) : ℂ) := by
    funext z; push_cast; rfl
  rw [h, integral_complex_ofReal, Complex.ofReal_re]

/-! ### The constancy statement on bundled data -/

/-- The hypotheses of `XSigmaJConstant g` on bundled data. -/
def Admissible (g : ℕ) : Prop :=
  ConnectedSpace (ComplexRationalPoint C σ) ∧ LocallyRankOne D.L ∧ D.spinCocycle.h0 = 0 ∧
    ArithCoh.Theta.genus D.atlas = g

end XSigmaSurfaceData

/-- **`XSigmaJConstant` on bundled data**: one constant for every admissible `D`. -/
theorem XSigmaJConstant.surfaceData {g : ℕ} (hJ : XSigmaJConstant g) (hg : 3 ≤ g) :
    ∃ a : ℝ, ∀ (K : Type) [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)
      (σ : K →+* ℂ) (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
      (D : XSigmaSurfaceData C σ hSmooth (Fin g)), D.Admissible g → D.J = a := by
  obtain ⟨a, ha⟩ := hJ
  exact ⟨a, fun K _ _ C σ hSmooth D hD =>
    ha K C σ hSmooth hD.1 D.L hD.2.1 D.P D.S hD.2.2.1 hD.2.2.2 D.m D.PO D.A hg⟩

end ArithCoh.Archimedean
