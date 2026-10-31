module

public import RequestProject.Archimedean.ComplexFibreMittagLefflerForm
public import RequestProject.Archimedean.ComplexFibreComplementaryToHarmonic

/-!
# Dolbeault solvability and the residue relation for finite sums of chart forms

For finitely many chart-supported smooth coefficients `ξ_a` in charts `i_a`, put
`α = Σ_a complexFibreMLChartForm (i_a) (ξ_a)`.

* `complexFibreRR_exists_dbar_primitive_sum`: **Mittag-Leffler / Dolbeault.** If
  `Σ_a ∫ t_{i_a} ξ_a = 0` for every complementary holomorphic section `t`, then `α = ∂̄ s`
  for an actual global smooth section `s`.
* `complexFibreRR_residue_sum_eq_zero`: **the residue relation (converse).** If `α = ∂̄ f`
  for a global smooth section `f`, then `Σ_a ∫ t_{i_a} ξ_a = 0` for every `t`. With
  `ξ_a = ∂̄χ_a · (f u)` this is the residue theorem on `X_σ`: the residues of a meromorphic
  function against a holomorphic form sum to zero (used in `ComplexFibreAnalyticRRResidue`).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology InnerProductSpace ComplexConjugate

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "I" => ComplexFibreLineFrameChartIndex C σ O
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O
local notation "P₀" => complexFibreCanonicalUnitPartition C σ hSmooth
local notation "A₀" => complexFibreSmoothAreaDensity C σ hSmooth O
  (complexFibreUnitLine_locallyRankOne C)
local notation "H₀" => complexFibreCanonicalUnitMetric C σ hSmooth

local instance analyticRRDolbeaultPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- Finitely many chart-supported smooth (0,1)-coefficients. -/
structure ComplexFibreRRChartForms (ι : Type) [Fintype ι] where
  /-- The chart of each piece. -/
  chart : ι → ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)
  /-- The coefficient of each piece. -/
  coeff : ι → ℂ → ℂ
  smooth : ∀ a, ContDiff ℝ ∞ (coeff a)
  compact : ∀ a, HasCompactSupport (coeff a)
  supp : ∀ a, tsupport (coeff a) ⊆
    (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)
      (chart a)).target

variable {C σ hSmooth}

/-- The global form `Σ_a α_a`. -/
def ComplexFibreRRChartForms.form {ι : Type} [Fintype ι] (X : ComplexFibreRRChartForms C σ hSmooth ι) :
    complexFibreOpenSmoothLineOneSubmodule C σ hSmooth O ⊤ :=
  ∑ a, complexFibreMLChartForm C σ hSmooth (X.chart a) (X.coeff a) (X.smooth a) (X.compact a)
    (X.supp a)

/-- The obstruction pairing `Σ_a ∫ t_{i_a} ξ_a`. -/
def ComplexFibreRRChartForms.pairing {ι : Type} [Fintype ι]
    (X : ComplexFibreRRChartForms C σ hSmooth ι)
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth O) : ℂ :=
  ∑ a, ∫ z, t.val (X.chart a) z * X.coeff a z

theorem ComplexFibreRRChartForms.inner_eq {ι : Type} [Fintype ι]
    (X : ComplexFibreRRChartForms C σ hSmooth ι)
    (β : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth O ⊤)
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth O)
    (ht : ∀ j z, t.val j z = ((H₀).weight j z : ℂ) *
      conj (complexFibreOriginalFormCoefficient C σ hSmooth O β j z)) :
    ⟪complexFibreSmoothFormToL2 C σ hSmooth O P₀ H₀ β,
      complexFibreSmoothFormToL2 C σ hSmooth O P₀ H₀ X.form⟫_ℂ = X.pairing t := by
  rw [ComplexFibreRRChartForms.form, map_sum, inner_sum, ComplexFibreRRChartForms.pairing]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [complexFibreSmoothFormToL2_inner]
  exact complexFibreMLChartForm_pairing C σ hSmooth (X.chart a) (X.coeff a) (X.smooth a)
    (X.compact a) (X.supp a) β t ht

/-- **Dolbeault solvability for finite sums of chart forms.** -/
theorem complexFibreRR_exists_dbar_primitive_sum {ι : Type} [Fintype ι]
    (X : ComplexFibreRRChartForms C σ hSmooth ι)
    (hperp : ∀ t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth O,
      X.pairing t = 0) :
    ∃ s : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth O ⊤,
      complexFibreOpenLineDbar C σ hSmooth O ⊤ s = X.form := by
  have hclosed : IsClosed ((LinearMap.range (ContinuousLinearMap.toLinearMap
      (complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P₀ A₀ H₀)) :
        Submodule ℂ (ComplexFibreFormL2 C σ hSmooth O P₀ H₀)) :
          Set (ComplexFibreFormL2 C σ hSmooth O P₀ H₀)) :=
    complexFibreIntegratedGlobalGraphDerivative_isClosed_range C σ hSmooth O P₀ A₀ H₀
  haveI := hclosed.completeSpace_coe
  have hmem : complexFibreSmoothFormToL2 C σ hSmooth O P₀ H₀ X.form ∈
        LinearMap.range (ContinuousLinearMap.toLinearMap
          (complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P₀ A₀ H₀)) := by
    rw [← Submodule.orthogonal_orthogonal (LinearMap.range (ContinuousLinearMap.toLinearMap
      (complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P₀ A₀ H₀))),
      Submodule.mem_orthogonal]
    intro c hc
    obtain ⟨g, hgc⟩ : ∃ g : ComplexFibreIntegratedHarmonicOne C σ hSmooth O P₀ A₀ H₀,
        complexFibreSmoothFormToL2 C σ hSmooth O P₀ H₀
          (complexFibreIntegratedHarmonicOne_smoothRepresentative
            C σ hSmooth O P₀ A₀ H₀ g) = c :=
      ⟨(complexFibreIntegratedHarmonicOneEquivOrthogonal C σ hSmooth O P₀ A₀ H₀).symm ⟨c, hc⟩,
        (complexFibreIntegratedHarmonicOne_smoothRepresentative_toL2 C σ hSmooth O P₀ A₀ H₀ _).trans
          (complexFibreIntegratedHarmonicOneEquivOrthogonal_symm_input
            C σ hSmooth O P₀ A₀ H₀ ⟨c, hc⟩)⟩
    rw [← hgc, X.inner_eq _
      (complexFibreIntegratedHarmonicOneToComplementaryHolomorphic C σ hSmooth O P₀ A₀ H₀ g)
      (complexFibreIntegratedHarmonicOneToComplementaryHolomorphic_apply
        C σ hSmooth O P₀ A₀ H₀ g)]
    exact hperp _
  obtain ⟨g, hg⟩ := hmem
  exact complexFibreIntegratedGlobalGraph_smooth_primitive C σ hSmooth O P₀ A₀ H₀ g _ hg

/-- **The residue relation.** If the sum of chart forms is `∂̄` of a global smooth section,
its obstruction pairing vanishes against every complementary holomorphic section. -/
theorem complexFibreRR_residue_sum_eq_zero {ι : Type} [Fintype ι]
    (X : ComplexFibreRRChartForms C σ hSmooth ι)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth O ⊤)
    (hf : complexFibreOpenLineDbar C σ hSmooth O ⊤ f = X.form)
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth O) :
    X.pairing t = 0 := by
  have h0 := complexFibreComplementaryInverseMetricForm_inner_dbar C σ hSmooth O P₀ H₀ t f
  rw [hf] at h0
  rw [← X.inner_eq (complexFibreComplementaryInverseMetricForm C σ hSmooth O H₀ t) t
    (fun j z => (complexFibreComplementaryInverseMetricForm_metricConjugate
      C σ hSmooth O H₀ t j z).symm)]
  rw [← inner_conj_symm, h0, map_zero]

end ArithCoh.Archimedean
