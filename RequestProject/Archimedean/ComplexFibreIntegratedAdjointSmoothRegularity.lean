module

public import RequestProject.Archimedean.ComplexFibreHarmonicOneLocalRegularity
public import RequestProject.Archimedean.ComplexFibreFormL2SmoothReconstruction
public import RequestProject.Archimedean.ComplexFibreIntegratedDbarSmoothRegularity
public import RequestProject.Archimedean.LinearPMapUnitaryGraphComparison

/-!
# Smooth output of the actual adjoint implies smooth original input

The original adjoint localization and exact cutoff cancellation produce an
inhomogeneous weak dbar equation for the conjugated metric coefficient. Its
right-hand side is the actual smooth area-metric multiple of the given smooth
output. Local quotient regularity, metric recovery, and original form gluing
then produce the genuine global smooth form. Combining this with the proved
dbar regularity gives smoothness for an actual positive-graph pair.

Local-source gate: the exact form-reconstruction module and its two new
prerequisites are held inputs. No publication is authorized by this file.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Metric
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedAdjointSmoothRegularityPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "J₀" => complexFibreLineL2Embedding C σ hSmooth L P A H
local notation "E₀" => complexFibreLineEnergySectionEquiv C σ hSmooth L P A H
local notation "Jstar" => complexFibreIntegratedAdjointGraphInput C σ hSmooth L P A H
local notation "Dstar" => complexFibreIntegratedAdjointGraphDerivative C σ hSmooth L P A H

/-- The original totalized scalar coefficient is smooth on its actual target. -/
theorem complexFibreOriginalLineCoefficient_contDiffOn
    (s : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i : ComplexFibreLineFrameChartIndex C σ L) :
    ContDiffOn ℝ ∞ (complexFibreOriginalLineCoefficient C σ hSmooth L s i)
      (complexFibreLineFrameChart C σ hSmooth L i).target := by
  apply ((complexFibreOpenLineZeroRepresentative_spec C σ hSmooth L ⊤ s i).1.mono
    (fun _ hz => ⟨hz, mem_univ _⟩)).congr
  intro z hz
  exact complexFibreOriginalLineCoefficient_eq_representative C σ hSmooth L s i hz

/-- Smooth, possibly nonzero, adjoint output gives local smooth representatives
of the actual finite form coordinates on every positive partition chart. -/
theorem complexFibreIntegratedAdjointGraph_smooth_coordinate_locally
    (g : complexFibreIntegratedAdjointGraph C σ hSmooth L P A H)
    (s : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (hg : Dstar g = J₀ ((E₀).symm s))
    (i : P.frames) {a : ℂ}
    (ha : a ∈ complexFibrePartitionPositiveTarget C σ hSmooth L P i) :
    ∃ r > 0, ball a r ⊆ complexFibrePartitionPositiveTarget C σ hSmooth L P i ∧
      ∃ f : ℂ → ℂ, ContDiff ℝ ∞ f ∧
        (∀ᵐ z ∂volume, z ∈ ball a r → f z =
          complexFibreFormL2FiniteCoordinates C σ hSmooth L P H (Jstar g) i z) := by
  let η := Jstar g
  let U := complexFibrePartitionPositiveTarget C σ hSmooth L P i
  let c := complexFibrePartitionComplexWeightTest C σ hSmooth L P i
  let u := complexFibreFormL2MetricCutoff C σ hSmooth L P H i η
  let e := complexFibreFormL2AdjointCutoffError C σ hSmooth L P H i η
  let k := complexFibreAdjointScalarCutoff C σ hSmooth L P A H i (J₀ ((E₀).symm s))
  let v := e - k
  let q : ℂ → ℂ := fun z => -star
    (((A.weight i.val z * H.weight i.val z : ℝ) : ℂ) *
      complexFibreOriginalLineCoefficient C σ hSmooth L s i.val z)
  have hc (z : ℂ) (hz : z ∈ U) : c z ≠ 0 := by
    change (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) ≠ 0
    rw [complexFibrePartitionChartWeight_apply C σ hSmooth L P i hz.1]
    exact Complex.ofReal_ne_zero.mpr hz.2.ne'
  have hcstar (z : ℂ) : star (c z) = c z := by
    change star ((complexFibrePartitionChartWeight C σ hSmooth L P i z : ℝ) : ℂ) = _
    simp only [Complex.star_def, Complex.conj_ofReal]
    rfl
  have hweak : ChartHasWeakDbar (chartL2Conj u) (chartL2Conj v) := by
    have h := (complexFibreIntegratedAdjointGraph_hasWeakDpartial C σ hSmooth L P A H i g).conj
    change ChartHasWeakDbar (chartL2Conj u)
      (chartL2Conj (e - complexFibreAdjointScalarCutoff C σ hSmooth L P A H i (Dstar g))) at h
    rw [hg] at h
    exact h
  have hq : ContDiffOn ℝ ∞ q U := by
    have hAH : ContDiffOn ℝ ∞
        (fun z => ((A.weight i.val z * H.weight i.val z : ℝ) : ℂ)) U :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn
        (((A.smooth i.val).mul (H.smooth i.val)).mono (fun _ hz => hz.1))
    have hs : ContDiffOn ℝ ∞
        (complexFibreOriginalLineCoefficient C σ hSmooth L s i.val) U :=
      (complexFibreOriginalLineCoefficient_contDiffOn C σ hSmooth L s i.val).mono
        (fun _ hz => hz.1)
    exact (Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn (hAH.mul hs)).neg
  have hk : k =ᵐ[volume] fun z =>
      ((A.weight i.val z * H.weight i.val z : ℝ) : ℂ) * c z *
        complexFibreOriginalLineCoefficient C σ hSmooth L s i.val z := by
    simpa only [LinearEquiv.apply_symm_apply] using
      complexFibreAdjointScalarCutoff_smooth_ae C σ hSmooth L P A H i ((E₀).symm s)
  have hrhs : ∀ᵐ z ∂volume, z ∈ U →
      chartL2Conj v z = c z * q z + chartL2Conj e z := by
    filter_upwards [coeFn_chartL2Conj v, coeFn_chartL2Conj e, Lp.coeFn_sub e k, hk]
      with z hv he hsub hkz
    intro _
    change (e - k) z = e z - k z at hsub
    rw [hv, hsub, hkz, he]
    change star (e z - (((A.weight i.val z * H.weight i.val z : ℝ) : ℂ) * c z *
        complexFibreOriginalLineCoefficient C σ hSmooth L s i.val z)) =
      c z * (-star (((A.weight i.val z * H.weight i.val z : ℝ) : ℂ) *
        complexFibreOriginalLineCoefficient C σ hSmooth L s i.val z)) + star (e z)
    simp only [star_sub, star_mul, hcstar]
    ring
  have herr : ∀ᵐ z ∂volume, z ∈ U →
      c z * chartL2Conj e z = localDbar c z * chartL2Conj u z := by
    filter_upwards [complexFibreAdjointCutoffCancellation_conj_ae C σ hSmooth L P H i η]
      with z hz
    exact fun _ => hz
  obtain ⟨r, hr, hrU, F, hF, hFeq, _⟩ :=
    hweak.exists_smooth_quotient_of_cutoff_error U.isOpen c.contDiff.contDiffOn hc hq hrhs herr ha
  let f : ℂ → ℂ := fun z => c z * star (F z) / (H.weight i.val z : ℂ)
  have hH : ContDiffOn ℝ ∞ (fun z => (H.weight i.val z : ℂ)) (ball a r) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((H.smooth i.val).mono (fun z hz => (hrU hz).1))
  have hHne (z : ℂ) (hz : z ∈ ball a r) : (H.weight i.val z : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (H.positive i.val z (hrU hz).1).ne'
  have hf : ContDiffOn ℝ ∞ f (ball a r) := by
    simpa only [f, div_eq_mul_inv] using
      (c.contDiff.mul (Complex.conjCLE.toContinuousLinearMap.contDiff.comp hF)).contDiffOn.mul
        (hH.inv hHne)
  have hmetric : u =ᵐ[volume] fun z =>
      (complexFibrePartitionChartCompact C σ hSmooth L P i).indicator
        (fun z => (H.weight i.val z : ℂ)) z *
      complexFibreFormL2CoordinateProjection C σ hSmooth L P H i η z := by
    change complexFibreFormL2MetricCutoff C σ hSmooth L P H i η =ᵐ[volume] _
    rw [complexFibreFormL2MetricCutoff_eq_multiplier]
    exact coeFn_chartL2CompactMultiplier _ _ _ _ _
  have hfeq : ∀ᵐ z ∂volume, z ∈ ball a r → f z =
      complexFibreFormL2FiniteCoordinates C σ hSmooth L P H η i z := by
    filter_upwards [hFeq, coeFn_chartL2Conj u, hmetric] with z hz hconj hm
    intro hzB
    have hcz := hc z (hrU hzB)
    have hK : z ∈ complexFibrePartitionChartCompact C σ hSmooth L P i := by
      apply complexFibrePartitionChartWeight_tsupport C σ hSmooth L P i
      apply subset_tsupport
      intro hzero
      apply hcz
      change (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) = 0
      rw [hzero, Complex.ofReal_zero]
    have hcstar : star (c z) = c z := by
      change star ((complexFibrePartitionChartWeight C σ hSmooth L P i z : ℝ) : ℂ) = _
      simp only [Complex.star_def, Complex.conj_ofReal]
      rfl
    change c z * star (F z) / (H.weight i.val z : ℂ) = _
    rw [hz hzB, hconj, star_div₀, star_star, hcstar, hm, indicator_of_mem hK]
    change c z * (((H.weight i.val z : ℂ) *
      complexFibreFormL2CoordinateProjection C σ hSmooth L P H i η z) / c z) /
        (H.weight i.val z : ℂ) =
      complexFibreFormL2CoordinateProjection C σ hSmooth L P H i η z
    field_simp [hcz, hHne z hzB]
  obtain ⟨s, hs, hsr, f', hf', _, hff'⟩ :=
    exists_smoothCompactSupport_eqOn_ball isOpen_ball (mem_ball_self hr) hf
  refine ⟨s, hs, hsr.trans hrU, f', hf', ?_⟩
  filter_upwards [hfeq] with z hz
  intro hzB
  exact (hff' hzB).trans (hz (hsr hzB))

/-- Original form gluing reconstructs a genuine global smooth representative
from the proved local regularity, with exact image in the actual completion. -/
theorem complexFibreIntegratedAdjointGraph_exists_smooth_input
    (g : complexFibreIntegratedAdjointGraph C σ hSmooth L P A H)
    (s : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (hg : Dstar g = J₀ ((E₀).symm s)) :
    ∃ α : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤,
      complexFibreSmoothFormToL2 C σ hSmooth L P H α = Jstar g := by
  apply complexFibreFormL2_exists_smooth_of_locally_smooth_coordinates C σ hSmooth L P H
  intro i z hz
  obtain ⟨r, hr, hrU, f, hf, heq⟩ :=
    complexFibreIntegratedAdjointGraph_smooth_coordinate_locally C σ hSmooth L P A H g s hg i hz
  exact ⟨ball z r, isOpen_ball, mem_ball_self hr, hrU, f, hf.contDiffOn,
    (ae_restrict_iff' isOpen_ball.measurableSet).mpr heq⟩

/-- Smooth output of the genuine positive composition forces a smooth input.
Both intermediate graph pairs come from the actual composition relation. -/
theorem complexFibreIntegratedPositiveGraph_exists_smooth_input
    (u : ComplexFibreLineL2 C σ hSmooth L P A H)
    (s : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (hg : (u, J₀ ((E₀).symm s)) ∈
      (linearPMapActualComposition
        (complexFibreIntegratedDbarOperator C σ hSmooth L P A H)
        (complexFibreIntegratedDbarOperator C σ hSmooth L P A H).adjoint).graph) :
    ∃ t : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤,
      J₀ ((E₀).symm t) = u := by
  rw [linearPMapActualComposition_graph] at hg
  obtain ⟨η, hd, ha⟩ := hg
  let ga : complexFibreIntegratedAdjointGraph C σ hSmooth L P A H :=
    ⟨WithLp.toLp 2 (η, J₀ ((E₀).symm s)), ha⟩
  have hga : Dstar ga = J₀ ((E₀).symm s) := rfl
  obtain ⟨α, hα⟩ :=
    complexFibreIntegratedAdjointGraph_exists_smooth_input C σ hSmooth L P A H ga s hga
  let gd : complexFibreIntegratedGlobalGraph C σ hSmooth L P A H :=
    ⟨WithLp.toLp 2 (u, η), by
      change (u, η) ∈ complexFibreIntegratedDbarProductGraph C σ hSmooth L P A H
      rw [← complexFibreIntegratedDbarOperator_graph]
      exact hd⟩
  have hgd : complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H gd =
      complexFibreSmoothFormToL2 C σ hSmooth L P H α := hα.symm
  exact complexFibreIntegratedGlobalGraph_exists_smooth_input C σ hSmooth L P A H gd α hgd

end ArithCoh.Archimedean
