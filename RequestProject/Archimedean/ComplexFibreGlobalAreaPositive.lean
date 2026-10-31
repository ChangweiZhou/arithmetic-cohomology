module

public import RequestProject.Archimedean.ComplexFibreGlobalAreaMeasure

/-!
# Strictly positive finite area on the original nonempty complex fibre

An explicit original point has a positive subordinate partition weight in
one genuine frame chart. The supported area density is then positive at its
chart coordinate. Its established continuity, integrability and nonnegativity
give a strictly positive plane integral, hence strictly positive mass for the
actual sum of inverse-chart pushforwards.

This applies in particular to the original unit-line partition and arbitrary
positive smooth area density. No positivity assumption on the measure, no
connectedness, and no canonical probability normalization are introduced.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Set MeasureTheory
open ArithCoh.Curves
open scoped Topology ENNReal

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance globalAreaPositivePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance globalAreaPositivePointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance globalAreaPositivePointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)

local notation "μ" => complexFibreGlobalAreaMeasure C σ hSmooth L P A

/-- A point of the unchanged complex fibre produces strictly positive total
mass for its actual global area measure. -/
theorem complexFibreGlobalAreaMeasure_univ_pos
    (p : ComplexRationalPoint C σ) : 0 < μ univ := by
  classical
  have hweight : ∃ i : P.frames, 0 < P.weight i p := by
    by_contra! h
    have hz : ∀ i, P.weight i p = 0 := fun i =>
      le_antisymm (h i) (P.nonneg i p)
    have hone := P.sum_one p
    simp only [hz, Finset.sum_const_zero] at hone
    exact zero_ne_one hone
  obtain ⟨i, hi⟩ := hweight
  let φ := complexFibreLineFrameChart C σ hSmooth L i.val
  have hp : p ∈ φ.source :=
    P.support i (subset_tsupport _ (Function.mem_support.mpr hi.ne'))
  have ht : φ p ∈ φ.target := φ.map_source hp
  have hchart : 0 < complexFibrePartitionChartWeight C σ hSmooth L P i (φ p) := by
    rw [complexFibrePartitionChartWeight_apply C σ hSmooth L P i ht]
    change 0 < P.weight i (φ.symm (φ p))
    rw [φ.left_inv hp]
    exact hi
  have hdensity : 0 < complexFibreSupportedAreaDensity C σ hSmooth L P A i (φ p) :=
    mul_pos hchart (A.positive i.val (φ p) ht)
  have hintegral : 0 < ∫ z : ℂ,
      complexFibreSupportedAreaDensity C σ hSmooth L P A i z :=
    integral_pos_of_integrable_nonneg_nonzero
      (complexFibreSupportedAreaDensity_continuous C σ hSmooth L P A i)
      (complexFibreSupportedAreaDensity_integrable C σ hSmooth L P A i)
      (complexFibreSupportedAreaDensity_nonneg C σ hSmooth L P A i) hdensity.ne'
  have hmass : 0 < ∫⁻ z : ℂ,
      ENNReal.ofReal (complexFibreSupportedAreaDensity C σ hSmooth L P A i z) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (complexFibreSupportedAreaDensity_integrable C σ hSmooth L P A i)
      (Filter.Eventually.of_forall
        (complexFibreSupportedAreaDensity_nonneg C σ hSmooth L P A i))]
    exact ENNReal.ofReal_pos.mpr hintegral
  rw [complexFibreGlobalAreaMeasure_univ]
  exact hmass.trans_le
    (Finset.single_le_sum
      (f := fun j : P.frames => ∫⁻ z : ℂ,
        ENNReal.ofReal (complexFibreSupportedAreaDensity C σ hSmooth L P A j z))
      (fun j _ => zero_le _) (Finset.mem_univ i))

/-- Both bounds are conclusions for the original chart-sum measure. -/
theorem complexFibreGlobalAreaMeasure_univ_pos_lt_top
    (p : ComplexRationalPoint C σ) : 0 < μ univ ∧ μ univ < ∞ := by
  letI := complexFibreGlobalAreaMeasure_isFiniteMeasure C σ hSmooth L P A
  exact ⟨complexFibreGlobalAreaMeasure_univ_pos C σ hSmooth L P A p,
    measure_lt_top μ univ⟩

/-- The literal real total area is strictly positive, so it can be used as
the denominator in subsequent zero-integral normalizations. -/
theorem complexFibreGlobalAreaMeasure_real_univ_pos
    (p : ComplexRationalPoint C σ) : 0 < (μ).real univ := by
  change 0 < (μ univ).toReal
  exact ENNReal.toReal_pos_iff.mpr
    (complexFibreGlobalAreaMeasure_univ_pos_lt_top C σ hSmooth L P A p)

/-- Nonvanishing of the actual real total area, with no volume hypothesis. -/
theorem complexFibreGlobalAreaMeasure_real_univ_ne_zero
    (p : ComplexRationalPoint C σ) : (μ).real univ ≠ 0 :=
  (complexFibreGlobalAreaMeasure_real_univ_pos C σ hSmooth L P A p).ne'

/-- A nonempty original point carrier suffices when no distinguished point
has been chosen. -/
theorem complexFibreGlobalAreaMeasure_univ_pos_lt_top_of_nonempty
    [Nonempty (ComplexRationalPoint C σ)] : 0 < μ univ ∧ μ univ < ∞ :=
  complexFibreGlobalAreaMeasure_univ_pos_lt_top C σ hSmooth L P A
    (Classical.choice inferInstance)

/-- The same nonempty-carrier variant for real total area. -/
theorem complexFibreGlobalAreaMeasure_real_univ_pos_of_nonempty
    [Nonempty (ComplexRationalPoint C σ)] : 0 < (μ).real univ :=
  complexFibreGlobalAreaMeasure_real_univ_pos C σ hSmooth L P A
    (Classical.choice inferInstance)

end ArithCoh.Archimedean
