module

public import RequestProject.Archimedean.ComplexFibreIntegratedFiniteEquivalence
public import RequestProject.Archimedean.ComplexFibreFiniteCoefficientReconstruction
public import RequestProject.Archimedean.ComplexFibreChartJacobian
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.Sequences

/-!
# Actual overlap compatibility of completed line coefficients

The genuine inverse coordinate transition takes null sets to null sets by
real differentiability. This permits almost-everywhere pullback without
postulating a bounded global L2 composition operator. Smooth approximation in
the actual Hilbert completion and two successive subsequences then establish
the weighted overlap identity for every completed section.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance lineL2OverlapCompatibilityPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- Null exceptional sets pull back through the literal analytic transition.
The proof uses differentiability of its actual inverse. -/
theorem complexFibreFrameTransition_ae_pullback
    (i j : ComplexFibreLineFrameChartIndex C σ L) {p : ℂ → Prop}
    (hp : ∀ᵐ z ∂volume, p z) :
    ∀ᵐ z ∂volume.restrict
      ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)).source,
      p (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)) z) := by
  let T := (complexFibreLineFrameChart C σ hSmooth L i).symm.trans
    (complexFibreLineFrameChart C σ hSmooth L j)
  have hnull : volume {z : ℂ | ¬ p z} = 0 := ae_iff.mp hp
  have hinv : DifferentiableOn ℝ T.symm T.target := by
    intro z hz
    exact (complexFibreFrameTransition_hasDerivAt C σ hSmooth L j i hz).complexToReal_fderiv.differentiableAt.differentiableWithinAt
  have himage : volume (T.symm '' (T.target ∩ {z : ℂ | ¬ p z})) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (hinv.mono inter_subset_left) (measure_mono_null inter_subset_right hnull)
  apply (ae_restrict_iff' T.open_source.measurableSet).mpr
  apply ae_iff.mpr
  apply measure_mono_null (t := T.symm '' (T.target ∩ {z : ℂ | ¬ p z})) _ himage
  intro z hz
  have hz' : z ∈ T.source ∧ ¬ p (T z) := by
    simpa only [Set.mem_setOf_eq, Classical.not_imp] using hz
  exact ⟨T z, ⟨T.map_source hz'.1, hz'.2⟩, T.left_inv hz'.1⟩

/-- Pull back an almost-everywhere assertion on any target subset, retaining
the target-membership condition on the actual overlap. -/
theorem complexFibreFrameTransition_ae_pullback_restrict
    (i j : ComplexFibreLineFrameChartIndex C σ L) {t : Set ℂ} {p : ℂ → Prop}
    (hp : ∀ᵐ z ∂volume.restrict t, p z) :
    ∀ᵐ z ∂volume.restrict
      ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)).source,
      ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)) z ∈ t →
      p (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)) z) :=
  complexFibreFrameTransition_ae_pullback C σ hSmooth L i j
    (ae_imp_of_ae_restrict hp)

/-- Restricted pullback on a measurable source set mapping into the target
set. In particular this applies to the positive-weight open chart domains. -/
theorem complexFibreFrameTransition_ae_pullback_mapsTo
    (i j : ComplexFibreLineFrameChartIndex C σ L) {s t : Set ℂ}
    (hs : MeasurableSet s)
    (hsub : s ⊆ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source)
    (hmap : MapsTo ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)) s t)
    {p : ℂ → Prop} (hp : ∀ᵐ z ∂volume.restrict t, p z) :
    ∀ᵐ z ∂volume.restrict s,
      p (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)) z) := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
    (complexFibreFrameTransition_ae_pullback_restrict C σ hSmooth L i j hp),
    ae_restrict_mem hs] with z hz hzs
  exact hz (hmap hzs)

/-- The exact original smooth partition coefficients satisfy the weighted
frame law pointwise on the original overlap. -/
theorem complexFibrePartitionCoefficientTest_weighted_overlap
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i j : P.frames) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j.val)).source) :
    (P.weight j ((complexFibreLineFrameChart C σ hSmooth L i.val).symm z) : ℂ) *
        complexFibrePartitionCoefficientTest C σ hSmooth L P i f z =
      (P.weight i ((complexFibreLineFrameChart C σ hSmooth L i.val).symm z) : ℂ) *
        (complexFibreLineFrameCoefficient C σ hSmooth L i.val j.val z *
          complexFibrePartitionCoefficientTest C σ hSmooth L P j f
            (((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
              (complexFibreLineFrameChart C σ hSmooth L j.val)) z)) := by
  rw [complexFibrePartitionCoefficientTest_apply C σ hSmooth L P i f hz.1,
    complexFibrePartitionCoefficientTest_transport C σ hSmooth L P f i.val j hz.1]
  simp only [Complex.real_smul]
  ring

/-- The literal finite L2 coordinates of a smooth input obey the same law,
with the null exceptional set in the second chart pulled back geometrically. -/
theorem complexFibreFiniteL2Coordinates_weighted_overlap
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i j : P.frames) :
    ∀ᵐ z ∂volume.restrict
      ((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j.val)).source,
      (P.weight j ((complexFibreLineFrameChart C σ hSmooth L i.val).symm z) : ℂ) *
          complexFibreFiniteL2Coordinates C σ hSmooth L P f i z =
        (P.weight i ((complexFibreLineFrameChart C σ hSmooth L i.val).symm z) : ℂ) *
          (complexFibreLineFrameCoefficient C σ hSmooth L i.val j.val z *
            complexFibreFiniteL2Coordinates C σ hSmooth L P f j
              (((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
                (complexFibreLineFrameChart C σ hSmooth L j.val)) z)) := by
  let T := (complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
    (complexFibreLineFrameChart C σ hSmooth L j.val)
  filter_upwards [ae_restrict_of_ae
    (coeFn_chartTestL2 (complexFibrePartitionCoefficientTest C σ hSmooth L P i f)),
    complexFibreFrameTransition_ae_pullback C σ hSmooth L i.val j.val
      (coeFn_chartTestL2 (complexFibrePartitionCoefficientTest C σ hSmooth L P j f)),
    ae_restrict_mem T.open_source.measurableSet] with z hi hj hz
  change (P.weight j ((complexFibreLineFrameChart C σ hSmooth L i.val).symm z) : ℂ) *
      chartTestL2 (complexFibrePartitionCoefficientTest C σ hSmooth L P i f) z =
    (P.weight i ((complexFibreLineFrameChart C σ hSmooth L i.val).symm z) : ℂ) *
      (complexFibreLineFrameCoefficient C σ hSmooth L i.val j.val z *
        chartTestL2 (complexFibrePartitionCoefficientTest C σ hSmooth L P j f) (T z))
  rw [hi, hj]
  exact complexFibrePartitionCoefficientTest_weighted_overlap C σ hSmooth L P f i j hz

/-- Weighted compatibility is a theorem of the actual Hilbert completion.
It is obtained from a genuine dense smooth sequence, not assumed as data. -/
theorem complexFibreLineL2FiniteCoordinates_weighted_overlap
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f : ComplexFibreLineL2 C σ hSmooth L P A H) (i j : P.frames) :
    ∀ᵐ z ∂volume.restrict
      ((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j.val)).source,
      (P.weight j ((complexFibreLineFrameChart C σ hSmooth L i.val).symm z) : ℂ) *
          complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f i z =
        (P.weight i ((complexFibreLineFrameChart C σ hSmooth L i.val).symm z) : ℂ) *
          (complexFibreLineFrameCoefficient C σ hSmooth L i.val j.val z *
            complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f j
              (((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
                (complexFibreLineFrameChart C σ hSmooth L j.val)) z)) := by
  let E := complexFibreLineL2Embedding C σ hSmooth L P A H
  let Q := complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H
  let q := Q f
  let T := (complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
    (complexFibreLineFrameChart C σ hSmooth L j.val)
  obtain ⟨v, hv, hvf⟩ := mem_closure_iff_seq_limit.mp
    (complexFibreLineL2Embedding_denseRange C σ hSmooth L P A H f)
  choose u hu using hv
  have huf : Tendsto (fun n => E (u n)) atTop (𝓝 f) := by
    simpa only [E, hu] using hvf
  let s := fun n => complexFibreLineEnergySectionEquiv C σ hSmooth L P A H (u n)
  let qs := fun n => complexFibreFiniteL2Coordinates C σ hSmooth L P (s n)
  have hqs : Tendsto qs atTop (𝓝 q) := by
    have h := (Q.continuous.tendsto f).comp huf
    simpa only [Function.comp_def, Q, E, qs, s, q,
      complexFibreLineL2FiniteCoordinates_coe] using h
  have hi : Tendsto (fun n => qs n i) atTop (𝓝 (q i)) :=
    ((continuous_apply i).tendsto q).comp hqs
  obtain ⟨a, ha, hia⟩ := (tendstoInMeasure_of_tendsto_Lp hi).exists_seq_tendsto_ae
  have hj : Tendsto (fun n => qs (a n) j) atTop (𝓝 (q j)) :=
    (((continuous_apply j).tendsto q).comp hqs).comp ha.tendsto_atTop
  obtain ⟨b, hb, hjb⟩ := (tendstoInMeasure_of_tendsto_Lp hj).exists_seq_tendsto_ae
  have hlaw : ∀ᵐ z ∂volume.restrict T.source, ∀ n : ℕ,
      (P.weight j ((complexFibreLineFrameChart C σ hSmooth L i.val).symm z) : ℂ) *
          qs (a (b n)) i z =
        (P.weight i ((complexFibreLineFrameChart C σ hSmooth L i.val).symm z) : ℂ) *
          (complexFibreLineFrameCoefficient C σ hSmooth L i.val j.val z *
            qs (a (b n)) j (T z)) := by
    exact ae_all_iff.mpr (fun n =>
      complexFibreFiniteL2Coordinates_weighted_overlap C σ hSmooth L P (s (a (b n))) i j)
  filter_upwards [ae_restrict_of_ae hia,
    complexFibreFrameTransition_ae_pullback C σ hSmooth L i.val j.val hjb,
    hlaw] with z hzi hzj hzeq
  have hleft := Filter.Tendsto.const_mul
    (P.weight j ((complexFibreLineFrameChart C σ hSmooth L i.val).symm z) : ℂ)
    (hzi.comp hb.tendsto_atTop)
  have hright := Filter.Tendsto.const_mul
    (P.weight i ((complexFibreLineFrameChart C σ hSmooth L i.val).symm z) : ℂ)
    (Filter.Tendsto.const_mul
      (complexFibreLineFrameCoefficient C σ hSmooth L i.val j.val z) hzj)
  exact tendsto_nhds_unique_of_eventuallyEq hleft hright (Eventually.of_forall hzeq)

end ArithCoh.Archimedean
