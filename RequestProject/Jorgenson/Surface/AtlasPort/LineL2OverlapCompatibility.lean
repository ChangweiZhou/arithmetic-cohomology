module

public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedFiniteEquivalence
public import RequestProject.Jorgenson.Surface.AtlasPort.FiniteCoefficientReconstruction
public import RequestProject.Jorgenson.Surface.AtlasPort.ChartJacobian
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

open CategoryTheory TopologicalSpace Set MeasureTheory Filter

open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort
variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


/-- Null exceptional sets pull back through the literal analytic transition.
The proof uses differentiability of its actual inverse. -/
theorem complexFibreFrameTransition_ae_pullback
    (i j : 𝔛.ι) {p : ℂ → Prop}
    (hp : ∀ᵐ z ∂volume, p z) :
    ∀ᵐ z ∂volume.restrict
      ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)).source,
      p (((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)) z) := by
  let T := (complexFibreLineFrameChart 𝔛 i).symm.trans
    (complexFibreLineFrameChart 𝔛 j)
  have hnull : volume {z : ℂ | ¬ p z} = 0 := ae_iff.mp hp
  have hinv : DifferentiableOn ℝ T.symm T.target := by
    intro z hz
    exact (complexFibreFrameTransition_hasDerivAt 𝔛 j i hz).complexToReal_fderiv.differentiableAt.differentiableWithinAt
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
    (i j : 𝔛.ι) {t : Set ℂ} {p : ℂ → Prop}
    (hp : ∀ᵐ z ∂volume.restrict t, p z) :
    ∀ᵐ z ∂volume.restrict
      ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)).source,
      ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)) z ∈ t →
      p (((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)) z) :=
  complexFibreFrameTransition_ae_pullback 𝔛 i j
    (ae_imp_of_ae_restrict hp)

/-- Restricted pullback on a measurable source set mapping into the target
set. In particular this applies to the positive-weight open chart domains. -/
theorem complexFibreFrameTransition_ae_pullback_mapsTo
    (i j : 𝔛.ι) {s t : Set ℂ}
    (hs : MeasurableSet s)
    (hsub : s ⊆ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source)
    (hmap : MapsTo ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)) s t)
    {p : ℂ → Prop} (hp : ∀ᵐ z ∂volume.restrict t, p z) :
    ∀ᵐ z ∂volume.restrict s,
      p (((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)) z) := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
    (complexFibreFrameTransition_ae_pullback_restrict 𝔛 i j hp),
    ae_restrict_mem hs] with z hz hzs
  exact hz (hmap hzs)

/-- The exact original smooth partition coefficients satisfy the weighted
frame law pointwise on the original overlap. -/
theorem complexFibrePartitionCoefficientTest_weighted_overlap
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (i j : P.frames) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart 𝔛 i.val).symm.trans
      (complexFibreLineFrameChart 𝔛 j.val)).source) :
    (P.weight j ((complexFibreLineFrameChart 𝔛 i.val).symm z) : ℂ) *
        complexFibrePartitionCoefficientTest 𝔛 P i f z =
      (P.weight i ((complexFibreLineFrameChart 𝔛 i.val).symm z) : ℂ) *
        (complexFibreLineFrameCoefficient 𝔛 i.val j.val z *
          complexFibrePartitionCoefficientTest 𝔛 P j f
            (((complexFibreLineFrameChart 𝔛 i.val).symm.trans
              (complexFibreLineFrameChart 𝔛 j.val)) z)) := by
  rw [complexFibrePartitionCoefficientTest_apply 𝔛 P i f hz.1,
    complexFibrePartitionCoefficientTest_transport 𝔛 P f i.val j hz.1]
  simp only [Complex.real_smul]
  ring

/-- The literal finite L2 coordinates of a smooth input obey the same law,
with the null exceptional set in the second chart pulled back geometrically. -/
theorem complexFibreFiniteL2Coordinates_weighted_overlap
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (i j : P.frames) :
    ∀ᵐ z ∂volume.restrict
      ((complexFibreLineFrameChart 𝔛 i.val).symm.trans
        (complexFibreLineFrameChart 𝔛 j.val)).source,
      (P.weight j ((complexFibreLineFrameChart 𝔛 i.val).symm z) : ℂ) *
          complexFibreFiniteL2Coordinates 𝔛 P f i z =
        (P.weight i ((complexFibreLineFrameChart 𝔛 i.val).symm z) : ℂ) *
          (complexFibreLineFrameCoefficient 𝔛 i.val j.val z *
            complexFibreFiniteL2Coordinates 𝔛 P f j
              (((complexFibreLineFrameChart 𝔛 i.val).symm.trans
                (complexFibreLineFrameChart 𝔛 j.val)) z)) := by
  let T := (complexFibreLineFrameChart 𝔛 i.val).symm.trans
    (complexFibreLineFrameChart 𝔛 j.val)
  filter_upwards [ae_restrict_of_ae
    (coeFn_chartTestL2 (complexFibrePartitionCoefficientTest 𝔛 P i f)),
    complexFibreFrameTransition_ae_pullback 𝔛 i.val j.val
      (coeFn_chartTestL2 (complexFibrePartitionCoefficientTest 𝔛 P j f)),
    ae_restrict_mem T.open_source.measurableSet] with z hi hj hz
  change (P.weight j ((complexFibreLineFrameChart 𝔛 i.val).symm z) : ℂ) *
      chartTestL2 (complexFibrePartitionCoefficientTest 𝔛 P i f) z =
    (P.weight i ((complexFibreLineFrameChart 𝔛 i.val).symm z) : ℂ) *
      (complexFibreLineFrameCoefficient 𝔛 i.val j.val z *
        chartTestL2 (complexFibrePartitionCoefficientTest 𝔛 P j f) (T z))
  rw [hi, hj]
  exact complexFibrePartitionCoefficientTest_weighted_overlap 𝔛 P f i j hz

/-- Weighted compatibility is a theorem of the actual Hilbert completion.
It is obtained from a genuine dense smooth sequence, not assumed as data. -/
theorem complexFibreLineL2FiniteCoordinates_weighted_overlap
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : ComplexFibreLineL2 𝔛 P A H) (i j : P.frames) :
    ∀ᵐ z ∂volume.restrict
      ((complexFibreLineFrameChart 𝔛 i.val).symm.trans
        (complexFibreLineFrameChart 𝔛 j.val)).source,
      (P.weight j ((complexFibreLineFrameChart 𝔛 i.val).symm z) : ℂ) *
          complexFibreLineL2FiniteCoordinates 𝔛 P A H f i z =
        (P.weight i ((complexFibreLineFrameChart 𝔛 i.val).symm z) : ℂ) *
          (complexFibreLineFrameCoefficient 𝔛 i.val j.val z *
            complexFibreLineL2FiniteCoordinates 𝔛 P A H f j
              (((complexFibreLineFrameChart 𝔛 i.val).symm.trans
                (complexFibreLineFrameChart 𝔛 j.val)) z)) := by
  let E := complexFibreLineL2Embedding 𝔛 P A H
  let Q := complexFibreLineL2FiniteCoordinates 𝔛 P A H
  let q := Q f
  let T := (complexFibreLineFrameChart 𝔛 i.val).symm.trans
    (complexFibreLineFrameChart 𝔛 j.val)
  obtain ⟨v, hv, hvf⟩ := mem_closure_iff_seq_limit.mp
    (complexFibreLineL2Embedding_denseRange 𝔛 P A H f)
  choose u hu using hv
  have huf : Tendsto (fun n => E (u n)) atTop (𝓝 f) := by
    simpa only [E, hu] using hvf
  let s := fun n => complexFibreLineEnergySectionEquiv 𝔛 P A H (u n)
  let qs := fun n => complexFibreFiniteL2Coordinates 𝔛 P (s n)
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
      (P.weight j ((complexFibreLineFrameChart 𝔛 i.val).symm z) : ℂ) *
          qs (a (b n)) i z =
        (P.weight i ((complexFibreLineFrameChart 𝔛 i.val).symm z) : ℂ) *
          (complexFibreLineFrameCoefficient 𝔛 i.val j.val z *
            qs (a (b n)) j (T z)) := by
    exact ae_all_iff.mpr (fun n =>
      complexFibreFiniteL2Coordinates_weighted_overlap 𝔛 P (s (a (b n))) i j)
  filter_upwards [ae_restrict_of_ae hia,
    complexFibreFrameTransition_ae_pullback 𝔛 i.val j.val hjb,
    hlaw] with z hzi hzj hzeq
  have hleft := Filter.Tendsto.const_mul
    (P.weight j ((complexFibreLineFrameChart 𝔛 i.val).symm z) : ℂ)
    (hzi.comp hb.tendsto_atTop)
  have hright := Filter.Tendsto.const_mul
    (P.weight i ((complexFibreLineFrameChart 𝔛 i.val).symm z) : ℂ)
    (Filter.Tendsto.const_mul
      (complexFibreLineFrameCoefficient 𝔛 i.val j.val z) hzj)
  exact tendsto_nhds_unique_of_eventuallyEq hleft hright (Eventually.of_forall hzeq)

end ArithCoh.Archimedean.AtlasPort