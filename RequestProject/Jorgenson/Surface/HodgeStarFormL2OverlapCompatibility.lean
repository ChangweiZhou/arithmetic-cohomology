module

public import RequestProject.Jorgenson.Surface.AtlasPort.LineL2OverlapCompatibility
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedFiniteFormEquivalence
public import RequestProject.Jorgenson.Surface.AtlasPort.FiniteFormReconstruction

/-!
# Actual overlap compatibility of completed one-form coefficients

The original smooth form transition is the actual line-frame coefficient
multiplied by the conjugate chart derivative. Its weighted partition identity
passes to the genuine integrated form completion by smooth approximation and
two almost-everywhere convergent subsequences. Null exceptional sets pull back
through the actual inverse analytic chart transition using the accepted
geometric pullback theorem. No overlap compatibility is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory Filter

open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort.HodgeStar

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


/-- The exact original smooth partition coefficients satisfy the weighted
frame law pointwise on the original overlap. -/
theorem complexFibrePartitionFormTest_weighted_overlap
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (f : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤)
    (i j : P.frames) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart 𝔛 i.val).symm.trans
      (complexFibreLineFrameChart 𝔛 j.val)).source) :
    (P.weight j ((complexFibreLineFrameChart 𝔛 i.val).symm z) : ℂ) *
        complexFibrePartitionFormTest 𝔛 P i f z =
      (P.weight i ((complexFibreLineFrameChart 𝔛 i.val).symm z) : ℂ) *
        (complexFibreFormFrameCoefficient 𝔛 i.val j.val z *
          complexFibrePartitionFormTest 𝔛 P j f
            (((complexFibreLineFrameChart 𝔛 i.val).symm.trans
              (complexFibreLineFrameChart 𝔛 j.val)) z)) := by
  rw [complexFibrePartitionFormTest_apply 𝔛 P i f hz.1,
    complexFibrePartitionFormTest_transport 𝔛 P f i.val j hz.1]
  simp only [Complex.real_smul]
  ring

/-- The literal finite L2 coordinates of a smooth input obey the same law,
with the null exceptional set in the second chart pulled back geometrically. -/
theorem complexFibreFiniteFormL2Coordinates_weighted_overlap
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (f : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤)
    (i j : P.frames) :
    ∀ᵐ z ∂volume.restrict
      ((complexFibreLineFrameChart 𝔛 i.val).symm.trans
        (complexFibreLineFrameChart 𝔛 j.val)).source,
      (P.weight j ((complexFibreLineFrameChart 𝔛 i.val).symm z) : ℂ) *
          complexFibreFiniteFormL2Coordinates 𝔛 P f i z =
        (P.weight i ((complexFibreLineFrameChart 𝔛 i.val).symm z) : ℂ) *
          (complexFibreFormFrameCoefficient 𝔛 i.val j.val z *
            complexFibreFiniteFormL2Coordinates 𝔛 P f j
              (((complexFibreLineFrameChart 𝔛 i.val).symm.trans
                (complexFibreLineFrameChart 𝔛 j.val)) z)) := by
  let T := (complexFibreLineFrameChart 𝔛 i.val).symm.trans
    (complexFibreLineFrameChart 𝔛 j.val)
  filter_upwards [ae_restrict_of_ae
    (coeFn_chartTestL2 (complexFibrePartitionFormTest 𝔛 P i f)),
    complexFibreFrameTransition_ae_pullback 𝔛 i.val j.val
      (coeFn_chartTestL2 (complexFibrePartitionFormTest 𝔛 P j f)),
    ae_restrict_mem T.open_source.measurableSet] with z hi hj hz
  change (P.weight j ((complexFibreLineFrameChart 𝔛 i.val).symm z) : ℂ) *
      chartTestL2 (complexFibrePartitionFormTest 𝔛 P i f) z =
    (P.weight i ((complexFibreLineFrameChart 𝔛 i.val).symm z) : ℂ) *
      (complexFibreFormFrameCoefficient 𝔛 i.val j.val z *
        chartTestL2 (complexFibrePartitionFormTest 𝔛 P j f) (T z))
  rw [hi, hj]
  exact complexFibrePartitionFormTest_weighted_overlap 𝔛 P f i j hz

/-- Weighted compatibility is a theorem of the actual Hilbert completion.
It is obtained from a genuine dense smooth sequence, not assumed as data. -/
theorem complexFibreFormL2FiniteCoordinates_weighted_overlap
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : ComplexFibreFormL2 𝔛 P H) (i j : P.frames) :
    ∀ᵐ z ∂volume.restrict
      ((complexFibreLineFrameChart 𝔛 i.val).symm.trans
        (complexFibreLineFrameChart 𝔛 j.val)).source,
      (P.weight j ((complexFibreLineFrameChart 𝔛 i.val).symm z) : ℂ) *
          complexFibreFormL2FiniteCoordinates 𝔛 P H f i z =
        (P.weight i ((complexFibreLineFrameChart 𝔛 i.val).symm z) : ℂ) *
          (complexFibreFormFrameCoefficient 𝔛 i.val j.val z *
            complexFibreFormL2FiniteCoordinates 𝔛 P H f j
              (((complexFibreLineFrameChart 𝔛 i.val).symm.trans
                (complexFibreLineFrameChart 𝔛 j.val)) z)) := by
  let E := complexFibreFormL2Embedding 𝔛 P H
  let Q := complexFibreFormL2FiniteCoordinates 𝔛 P H
  let q := Q f
  let T := (complexFibreLineFrameChart 𝔛 i.val).symm.trans
    (complexFibreLineFrameChart 𝔛 j.val)
  obtain ⟨v, hv, hvf⟩ := mem_closure_iff_seq_limit.mp
    (complexFibreFormL2Embedding_denseRange 𝔛 P H f)
  choose u hu using hv
  have huf : Tendsto (fun n => E (u n)) atTop (𝓝 f) := by
    simpa only [E, hu] using hvf
  let s := fun n => complexFibreFormEnergySectionEquiv 𝔛 P H (u n)
  let qs := fun n => complexFibreFiniteFormL2Coordinates 𝔛 P (s n)
  have hqs : Tendsto qs atTop (𝓝 q) := by
    have h := (Q.continuous.tendsto f).comp huf
    simpa only [Function.comp_def, Q, E, qs, s, q,
      complexFibreFormL2FiniteCoordinates_coe] using h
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
          (complexFibreFormFrameCoefficient 𝔛 i.val j.val z *
            qs (a (b n)) j (T z)) := by
    exact ae_all_iff.mpr (fun n =>
      complexFibreFiniteFormL2Coordinates_weighted_overlap 𝔛 P (s (a (b n))) i j)
  filter_upwards [ae_restrict_of_ae hia,
    complexFibreFrameTransition_ae_pullback 𝔛 i.val j.val hjb,
    hlaw] with z hzi hzj hzeq
  have hleft := Filter.Tendsto.const_mul
    (P.weight j ((complexFibreLineFrameChart 𝔛 i.val).symm z) : ℂ)
    (hzi.comp hb.tendsto_atTop)
  have hright := Filter.Tendsto.const_mul
    (P.weight i ((complexFibreLineFrameChart 𝔛 i.val).symm z) : ℂ)
    (Filter.Tendsto.const_mul
      (complexFibreFormFrameCoefficient 𝔛 i.val j.val z) hzj)
  exact tendsto_nhds_unique_of_eventuallyEq hleft hright (Eventually.of_forall hzeq)

end ArithCoh.Archimedean.AtlasPort.HodgeStar