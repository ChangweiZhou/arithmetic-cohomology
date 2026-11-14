module

public import RequestProject.Jorgenson.Surface.AtlasPort.PartitionEnergy
public import RequestProject.Jorgenson.Surface.AtlasPort.ChartJacobian

/-!
# Actual compact overlap bounds for finite coefficient transport

The carrier is the image of the intersection of the original two partition
supports. Its compactness, overlap inclusion, multiplier bound, and positive
Jacobian lower bound are derived from the actual charts and weights. No norm
comparison or transport estimate is supplied as geometric input.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory

open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


def complexFibrePartitionOverlapCompact
    (P : ComplexFibreFiniteFramePartition 𝔛) (i j : P.frames) : Set ℂ :=
  (complexFibreLineFrameChart 𝔛 i.val) ''
    (tsupport (P.weight i) ∩ tsupport (P.weight j))

theorem complexFibrePartitionOverlapCompact_isCompact
    (P : ComplexFibreFiniteFramePartition 𝔛) (i j : P.frames) :
    IsCompact (complexFibrePartitionOverlapCompact 𝔛 P i j) := by
  letI := (complexRationalPoint_compactSpace 𝔛)
  exact ((isClosed_tsupport (P.weight i)).inter
    (isClosed_tsupport (P.weight j))).isCompact.image_of_continuousOn
      ((complexFibreLineFrameChart 𝔛 i.val).continuousOn.mono
        (fun _ h => P.support i h.1))

theorem complexFibrePartitionOverlapCompact_subset_overlap
    (P : ComplexFibreFiniteFramePartition 𝔛) (i j : P.frames) :
    complexFibrePartitionOverlapCompact 𝔛 P i j ⊆
      ((complexFibreLineFrameChart 𝔛 i.val).symm.trans
        (complexFibreLineFrameChart 𝔛 j.val)).source := by
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨(complexFibreLineFrameChart 𝔛 i.val).map_source
    (P.support i hp.1), ?_⟩
  change (complexFibreLineFrameChart 𝔛 i.val).symm
    ((complexFibreLineFrameChart 𝔛 i.val) p) ∈
      (complexFibreLineFrameChart 𝔛 j.val).source
  rw [(complexFibreLineFrameChart 𝔛 i.val).left_inv (P.support i hp.1)]
  exact P.support j hp.2

theorem complexFibrePartitionOverlapCompact_transition_image
    (P : ComplexFibreFiniteFramePartition 𝔛) (i j : P.frames) :
    ((complexFibreLineFrameChart 𝔛 i.val).symm.trans
        (complexFibreLineFrameChart 𝔛 j.val)) ''
      complexFibrePartitionOverlapCompact 𝔛 P i j =
        complexFibrePartitionOverlapCompact 𝔛 P j i := by
  ext z
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    refine ⟨p, ⟨hp.2, hp.1⟩, ?_⟩
    change _ = (complexFibreLineFrameChart 𝔛 j.val)
      ((complexFibreLineFrameChart 𝔛 i.val).symm
        ((complexFibreLineFrameChart 𝔛 i.val) p))
    rw [(complexFibreLineFrameChart 𝔛 i.val).left_inv (P.support i hp.1)]
  · rintro ⟨p, hp, rfl⟩
    refine ⟨(complexFibreLineFrameChart 𝔛 i.val) p,
      ⟨p, ⟨hp.2, hp.1⟩, rfl⟩, ?_⟩
    change (complexFibreLineFrameChart 𝔛 j.val)
      ((complexFibreLineFrameChart 𝔛 i.val).symm
        ((complexFibreLineFrameChart 𝔛 i.val) p)) = _
    rw [(complexFibreLineFrameChart 𝔛 i.val).left_inv (P.support i hp.2)]

def complexFibrePartitionErrorMultiplier
    (P : ComplexFibreFiniteFramePartition 𝔛) (i j : P.frames) (z : ℂ) : ℂ :=
  chartDbar _ (complexFibrePartitionComplexWeightTest 𝔛 P i) z *
    complexFibreLineFrameCoefficient 𝔛 i.val j.val z

theorem complexFibrePartitionErrorMultiplier_continuousOn
    (P : ComplexFibreFiniteFramePartition 𝔛) (i j : P.frames) :
    ContinuousOn (complexFibrePartitionErrorMultiplier 𝔛 P i j)
      (complexFibrePartitionOverlapCompact 𝔛 P i j) := by
  exact (chartDbar _ (complexFibrePartitionComplexWeightTest 𝔛 P i)).contDiff.continuous.continuousOn.mul
    ((complexFibreLineFrameCoefficient_analyticOnNhd 𝔛 i.val j.val).continuousOn.mono
      (complexFibrePartitionOverlapCompact_subset_overlap 𝔛 P i j))

/-- Both constants come from the compact genuine overlap. The empty-overlap
case is included automatically by the compactness statements. -/
theorem exists_complexFibrePartitionOverlap_transport_constants
    (P : ComplexFibreFiniteFramePartition 𝔛) (i j : P.frames) :
    ∃ A ≥ 0, ∃ δ > 0,
      (∀ z ∈ complexFibrePartitionOverlapCompact 𝔛 P i j,
        ‖complexFibrePartitionErrorMultiplier 𝔛 P i j z‖ ^ 2 ≤ A) ∧
      (∀ z ∈ complexFibrePartitionOverlapCompact 𝔛 P i j,
        δ ≤ Complex.normSq (deriv
          ((complexFibreLineFrameChart 𝔛 i.val).symm.trans
            (complexFibreLineFrameChart 𝔛 j.val)) z)) := by
  let S := complexFibrePartitionOverlapCompact 𝔛 P i j
  let T := (complexFibreLineFrameChart 𝔛 i.val).symm.trans
    (complexFibreLineFrameChart 𝔛 j.val)
  have hS := complexFibrePartitionOverlapCompact_isCompact 𝔛 P i j
  have hsub := complexFibrePartitionOverlapCompact_subset_overlap 𝔛 P i j
  obtain ⟨A, hA⟩ := hS.bddAbove_image
    ((complexFibrePartitionErrorMultiplier_continuousOn 𝔛 P i j).norm.pow 2)
  have hJ : ContinuousOn (fun z => Complex.normSq (deriv T z)) S :=
    Complex.continuous_normSq.comp_continuousOn
      (((complexFibreLineFrameChart_transition_analyticOnNhd 𝔛 i.val j.val).deriv).continuousOn.mono hsub)
  obtain ⟨δ, hδ, hlower⟩ := hS.exists_forall_le' hJ (fun z hz =>
    Complex.normSq_pos.mpr (complexFibreFrameTransition_deriv_ne_zero 𝔛
      i.val j.val (hsub hz)))
  refine ⟨max A 0, le_max_right _ _, δ, hδ, ?_, hlower⟩
  intro z hz
  exact (hA (mem_image_of_mem _ hz)).trans (le_max_left _ _)

set_option maxHeartbeats 800000 in
/-- The actual Jacobian converts every transported chart test coefficient's
error energy to its original L2 energy with a proved, section-independent
constant. This is the quantitative overlap ingredient in the finite bound. -/
theorem exists_complexFibrePartitionOverlap_error_integral_bound
    (P : ComplexFibreFiniteFramePartition 𝔛) (i j : P.frames) :
    ∃ B ≥ 0, ∀ u : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℂ),
      (∫ z in complexFibrePartitionOverlapCompact 𝔛 P i j,
        ‖complexFibrePartitionErrorMultiplier 𝔛 P i j z *
          u (((complexFibreLineFrameChart 𝔛 i.val).symm.trans
            (complexFibreLineFrameChart 𝔛 j.val)) z)‖ ^ 2) ≤
        B * ‖chartTestL2 u‖ ^ 2 := by
  obtain ⟨A, hA, δ, hδ, hupper, hlower⟩ :=
    exists_complexFibrePartitionOverlap_transport_constants 𝔛 P i j
  refine ⟨A / δ, div_nonneg hA hδ.le, ?_⟩
  intro u
  let S := complexFibrePartitionOverlapCompact 𝔛 P i j
  let T := (complexFibreLineFrameChart 𝔛 i.val).symm.trans
    (complexFibreLineFrameChart 𝔛 j.val)
  let m := complexFibrePartitionErrorMultiplier 𝔛 P i j
  have hS := complexFibrePartitionOverlapCompact_isCompact 𝔛 P i j
  have hsub := complexFibrePartitionOverlapCompact_subset_overlap 𝔛 P i j
  have hT : ContinuousOn T S := T.continuousOn.mono hsub
  have hm : ContinuousOn m S := complexFibrePartitionErrorMultiplier_continuousOn 𝔛 P i j
  have hu : ContinuousOn (fun z => u (T z)) S := u.contDiff.continuous.comp_continuousOn hT
  have hJ : ContinuousOn (fun z => Complex.normSq (deriv T z)) S :=
    Complex.continuous_normSq.comp_continuousOn
      (((complexFibreLineFrameChart_transition_analyticOnNhd 𝔛 i.val j.val).deriv).continuousOn.mono hsub)
  have hleft : IntegrableOn (fun z => ‖m z * u (T z)‖ ^ 2) S :=
    ContinuousOn.integrableOn_compact hS ((hm.mul hu).norm.pow 2)
  have hright : IntegrableOn
      (fun z => (A / δ) * (Complex.normSq (deriv T z) * ‖u (T z)‖ ^ 2)) S :=
    ContinuousOn.integrableOn_compact hS (continuousOn_const.mul (hJ.mul (hu.norm.pow 2)))
  have hfull : Integrable (fun z : ℂ => ‖u z‖ ^ 2) :=
    (u.contDiff.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (u.hasCompactSupport.comp_left (g := fun a : ℂ => ‖a‖ ^ 2) (by simp))
  have hpoint : ∀ z ∈ S, ‖m z * u (T z)‖ ^ 2 ≤
      (A / δ) * (Complex.normSq (deriv T z) * ‖u (T z)‖ ^ 2) := by
    intro z hz
    have hratio : A ≤ (A / δ) * Complex.normSq (deriv T z) := by
      calc
        A = (A / δ) * δ := (div_mul_cancel₀ _ hδ.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (hlower z hz) (div_nonneg hA hδ.le)
    rw [norm_mul, mul_pow]
    calc
      _ ≤ A * ‖u (T z)‖ ^ 2 := mul_le_mul_of_nonneg_right (hupper z hz) (sq_nonneg _)
      _ ≤ ((A / δ) * Complex.normSq (deriv T z)) * ‖u (T z)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ ∫ z in S, (A / δ) * (Complex.normSq (deriv T z) * ‖u (T z)‖ ^ 2) :=
      integral_mono_ae hleft hright ((ae_restrict_mem hS.isClosed.measurableSet).mono
        (fun z hz => hpoint z hz))
    _ = (A / δ) * ∫ z in T '' S, ‖u z‖ ^ 2 := by
      rw [integral_const_mul,
        ← complexFibreFrameTransition_integral_image 𝔛 i.val j.val S
          hS.isClosed.measurableSet hsub (fun z => ‖u z‖ ^ 2)]
    _ ≤ (A / δ) * ∫ z : ℂ, ‖u z‖ ^ 2 :=
      mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hfull (Filter.Eventually.of_forall (fun z => sq_nonneg ‖u z‖)))
        (div_nonneg hA hδ.le)
    _ = _ := by rw [chartTestL2_norm_sq]

end ArithCoh.Archimedean.AtlasPort