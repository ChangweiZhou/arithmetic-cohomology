module

public import RequestProject.Jorgenson.Surface.AtlasPort.ChartJacobian
public import RequestProject.Archimedean.ChartDbarClosure

/-! Actual L2 transport on any compact subset of a genuine chart overlap.
The multiplier bound and positive Jacobian lower bound are constructed by
compactness; the conclusion uses the literal whole-plane test L2 norm. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory Filter

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


theorem exists_complexFibreCompactOverlap_multiplier_constants
    (i j : 𝔛.ι) (S : Set ℂ)
    (hS : IsCompact S)
    (hsub : S ⊆ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source)
    (m : ℂ → ℂ)
    (hm : ContinuousOn m (S)) :
    ∃ A ≥ 0, ∃ δ > 0,
      (∀ z ∈ S,
        ‖m z‖ ^ 2 ≤ A) ∧
      (∀ z ∈ S,
        δ ≤ Complex.normSq (deriv
          ((complexFibreLineFrameChart 𝔛 i).symm.trans
            (complexFibreLineFrameChart 𝔛 j)) z)) := by
  let T := (complexFibreLineFrameChart 𝔛 i).symm.trans
    (complexFibreLineFrameChart 𝔛 j)
  obtain ⟨A, hA⟩ := hS.bddAbove_image
    (hm.norm.pow 2)
  have hJ : ContinuousOn (fun z => Complex.normSq (deriv T z)) S :=
    Complex.continuous_normSq.comp_continuousOn
      (((complexFibreLineFrameChart_transition_analyticOnNhd 𝔛 i j).deriv).continuousOn.mono hsub)
  obtain ⟨δ, hδ, hlower⟩ := hS.exists_forall_le' hJ (fun z hz =>
    Complex.normSq_pos.mpr (complexFibreFrameTransition_deriv_ne_zero 𝔛
      i j (hsub hz)))
  refine ⟨max A 0, le_max_right _ _, δ, hδ, ?_, hlower⟩
  intro z hz
  exact (hA (mem_image_of_mem _ hz)).trans (le_max_left _ _)

/-- Compact multiplier control and the actual overlap Jacobian give a uniform
bound for every original chart test coefficient. -/
theorem exists_complexFibreCompactOverlap_multiplier_integral_bound
    (i j : 𝔛.ι) (S : Set ℂ)
    (hS : IsCompact S)
    (hsub : S ⊆ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source)
    (m : ℂ → ℂ)
    (hm : ContinuousOn m (S)) :
    ∃ B ≥ 0, ∀ u : 𝓓((⊤ : Opens ℂ), ℂ),
      (∫ z in S,
        ‖m z *
          u (((complexFibreLineFrameChart 𝔛 i).symm.trans
            (complexFibreLineFrameChart 𝔛 j)) z)‖ ^ 2) ≤
        B * ‖chartTestL2 u‖ ^ 2 := by
  obtain ⟨A, hA, δ, hδ, hupper, hlower⟩ :=
    exists_complexFibreCompactOverlap_multiplier_constants 𝔛 i j S hS hsub m hm
  refine ⟨A / δ, div_nonneg hA hδ.le, ?_⟩
  intro u
  let T := (complexFibreLineFrameChart 𝔛 i).symm.trans
    (complexFibreLineFrameChart 𝔛 j)
  have hT : ContinuousOn T S := T.continuousOn.mono hsub
  have hu : ContinuousOn (fun z => u (T z)) S := u.contDiff.continuous.comp_continuousOn hT
  have hJ : ContinuousOn (fun z => Complex.normSq (deriv T z)) S :=
    Complex.continuous_normSq.comp_continuousOn
      (((complexFibreLineFrameChart_transition_analyticOnNhd 𝔛 i j).deriv).continuousOn.mono hsub)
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
        ← complexFibreFrameTransition_integral_image 𝔛 i j S
          hS.isClosed.measurableSet hsub (fun z => ‖u z‖ ^ 2)]
    _ ≤ (A / δ) * ∫ z : ℂ, ‖u z‖ ^ 2 :=
      mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hfull (Filter.Eventually.of_forall (fun z => sq_nonneg ‖u z‖)))
        (div_nonneg hA hδ.le)
    _ = _ := by rw [chartTestL2_norm_sq]


end ArithCoh.Archimedean.AtlasPort