module

public import RequestProject.Archimedean.ComplexFibreChartJacobian
public import RequestProject.Archimedean.ChartDbarClosure

/-! Actual L2 transport on any compact subset of a genuine chart overlap.
The multiplier bound and positive Jacobian lower bound are constructed by
compactness; the conclusion uses the literal whole-plane test L2 norm. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance compactTransportL2PointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

theorem exists_complexFibreCompactOverlap_multiplier_constants
    (i j : ComplexFibreLineFrameChartIndex C σ L) (S : Set ℂ)
    (hS : IsCompact S)
    (hsub : S ⊆ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source)
    (m : ℂ → ℂ)
    (hm : ContinuousOn m (S)) :
    ∃ A ≥ 0, ∃ δ > 0,
      (∀ z ∈ S,
        ‖m z‖ ^ 2 ≤ A) ∧
      (∀ z ∈ S,
        δ ≤ Complex.normSq (deriv
          ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
            (complexFibreLineFrameChart C σ hSmooth L j)) z)) := by
  let T := (complexFibreLineFrameChart C σ hSmooth L i).symm.trans
    (complexFibreLineFrameChart C σ hSmooth L j)
  obtain ⟨A, hA⟩ := hS.bddAbove_image
    (hm.norm.pow 2)
  have hJ : ContinuousOn (fun z => Complex.normSq (deriv T z)) S :=
    Complex.continuous_normSq.comp_continuousOn
      (((complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth L i j).deriv).continuousOn.mono hsub)
  obtain ⟨δ, hδ, hlower⟩ := hS.exists_forall_le' hJ (fun z hz =>
    Complex.normSq_pos.mpr (complexFibreFrameTransition_deriv_ne_zero C σ hSmooth L
      i j (hsub hz)))
  refine ⟨max A 0, le_max_right _ _, δ, hδ, ?_, hlower⟩
  intro z hz
  exact (hA (mem_image_of_mem _ hz)).trans (le_max_left _ _)

/-- Compact multiplier control and the actual overlap Jacobian give a uniform
bound for every original chart test coefficient. -/
theorem exists_complexFibreCompactOverlap_multiplier_integral_bound
    (i j : ComplexFibreLineFrameChartIndex C σ L) (S : Set ℂ)
    (hS : IsCompact S)
    (hsub : S ⊆ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source)
    (m : ℂ → ℂ)
    (hm : ContinuousOn m (S)) :
    ∃ B ≥ 0, ∀ u : 𝓓((⊤ : Opens ℂ), ℂ),
      (∫ z in S,
        ‖m z *
          u (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
            (complexFibreLineFrameChart C σ hSmooth L j)) z)‖ ^ 2) ≤
        B * ‖chartTestL2 u‖ ^ 2 := by
  obtain ⟨A, hA, δ, hδ, hupper, hlower⟩ :=
    exists_complexFibreCompactOverlap_multiplier_constants C σ hSmooth L i j S hS hsub m hm
  refine ⟨A / δ, div_nonneg hA hδ.le, ?_⟩
  intro u
  let T := (complexFibreLineFrameChart C σ hSmooth L i).symm.trans
    (complexFibreLineFrameChart C σ hSmooth L j)
  have hT : ContinuousOn T S := T.continuousOn.mono hsub
  have hu : ContinuousOn (fun z => u (T z)) S := u.contDiff.continuous.comp_continuousOn hT
  have hJ : ContinuousOn (fun z => Complex.normSq (deriv T z)) S :=
    Complex.continuous_normSq.comp_continuousOn
      (((complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth L i j).deriv).continuousOn.mono hsub)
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
        ← complexFibreFrameTransition_integral_image C σ hSmooth L i j S
          hS.isClosed.measurableSet hsub (fun z => ‖u z‖ ^ 2)]
    _ ≤ (A / δ) * ∫ z : ℂ, ‖u z‖ ^ 2 :=
      mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hfull (Filter.Eventually.of_forall (fun z => sq_nonneg ‖u z‖)))
        (div_nonneg hA hδ.le)
    _ = _ := by rw [chartTestL2_norm_sq]


end ArithCoh.Archimedean
