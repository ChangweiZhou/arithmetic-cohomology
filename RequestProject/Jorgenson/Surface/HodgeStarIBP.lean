module

public import RequestProject.Jorgenson.Surface.HodgeStarPairing

/-!
# The Hodge-star integration by parts on the actual operator domains

`smooth_ibp`: for smooth sections `f` (metric `A, H₁`) and `s` (metric `A, H₂`),
`⟪∂̄ f, ⋆⁻¹ s⟫ = -⟪f, ⋆ ∂̄ s⟫`. `domain_ibp`: the same identity for all `u ∈ dom ∂̄_{A,H₁}` and
`s ∈ dom ∂̄_{A,H₂}` (closures of the smooth graphs), with the Hilbert Hodge stars
`hodgeStar A H₁ H₂ : L²-forms(H₁) ≃ L²(A, H₂)` and `hodgeStar A H₂ H₁ : L²-forms(H₂) ≃ L²(A, H₁)`.
-/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate ContDiff Distributions Topology

set_option linter.unusedSectionVars false

namespace ArithCoh.Archimedean.AtlasPort.HodgeStar

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}
  (P : ComplexFibreFiniteFramePartition 𝔛) (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H H₁ H₂ : ComplexFibreSmoothLineCoefficientMetric 𝔛)

theorem formPairing_sum_left {ι : Type*} (s : Finset ι)
    (om : ι → complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤)
    (η : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) :
    complexFibreIntegratedFormPairing 𝔛 P H (∑ k ∈ s, om k) η =
      ∑ k ∈ s, complexFibreIntegratedFormPairing 𝔛 P H (om k) η := by
  rw [← complexFibreSmoothFormToL2_inner, map_sum, sum_inner]
  simp_rw [complexFibreSmoothFormToL2_inner]

theorem linePairing_sum_left {ι : Type*} (s : Finset ι)
    (f : ι → complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (g : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    complexFibreIntegratedLinePairing 𝔛 P A H (∑ k ∈ s, f k) g =
      ∑ k ∈ s, complexFibreIntegratedLinePairing 𝔛 P A H (f k) g := by
  have h := fun (a b : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) =>
    complexFibreLineL2Embedding_inner 𝔛 P A H a b
  change ∀ a b, ⟪complexFibreLineL2Embedding 𝔛 P A H a, complexFibreLineL2Embedding 𝔛 P A H b⟫_ℂ =
    complexFibreIntegratedLinePairing 𝔛 P A H a b at h
  rw [← h, map_sum, sum_inner]
  simp_rw [h]

/-- A closed property of graph pairs holding on the smooth graph holds on the whole graph. -/
theorem graph_induction {Q : ComplexFibreLineL2 𝔛 P A H × ComplexFibreFormL2 𝔛 P H → Prop}
    (hQ : IsClosed {p | Q p})
    (hsm : ∀ f : ComplexFibreLineEnergySection 𝔛 P A H,
      Q (complexFibreLineL2Embedding 𝔛 P A H f, complexFibreLineL2SmoothDbar 𝔛 P H A f))
    (u : (complexFibreIntegratedDbarOperator 𝔛 P A H).domain) :
    Q ((u : ComplexFibreLineL2 𝔛 P A H), complexFibreIntegratedDbarOperator 𝔛 P A H u) := by
  have hg := (complexFibreIntegratedDbarOperator 𝔛 P A H).mem_graph u
  rw [complexFibreIntegratedDbarOperator_graph] at hg
  change WithLp.toLp 2 ((u : ComplexFibreLineL2 𝔛 P A H),
    complexFibreIntegratedDbarOperator 𝔛 P A H u) ∈
      complexFibreIntegratedGlobalGraph 𝔛 P A H at hg
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ (ComplexFibreLineL2 𝔛 P A H)
    (ComplexFibreFormL2 𝔛 P H)
  have hc : IsClosed {q : ComplexFibreIntegratedGraphAmbient 𝔛 P A H | Q (e q)} :=
    hQ.preimage e.continuous
  have hsub : (LinearMap.range (complexFibreIntegratedGlobalGraphCoordinates 𝔛 P A H) :
      Set (ComplexFibreIntegratedGraphAmbient 𝔛 P A H)) ⊆ {q | Q (e q)} := by
    rintro _ ⟨f, rfl⟩
    exact hsm f
  have hcl := closure_minimal hsub hc
  have hmem : WithLp.toLp 2 ((u : ComplexFibreLineL2 𝔛 P A H),
      complexFibreIntegratedDbarOperator 𝔛 P A H u) ∈
      closure (LinearMap.range (complexFibreIntegratedGlobalGraphCoordinates 𝔛 P A H) :
        Set (ComplexFibreIntegratedGraphAmbient 𝔛 P A H)) := by
    rw [← Submodule.topologicalClosure_coe]
    exact hg
  exact hcl hmem

section Dual

variable (hdual : ∀ i z, z ∈ (complexFibreLineFrameChart 𝔛 i).target →
  H₂.weight i z * (A.weight i z * H₁.weight i z) = 1)
include hdual

/-- **Smooth integration by parts for the Hodge star.** -/
theorem smooth_ibp (hS : IsSpinLine 𝔛) (f s : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    complexFibreIntegratedFormPairing 𝔛 P H₁ (complexFibreOpenLineDbar 𝔛 ⊤ f)
        (hodgeForm A H₂ hS s) =
      -complexFibreIntegratedLinePairing 𝔛 P A H₁ f
        (hodgeSection H₂ hS (complexFibreOpenLineDbar 𝔛 ⊤ s)) := by
  conv_lhs => rw [← complexFibreGlobalChartTestSection_sum_partition 𝔛 P f]
  conv_rhs => rw [← complexFibreGlobalChartTestSection_sum_partition 𝔛 P f]
  rw [map_sum, formPairing_sum_left, linePairing_sum_left, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [formPairing_globalChartTestSection_dbar_left, chart_ibp A H₁ H₂ hdual hS,
    linePairing_globalChartTestSection_left]

/-- The dual relation in the other order. -/
theorem hdual_swap : ∀ i z, z ∈ (complexFibreLineFrameChart 𝔛 i).target →
    H₁.weight i z * (A.weight i z * H₂.weight i z) = 1 := fun i z hz => by
  have := hdual i z hz
  linarith [this]

/-- **Integration by parts on the actual domains.** -/
theorem domain_ibp (hS : IsSpinLine 𝔛)
    (u : (complexFibreIntegratedDbarOperator 𝔛 P A H₁).domain)
    (s : (complexFibreIntegratedDbarOperator 𝔛 P A H₂).domain) :
    ⟪complexFibreIntegratedDbarOperator 𝔛 P A H₁ u,
        (hodgeStar A H₁ H₂ hdual P hS).symm (s : ComplexFibreLineL2 𝔛 P A H₂)⟫_ℂ =
      -⟪(u : ComplexFibreLineL2 𝔛 P A H₁),
        hodgeStar A H₂ H₁ (hdual_swap A H₁ H₂ hdual) P hS
          (complexFibreIntegratedDbarOperator 𝔛 P A H₂ s)⟫_ℂ := by
  let J := hodgeStar A H₁ H₂ hdual P hS
  let J' := hodgeStar A H₂ H₁ (hdual_swap A H₁ H₂ hdual) P hS
  -- step 1: smooth `s`, all `u`
  have step1 : ∀ t : ComplexFibreLineEnergySection 𝔛 P A H₂,
      ∀ u : (complexFibreIntegratedDbarOperator 𝔛 P A H₁).domain,
      ⟪complexFibreIntegratedDbarOperator 𝔛 P A H₁ u,
          J.symm (complexFibreLineL2Embedding 𝔛 P A H₂ t)⟫_ℂ =
        -⟪(u : ComplexFibreLineL2 𝔛 P A H₁), J' (complexFibreLineL2SmoothDbar 𝔛 P H₂ A t)⟫_ℂ := by
    intro t u
    refine graph_induction P A H₁ (Q := fun p => ⟪p.2,
      J.symm (complexFibreLineL2Embedding 𝔛 P A H₂ t)⟫_ℂ =
        -⟪p.1, J' (complexFibreLineL2SmoothDbar 𝔛 P H₂ A t)⟫_ℂ) ?_ ?_ u
    · exact isClosed_eq (continuous_snd.inner continuous_const)
        (continuous_fst.inner continuous_const).neg
    · intro f
      dsimp only
      have h1 := hodgeStar_symm_smooth A H₁ H₂ hdual P hS t
      have h2 := hodgeStar_smooth A H₂ H₁ (hdual_swap A H₁ H₂ hdual) P hS
        (complexFibreOpenLineDbar 𝔛 ⊤ t)
      change J.symm (complexFibreLineL2Embedding 𝔛 P A H₂ t) = _ at h1
      change J' (complexFibreSmoothFormToL2 𝔛 P H₂ (complexFibreOpenLineDbar 𝔛 ⊤ t)) = _ at h2
      change ⟪complexFibreSmoothFormToL2 𝔛 P H₁ (complexFibreOpenLineDbar 𝔛 ⊤ f),
        J.symm (complexFibreLineL2Embedding 𝔛 P A H₂ t)⟫_ℂ =
        -⟪complexFibreLineL2Embedding 𝔛 P A H₁ f,
          J' (complexFibreSmoothFormToL2 𝔛 P H₂ (complexFibreOpenLineDbar 𝔛 ⊤ t))⟫_ℂ
      rw [h1, h2, complexFibreSmoothFormToL2_inner]
      have h3 := complexFibreLineL2Embedding_inner 𝔛 P A H₁ f
        ((complexFibreLineEnergySectionEquiv 𝔛 P A H₁).symm
          (hodgeSection H₂ hS (complexFibreOpenLineDbar 𝔛 ⊤ t)))
      rw [h3]
      exact smooth_ibp P A H₁ H₂ hdual hS f t
  -- step 2: all `s`
  refine graph_induction P A H₂ (Q := fun p => ⟪complexFibreIntegratedDbarOperator 𝔛 P A H₁ u,
      J.symm p.1⟫_ℂ = -⟪(u : ComplexFibreLineL2 𝔛 P A H₁), J' p.2⟫_ℂ) ?_ ?_ s
  · have hJ : Continuous (J.symm : ComplexFibreLineL2 𝔛 P A H₂ → ComplexFibreFormL2 𝔛 P H₁) :=
      (hodgeFormIsom A H₁ H₂ hdual P hS).ext_continuous
    have hJ' : Continuous (J' : ComplexFibreFormL2 𝔛 P H₂ → ComplexFibreLineL2 𝔛 P A H₁) :=
      (hodgeSectionIsom A H₂ H₁ (hdual_swap A H₁ H₂ hdual) P hS).ext_continuous
    exact isClosed_eq (continuous_const.inner (hJ.comp continuous_fst))
      (continuous_const.inner (hJ'.comp continuous_snd)).neg
  · intro t
    exact step1 t u

end Dual

end ArithCoh.Archimedean.AtlasPort.HodgeStar
