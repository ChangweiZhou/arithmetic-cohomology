module

public import RequestProject.Jorgenson.Surface.AtlasIndependenceSpectral
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Atlas independence, operator layer: energy-preserving section maps give unitarily
equivalent weak resolvents

The AtlasPort weak resolvent of `(𝔛, P, A, H)` is built from the space of smooth global line
sections `complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤` only through
* the L² completion of the scalar energy `complexFibreIntegratedScalarEnergy`, and
* the closure of the smooth graph `f ↦ (f, ∂̄ f)`, whose squared norm is
  scalar energy plus `complexFibreIntegratedDbarEnergy`.

**`resolventUnitarilyEquivalent_of_sectionEquiv`.** If a linear equivalence `σ` between the smooth
section spaces of two data preserves both energies, the dense extensions of `σ` give a unitary
`U` between the L² completions and a unitary `W` between the closed graphs with
`J₂ ∘ W = U ∘ J₁`; hence `U ∘ R₁ = R₂ ∘ U` for the weak resolvents `R = J J†`.
Together with `AtlasIndependenceSpectral`, all spectral invariants (ζ, ζ'(0), det, ζ(0), vol,
zero modes) of the two data agree (`spectralInvariants_of_sectionEquiv`).
-/

@[expose] public noncomputable section

open Complex Filter Topology Set

open scoped InnerProductSpace

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

namespace ArithCoh.Archimedean.AtlasPort.AtlasIndependence

section Embeddings

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)
  (P : ComplexFibreFiniteFramePartition 𝔛) (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

/-- The smooth global sections (no metric choice). -/
abbrev SmoothSection : Type := complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤

/-- The dense embedding of smooth sections into the L² completion. -/
def l2Embedding : SmoothSection 𝔛 →ₗ[ℂ] ComplexFibreLineL2 𝔛 P A H :=
  (complexFibreLineL2Embedding 𝔛 P A H).toLinearMap.comp
    (complexFibreLineEnergySectionEquiv 𝔛 P A H).symm.toLinearMap

theorem l2Embedding_denseRange : DenseRange (l2Embedding 𝔛 P A H) :=
  complexFibreLineL2Embedding_denseRange 𝔛 P A H

theorem l2Embedding_norm_sq (f : SmoothSection 𝔛) :
    ‖l2Embedding 𝔛 P A H f‖ ^ 2 = complexFibreIntegratedScalarEnergy 𝔛 P A H f :=
  complexFibreLineL2Embedding_norm_sq 𝔛 P A H f

/-- The dense embedding of smooth sections into the closed differential graph. -/
def graphEmbedding : SmoothSection 𝔛 →ₗ[ℂ] complexFibreIntegratedGlobalGraph 𝔛 P A H :=
  LinearMap.codRestrict (complexFibreIntegratedGlobalGraph 𝔛 P A H)
    ((complexFibreIntegratedGlobalGraphCoordinates 𝔛 P A H).comp
      (complexFibreLineEnergySectionEquiv 𝔛 P A H).symm.toLinearMap)
    (fun f => (complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H f).property)

theorem graphEmbedding_apply (f : SmoothSection 𝔛) :
    graphEmbedding 𝔛 P A H f = complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H f := rfl

theorem graphEmbedding_denseRange : DenseRange (graphEmbedding 𝔛 P A H) :=
  complexFibreIntegratedGlobalGraphOfSmooth_denseRange 𝔛 P A H

theorem graphInput_graphEmbedding (f : SmoothSection 𝔛) :
    complexFibreIntegratedGlobalGraphInput 𝔛 P A H (graphEmbedding 𝔛 P A H f) =
      l2Embedding 𝔛 P A H f := rfl

theorem graph_norm_sq (u : complexFibreIntegratedGlobalGraph 𝔛 P A H) :
    ‖u‖ ^ 2 = ‖complexFibreIntegratedGlobalGraphInput 𝔛 P A H u‖ ^ 2 +
      ‖complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H u‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), complexFibreIntegratedWeakGraph_inner, map_add,
    ← norm_sq_eq_re_inner (𝕜 := ℂ), ← norm_sq_eq_re_inner (𝕜 := ℂ)]

theorem graphEmbedding_norm_sq (f : SmoothSection 𝔛) :
    ‖graphEmbedding 𝔛 P A H f‖ ^ 2 = complexFibreIntegratedScalarEnergy 𝔛 P A H f +
      complexFibreIntegratedDbarEnergy 𝔛 P H f := by
  rw [graph_norm_sq, graphInput_graphEmbedding, l2Embedding_norm_sq, graphEmbedding_apply,
    complexFibreIntegratedGlobalGraphOfSmooth_derivative, complexFibreLineL2SmoothDbar_norm_sq]
  rfl

end Embeddings

section Transport

variable {𝔐₁ : Type} [TopologicalSpace 𝔐₁] [CompactSpace 𝔐₁] [T2Space 𝔐₁] (𝔛₁ : LineAtlas 𝔐₁)
  (P₁ : ComplexFibreFiniteFramePartition 𝔛₁) (A₁ : ComplexFibreSmoothAreaDensity 𝔛₁)
  (H₁ : ComplexFibreSmoothLineCoefficientMetric 𝔛₁)
  {𝔐₂ : Type} [TopologicalSpace 𝔐₂] [CompactSpace 𝔐₂] [T2Space 𝔐₂] (𝔛₂ : LineAtlas 𝔐₂)
  (P₂ : ComplexFibreFiniteFramePartition 𝔛₂) (A₂ : ComplexFibreSmoothAreaDensity 𝔛₂)
  (H₂ : ComplexFibreSmoothLineCoefficientMetric 𝔛₂)

/-- **Energy-preserving section equivalence.** A linear equivalence of the smooth section spaces
preserving the scalar energy and the `∂̄`-energy. This is the precise sense in which two data
"describe the same line with the same metrics". -/
structure EnergySectionEquiv where
  toEquiv : SmoothSection 𝔛₁ ≃ₗ[ℂ] SmoothSection 𝔛₂
  scalarEnergy : ∀ f, complexFibreIntegratedScalarEnergy 𝔛₂ P₂ A₂ H₂ (toEquiv f) =
    complexFibreIntegratedScalarEnergy 𝔛₁ P₁ A₁ H₁ f
  dbarEnergy : ∀ f, complexFibreIntegratedDbarEnergy 𝔛₂ P₂ H₂ (toEquiv f) =
    complexFibreIntegratedDbarEnergy 𝔛₁ P₁ H₁ f

variable {𝔛₁ P₁ A₁ H₁ 𝔛₂ P₂ A₂ H₂}
variable (σ : EnergySectionEquiv 𝔛₁ P₁ A₁ H₁ 𝔛₂ P₂ A₂ H₂)
include σ

theorem EnergySectionEquiv.l2_norm (f : SmoothSection 𝔛₁) :
    ‖l2Embedding 𝔛₂ P₂ A₂ H₂ (σ.toEquiv f)‖ = ‖l2Embedding 𝔛₁ P₁ A₁ H₁ f‖ := by
  have h : ‖l2Embedding 𝔛₂ P₂ A₂ H₂ (σ.toEquiv f)‖ ^ 2 = ‖l2Embedding 𝔛₁ P₁ A₁ H₁ f‖ ^ 2 := by
    rw [l2Embedding_norm_sq, l2Embedding_norm_sq, σ.scalarEnergy]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

theorem EnergySectionEquiv.graph_norm (f : SmoothSection 𝔛₁) :
    ‖graphEmbedding 𝔛₂ P₂ A₂ H₂ (σ.toEquiv f)‖ = ‖graphEmbedding 𝔛₁ P₁ A₁ H₁ f‖ := by
  have h : ‖graphEmbedding 𝔛₂ P₂ A₂ H₂ (σ.toEquiv f)‖ ^ 2 =
      ‖graphEmbedding 𝔛₁ P₁ A₁ H₁ f‖ ^ 2 := by
    rw [graphEmbedding_norm_sq, graphEmbedding_norm_sq, σ.scalarEnergy, σ.dbarEnergy]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

/-- The unitary between the L² completions. -/
def EnergySectionEquiv.l2Unitary :
    ComplexFibreLineL2 𝔛₁ P₁ A₁ H₁ ≃ₗᵢ[ℂ] ComplexFibreLineL2 𝔛₂ P₂ A₂ H₂ :=
  σ.toEquiv.extendOfIsometry (l2Embedding 𝔛₁ P₁ A₁ H₁) (l2Embedding 𝔛₂ P₂ A₂ H₂)
    (l2Embedding_denseRange 𝔛₁ P₁ A₁ H₁) (l2Embedding_denseRange 𝔛₂ P₂ A₂ H₂) σ.l2_norm

theorem EnergySectionEquiv.l2Unitary_embedding (f : SmoothSection 𝔛₁) :
    σ.l2Unitary (l2Embedding 𝔛₁ P₁ A₁ H₁ f) = l2Embedding 𝔛₂ P₂ A₂ H₂ (σ.toEquiv f) :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ f

/-- The unitary between the closed differential graphs. -/
def EnergySectionEquiv.graphUnitary :
    complexFibreIntegratedGlobalGraph 𝔛₁ P₁ A₁ H₁ ≃ₗᵢ[ℂ]
      complexFibreIntegratedGlobalGraph 𝔛₂ P₂ A₂ H₂ :=
  σ.toEquiv.extendOfIsometry (graphEmbedding 𝔛₁ P₁ A₁ H₁) (graphEmbedding 𝔛₂ P₂ A₂ H₂)
    (graphEmbedding_denseRange 𝔛₁ P₁ A₁ H₁) (graphEmbedding_denseRange 𝔛₂ P₂ A₂ H₂)
    σ.graph_norm

theorem EnergySectionEquiv.graphUnitary_embedding (f : SmoothSection 𝔛₁) :
    σ.graphUnitary (graphEmbedding 𝔛₁ P₁ A₁ H₁ f) = graphEmbedding 𝔛₂ P₂ A₂ H₂ (σ.toEquiv f) :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ f

/-- The graph inputs are intertwined: `J₂ ∘ W = U ∘ J₁`. -/
theorem EnergySectionEquiv.input_graphUnitary (u : complexFibreIntegratedGlobalGraph 𝔛₁ P₁ A₁ H₁) :
    complexFibreIntegratedGlobalGraphInput 𝔛₂ P₂ A₂ H₂ (σ.graphUnitary u) =
      σ.l2Unitary (complexFibreIntegratedGlobalGraphInput 𝔛₁ P₁ A₁ H₁ u) := by
  refine (graphEmbedding_denseRange 𝔛₁ P₁ A₁ H₁).induction_on u ?_ ?_
  · exact isClosed_eq
      ((complexFibreIntegratedGlobalGraphInput 𝔛₂ P₂ A₂ H₂).continuous.comp
        σ.graphUnitary.continuous)
      (σ.l2Unitary.continuous.comp (complexFibreIntegratedGlobalGraphInput 𝔛₁ P₁ A₁ H₁).continuous)
  · intro f
    rw [σ.graphUnitary_embedding, graphInput_graphEmbedding, graphInput_graphEmbedding,
      σ.l2Unitary_embedding]

/-- The weak solution operators are intertwined: `J₂† ∘ U = W ∘ J₁†`. -/
theorem EnergySectionEquiv.weakSolution_l2Unitary (x : ComplexFibreLineL2 𝔛₁ P₁ A₁ H₁) :
    complexFibreIntegratedWeakSolution 𝔛₂ P₂ A₂ H₂ (σ.l2Unitary x) =
      σ.graphUnitary (complexFibreIntegratedWeakSolution 𝔛₁ P₁ A₁ H₁ x) := by
  apply ext_inner_right ℂ
  intro v
  unfold complexFibreIntegratedWeakSolution
  rw [ContinuousLinearMap.adjoint_inner_left]
  have hv : v = σ.graphUnitary (σ.graphUnitary.symm v) := by simp
  rw [hv, LinearIsometryEquiv.inner_map_map, ContinuousLinearMap.adjoint_inner_left,
    input_graphUnitary, LinearIsometryEquiv.inner_map_map]

/-- **The weak resolvents are unitarily equivalent.** -/
theorem EnergySectionEquiv.resolvent_l2Unitary (x : ComplexFibreLineL2 𝔛₁ P₁ A₁ H₁) :
    σ.l2Unitary (complexFibreIntegratedWeakResolvent 𝔛₁ P₁ A₁ H₁ x) =
      complexFibreIntegratedWeakResolvent 𝔛₂ P₂ A₂ H₂ (σ.l2Unitary x) := by
  change σ.l2Unitary (complexFibreIntegratedGlobalGraphInput 𝔛₁ P₁ A₁ H₁
      (complexFibreIntegratedWeakSolution 𝔛₁ P₁ A₁ H₁ x)) =
    complexFibreIntegratedGlobalGraphInput 𝔛₂ P₂ A₂ H₂
      (complexFibreIntegratedWeakSolution 𝔛₂ P₂ A₂ H₂ (σ.l2Unitary x))
  rw [σ.weakSolution_l2Unitary, σ.input_graphUnitary]

theorem resolventUnitarilyEquivalent_of_sectionEquiv :
    ResolventUnitarilyEquivalent 𝔛₁ P₁ A₁ H₁ 𝔛₂ P₂ A₂ H₂ :=
  ⟨σ.l2Unitary, σ.resolvent_l2Unitary⟩

theorem finrankMatch_of_sectionEquiv : ResolventFinrankMatch 𝔛₁ P₁ A₁ H₁ 𝔛₂ P₂ A₂ H₂ :=
  finrankMatch_of_unitary 𝔛₁ P₁ A₁ H₁ 𝔛₂ P₂ A₂ H₂
    (resolventUnitarilyEquivalent_of_sectionEquiv σ)

/-- **All spectral invariants agree** for energy-equivalent data: the ζ-determinant, `ζ(0)`,
the Weyl volume, the number of zero modes, `log det (4 • Δ)` and the structure constant. -/
theorem spectralInvariants_of_sectionEquiv :
    complexFibreIntegratedZetaDeterminant 𝔛₁ P₁ A₁ H₁ =
        complexFibreIntegratedZetaDeterminant 𝔛₂ P₂ A₂ H₂ ∧
      Lemma62Surface.zetaZero 𝔛₁ P₁ A₁ H₁ = Lemma62Surface.zetaZero 𝔛₂ P₂ A₂ H₂ ∧
      Lemma62Surface.vol 𝔛₁ P₁ A₁ = Lemma62Surface.vol 𝔛₂ P₂ A₂ ∧
      Nat.card (HeatZetaBridge.ZeroIndex
          (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₁ P₁ A₁ H₁)) =
        Nat.card (HeatZetaBridge.ZeroIndex
          (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₂ P₂ A₂ H₂)) ∧
      PaperJ.paperLogDet 𝔛₁ P₁ A₁ H₁ = PaperJ.paperLogDet 𝔛₂ P₂ A₂ H₂ ∧
      PaperJ.paperStructureConst 𝔛₁ P₁ A₁ H₁ = PaperJ.paperStructureConst 𝔛₂ P₂ A₂ H₂ := by
  have h := finrankMatch_of_sectionEquiv σ
  exact ⟨zetaDeterminant_eq_of_finrankMatch _ _ _ _ _ _ _ _ h,
    zetaZero_eq_of_finrankMatch _ _ _ _ _ _ _ _ h, vol_eq_of_finrankMatch _ _ _ _ _ _ _ _ h,
    zeroModes_card_eq _ _ _ _ _ _ _ _ h, paperLogDet_eq_of_finrankMatch _ _ _ _ _ _ _ _ h,
    paperStructureConst_eq_of_finrankMatch _ _ _ _ _ _ _ _ h⟩

/-- Energy equivalences compose. -/
def EnergySectionEquiv.trans {𝔐₃ : Type} [TopologicalSpace 𝔐₃] [CompactSpace 𝔐₃]
    [T2Space 𝔐₃] {𝔛₃ : LineAtlas 𝔐₃} {P₃ : ComplexFibreFiniteFramePartition 𝔛₃}
    {A₃ : ComplexFibreSmoothAreaDensity 𝔛₃} {H₃ : ComplexFibreSmoothLineCoefficientMetric 𝔛₃}
    (τ : EnergySectionEquiv 𝔛₂ P₂ A₂ H₂ 𝔛₃ P₃ A₃ H₃) :
    EnergySectionEquiv 𝔛₁ P₁ A₁ H₁ 𝔛₃ P₃ A₃ H₃ where
  toEquiv := σ.toEquiv.trans τ.toEquiv
  scalarEnergy f := (τ.scalarEnergy _).trans (σ.scalarEnergy f)
  dbarEnergy f := (τ.dbarEnergy _).trans (σ.dbarEnergy f)

/-- The inverse energy equivalence. -/
def EnergySectionEquiv.symm : EnergySectionEquiv 𝔛₂ P₂ A₂ H₂ 𝔛₁ P₁ A₁ H₁ where
  toEquiv := σ.toEquiv.symm
  scalarEnergy f := by
    rw [← σ.scalarEnergy, LinearEquiv.apply_symm_apply]
  dbarEnergy f := by
    rw [← σ.dbarEnergy, LinearEquiv.apply_symm_apply]

end Transport

end ArithCoh.Archimedean.AtlasPort.AtlasIndependence
