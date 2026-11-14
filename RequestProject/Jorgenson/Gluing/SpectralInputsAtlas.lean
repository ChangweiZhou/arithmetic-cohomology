module

public import RequestProject.Jorgenson.Gluing.SpectralInputsSort
public import RequestProject.Jorgenson.Gluing.SpectralInputsRealify
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedHeatSpectralSummability
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedHeatTraceAsymptotic

/-!
# Spectral inputs (T4), part 3: the hypothesis list and its proof on AtlasPort surfaces

**The hypothesis list.** `KreinSpectralInputs F s hs` bundles *exactly* the spectral hypotheses
of `ClosedForm.trace_dtnInv_deriv_eq_laplace` (`Gluing/KreinHeat.lean`) at `s > 0`:
sorted Hilbert eigenbases `b`, `c` (indexed by `ℕ`) of the resolvent `G(s)` and the Dirichlet
resolvent `G_D(s)` with Laplace eigenvalues `ℓ`, `m` (monotone, `≥ 0`) — `hG`, `hGD`, `hℓ`, `hm`,
`hℓ0`, `hm0` — nuclearity `hT` of `G − G_D`, and finite heat traces `hθ`, `hθD`.
`KreinSpectralInputs.trace_eq_laplace` is the trace/Laplace identity;
`KreinSpectralInputs.laplace_doubleDifference` the four-surface bridge
(`laplace_doubleDifference_eq_sum_trace`) with `hδ` (T5) the only extra input.

**Abstract reduction** (`KreinSpectralInputs.ofSorted`): `hGD`, `hm`, `hm0`, `hθD` follow from
`hG`, `hℓ`, `hℓ0`, `hθ` and *any* (unsorted) Hilbert eigenbasis of `G_D` (`SpectralInputsSort`:
counting bound `#{m ≤ C} ≤ #{ℓ ≤ C}` and min-max `ℓⱼ ≤ mⱼ`); `hT` follows from Hilbert–Schmidt
of the Poisson operator (`FormData.isNuclear_resolvent_sub`).

**On any AtlasPort surface** (`atlasClosedForm 𝔛 P A H γ hγ`, which is the closed form of all
four surfaces of the double difference — e.g. the NS fibre form
`plumbingSpinTwoCircleClosedForm = twoCircleClosedForm = atlasClosedForm … twoTrace`):

* (a)+(b) closed surface, **proved**: `atlas_exists_sorted_resolvent` — the realified AtlasPort
  eigenbasis, sorted (`hG`, `hℓ`, `hℓ0`, `hθ` for every `s > 0`), with
  `spectralTrace ℓ = 2 · spectralTrace eigenvalue` (realification doubles multiplicities), from
  the proved AtlasPort heat summability
  `complexFibreIntegratedHeatReal_spectral_summable_and_bound`;
  only `Infinite I` is assumed, and it follows from positive area
  (`atlas_infinite_index_of_area_pos`, via the proved small-time asymptotic
  `exists_complexFibreIntegratedHeatTraceAsymptotic`).
* (a)+(b) Dirichlet, **proved modulo density**: compactness of `G_D` from compactness of the
  graph input (Rellich, `complexFibreIntegratedGlobalGraphInput_isCompactOperator`), the complex
  spectral theorem, and the counting bound give `hGD`, `hm`, `hm0`, `hθD`, provided the trace
  kernel is `I`-stable (`IStable γ`; true for every `Realify.map` of a complex trace, in
  particular `twoTrace`, see `SpectralInputsFibre`) and `ι(ker γ)` is dense
  (`DirichletDense`, residual).
* (c) **residual**: `IsHilbertSchmidt` of the Poisson operator (T1/T2; for the NS fibre reduced to
  the outside diagonal sum by `nsTwoCircle_isHilbertSchmidt_P_of_outside`).

Main statements: `atlas_exists_kreinSpectralInputs`, `atlas_trace_dtnInv_deriv_eq_laplace`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace
open Filter Topology Set MeasureTheory

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.SpectralInputs

open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.KreinHeat ArithCoh.Jorgenson.Gluing.Nuclear
open ArithCoh.Archimedean.HeatZetaBridge Realify

/-! ### The hypothesis list -/

section Abstract

variable {V B H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **The spectral hypotheses of `ClosedForm.trace_dtnInv_deriv_eq_laplace` at `s`.** -/
structure KreinSpectralInputs (F : ClosedForm V B H) (s : ℝ) (hs : 0 < s) where
  /-- Eigenbasis of `G(s) = (s + Δ)⁻¹`. -/
  b : HilbertBasis ℕ ℝ H
  /-- Eigenbasis of `G_D(s) = (s + Δ_D)⁻¹`. -/
  c : HilbertBasis ℕ ℝ H
  /-- Eigenvalues of `Δ`. -/
  ℓ : ℕ → ℝ
  /-- Eigenvalues of `Δ_D`. -/
  m : ℕ → ℝ
  hℓ : Monotone ℓ
  hm : Monotone m
  hℓ0 : ∀ j, 0 ≤ ℓ j
  hm0 : ∀ j, 0 ≤ m j
  hG : ∀ j, (F.toFormData s hs).resolvent (b j) = (s + ℓ j)⁻¹ • b j
  hGD : ∀ j, (F.toFormData s hs).dirichletResolvent (c j) = (s + m j)⁻¹ • c j
  hT : IsNuclear ((F.toFormData s hs).resolvent - (F.toFormData s hs).dirichletResolvent)
  hθ : ∀ t : ℝ, 0 < t → Summable fun j => Real.exp (-t * ℓ j)
  hθD : ∀ t : ℝ, 0 < t → Summable fun j => Real.exp (-t * m j)

variable {F : ClosedForm V B H} {s : ℝ} {hs : 0 < s}

/-- The trace/Laplace identity `Tr(R⁻¹ R′) = ∫₀^∞ e^{-st} (θ − θ_D)`. -/
theorem KreinSpectralInputs.trace_eq_laplace (S : KreinSpectralInputs F s hs) :
    IntegrableOn (fun t => Real.exp (-(s * t)) * (spectralTrace S.ℓ t - spectralTrace S.m t))
      (Ioi 0) ∧
    trace ((F.toFormData s hs).dtnInv ∘L deriv F.R s) =
      ∫ t in Ioi 0, Real.exp (-(s * t)) * (spectralTrace S.ℓ t - spectralTrace S.m t) :=
  F.trace_dtnInv_deriv_eq_laplace hs S.b S.c S.hℓ S.hm S.hℓ0 S.hm0 S.hG S.hGD S.hT S.hθ S.hθD

/-- **Abstract reduction.** The closed-surface data (`b`, `ℓ`), any unsorted Hilbert eigenbasis of
`G_D` and Hilbert–Schmidt of the Poisson operator give the full hypothesis list; the Dirichlet
heat trace is that of the given eigenbasis. -/
theorem KreinSpectralInputs.ofSorted (b : HilbertBasis ℕ ℝ H) {ℓ : ℕ → ℝ} (hℓ : Monotone ℓ)
    (hℓ0 : ∀ j, 0 ≤ ℓ j) (hG : ∀ j, (F.toFormData s hs).resolvent (b j) = (s + ℓ j)⁻¹ • b j)
    (hθ : ∀ t : ℝ, 0 < t → Summable fun j => Real.exp (-t * ℓ j))
    {K : Type*} (c : HilbertBasis K ℝ H) (m : K → ℝ) (hm0 : ∀ k, 0 ≤ m k)
    (hGD : ∀ k, (F.toFormData s hs).dirichletResolvent (c k) = (s + m k)⁻¹ • c k)
    (hP : IsHilbertSchmidt (F.toFormData s hs).poisson) :
    ∃ S : KreinSpectralInputs F s hs, S.b = b ∧ S.ℓ = ℓ ∧
      ∀ t, spectralTrace S.m t = spectralTrace m t := by
  obtain ⟨c', m', hm', hm0', hGD', -, hθD, htr⟩ := exists_sorted_dirichlet_basis b hℓ hℓ0 hs hG
    hθ ((F.toFormData s hs).inner_dirichletResolvent_le) c m hm0 hGD
  exact ⟨⟨b, c', ℓ, m', hℓ, hm', hℓ0, hm0', hG, hGD',
    (F.toFormData s hs).isNuclear_resolvent_sub hP, hθ, hθD⟩, rfl, rfl, htr⟩

end Abstract

/-- **Four-surface bridge.** For hypothesis lists on the four surfaces (two fibres, two capped
bases) whose Dirichlet heat traces cancel (`hδ`, T5), the Laplace transform of
`D = θ₁ − θ₀ − θ₁' + θ₀'` is `Σ± Tr(R⁻¹ R′)`. -/
theorem KreinSpectralInputs.laplace_doubleDifference {s : ℝ} {hs : 0 < s}
    {V₁ V₀ V₁' V₀' B₁ B₀ B₁' B₀' H₁ H₀ H₁' H₀' : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [CompleteSpace V₁]
    [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [CompleteSpace V₀]
    [NormedAddCommGroup V₁'] [InnerProductSpace ℝ V₁'] [CompleteSpace V₁']
    [NormedAddCommGroup V₀'] [InnerProductSpace ℝ V₀'] [CompleteSpace V₀']
    [NormedAddCommGroup B₁] [InnerProductSpace ℝ B₁] [CompleteSpace B₁]
    [NormedAddCommGroup B₀] [InnerProductSpace ℝ B₀] [CompleteSpace B₀]
    [NormedAddCommGroup B₁'] [InnerProductSpace ℝ B₁'] [CompleteSpace B₁']
    [NormedAddCommGroup B₀'] [InnerProductSpace ℝ B₀'] [CompleteSpace B₀']
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁'] [InnerProductSpace ℝ H₁'] [CompleteSpace H₁']
    [NormedAddCommGroup H₀'] [InnerProductSpace ℝ H₀'] [CompleteSpace H₀']
    {F₁ : ClosedForm V₁ B₁ H₁} {F₀ : ClosedForm V₀ B₀ H₀}
    {F₁' : ClosedForm V₁' B₁' H₁'} {F₀' : ClosedForm V₀' B₀' H₀'}
    (S₁ : KreinSpectralInputs F₁ s hs) (S₀ : KreinSpectralInputs F₀ s hs)
    (S₁' : KreinSpectralInputs F₁' s hs) (S₀' : KreinSpectralInputs F₀' s hs)
    (hδ : ∀ t, 0 < t → spectralTrace S₁.m t - spectralTrace S₀.m t - spectralTrace S₁'.m t +
      spectralTrace S₀'.m t = 0) :
    ∫ t in Ioi 0, Real.exp (-(s * t)) * (spectralTrace S₁.ℓ t - spectralTrace S₀.ℓ t -
        spectralTrace S₁'.ℓ t + spectralTrace S₀'.ℓ t) =
      trace ((F₁.toFormData s hs).dtnInv ∘L deriv F₁.R s) -
        trace ((F₀.toFormData s hs).dtnInv ∘L deriv F₀.R s) -
        trace ((F₁'.toFormData s hs).dtnInv ∘L deriv F₁'.R s) +
        trace ((F₀'.toFormData s hs).dtnInv ∘L deriv F₀'.R s) :=
  laplace_doubleDifference_eq_sum_trace S₁.trace_eq_laplace.1 S₀.trace_eq_laplace.1
    S₁'.trace_eq_laplace.1 S₀'.trace_eq_laplace.1 S₁.trace_eq_laplace.2 S₀.trace_eq_laplace.2
    S₁'.trace_eq_laplace.2 S₀'.trace_eq_laplace.2 hδ

/-- The four-surface bridge with the closed heat traces identified as `θ = 2 · spectralTrace e`
(the realified AtlasPort spectra, `atlas_exists_kreinSpectralInputs`). -/
theorem KreinSpectralInputs.laplace_doubleDifference_two {s : ℝ} {hs : 0 < s}
    {V₁ V₀ V₁' V₀' B₁ B₀ B₁' B₀' H₁ H₀ H₁' H₀' : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [CompleteSpace V₁]
    [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [CompleteSpace V₀]
    [NormedAddCommGroup V₁'] [InnerProductSpace ℝ V₁'] [CompleteSpace V₁']
    [NormedAddCommGroup V₀'] [InnerProductSpace ℝ V₀'] [CompleteSpace V₀']
    [NormedAddCommGroup B₁] [InnerProductSpace ℝ B₁] [CompleteSpace B₁]
    [NormedAddCommGroup B₀] [InnerProductSpace ℝ B₀] [CompleteSpace B₀]
    [NormedAddCommGroup B₁'] [InnerProductSpace ℝ B₁'] [CompleteSpace B₁']
    [NormedAddCommGroup B₀'] [InnerProductSpace ℝ B₀'] [CompleteSpace B₀']
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁'] [InnerProductSpace ℝ H₁'] [CompleteSpace H₁']
    [NormedAddCommGroup H₀'] [InnerProductSpace ℝ H₀'] [CompleteSpace H₀']
    {F₁ : ClosedForm V₁ B₁ H₁} {F₀ : ClosedForm V₀ B₀ H₀}
    {F₁' : ClosedForm V₁' B₁' H₁'} {F₀' : ClosedForm V₀' B₀' H₀'}
    (S₁ : KreinSpectralInputs F₁ s hs) (S₀ : KreinSpectralInputs F₀ s hs)
    (S₁' : KreinSpectralInputs F₁' s hs) (S₀' : KreinSpectralInputs F₀' s hs)
    {ι₁ ι₀ ι₁' ι₀' : Type*} {e₁ : ι₁ → ℝ} {e₀ : ι₀ → ℝ} {f₁ : ι₁' → ℝ} {f₀ : ι₀' → ℝ}
    (h₁ : ∀ t, 0 < t → spectralTrace S₁.ℓ t = 2 * spectralTrace e₁ t)
    (h₀ : ∀ t, 0 < t → spectralTrace S₀.ℓ t = 2 * spectralTrace e₀ t)
    (h₁' : ∀ t, 0 < t → spectralTrace S₁'.ℓ t = 2 * spectralTrace f₁ t)
    (h₀' : ∀ t, 0 < t → spectralTrace S₀'.ℓ t = 2 * spectralTrace f₀ t)
    (hδ : ∀ t, 0 < t → spectralTrace S₁.m t - spectralTrace S₀.m t - spectralTrace S₁'.m t +
      spectralTrace S₀'.m t = 0) :
    ∫ t in Ioi 0, Real.exp (-(s * t)) * (2 * (spectralTrace e₁ t - spectralTrace e₀ t -
        spectralTrace f₁ t + spectralTrace f₀ t)) =
      trace ((F₁.toFormData s hs).dtnInv ∘L deriv F₁.R s) -
        trace ((F₀.toFormData s hs).dtnInv ∘L deriv F₀.R s) -
        trace ((F₁'.toFormData s hs).dtnInv ∘L deriv F₁'.R s) +
        trace ((F₀'.toFormData s hs).dtnInv ∘L deriv F₀'.R s) := by
  rw [← KreinSpectralInputs.laplace_doubleDifference S₁ S₀ S₁' S₀' hδ]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [h₁ t ht, h₀ t ht, h₁' t ht, h₀' t ht]
  ring

/-! ### AtlasPort surfaces -/

open ArithCoh.Archimedean.AtlasPort

section Atlas

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)
  (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

/-- The realified AtlasPort eigenbasis `{bᵢ, I bᵢ}` of `Realify L²`. -/
def atlasRealBasis : HilbertBasis (ComplexFibreIntegratedResolventBasisIndex 𝔛 P A H × Bool) ℝ
    (Realify (ComplexFibreLineL2 𝔛 P A H)) :=
  realifyBasis (complexFibreIntegratedResolventHilbertBasis 𝔛 P A H)

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  (γ : Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H) →L[ℝ] B)
  (hγ : Function.Surjective γ)

/-- **`hG` on the realified AtlasPort eigenbasis**, for every `s > 0`. -/
theorem atlasRealBasis_resolvent {s : ℝ} (hs : 0 < s)
    (p : ComplexFibreIntegratedResolventBasisIndex 𝔛 P A H × Bool) :
    ((atlasClosedForm 𝔛 P A H γ hγ).toFormData s hs).resolvent (atlasRealBasis 𝔛 P A H p) =
      (s + complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H p.1)⁻¹ •
        atlasRealBasis 𝔛 P A H p := by
  obtain ⟨i, β⟩ := p
  have hμ := (complexFibreIntegratedResolventHilbertBasis_eigenvalue_pos 𝔛 P A H i).ne'
  have h0 := complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg 𝔛 P A H i
  have heq : s + complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H i =
      s + (i.1.re)⁻¹ - 1 := by
    unfold complexFibreIntegratedResolventBasisLaplacianEigenvalue; ring
  have hne : s + (i.1.re)⁻¹ - 1 ≠ 0 := by rw [← heq]; linarith
  have key : ∀ x, complexFibreIntegratedWeakResolvent 𝔛 P A H x = ((i.1.re : ℝ) : ℂ) • x →
      ((atlasClosedForm 𝔛 P A H γ hγ).toFormData s hs).resolvent (up x) =
        (s + complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H i)⁻¹ • up x :=
    fun x hx => by
      rw [heq]
      exact (atlasGraphData 𝔛 P A H).resolvent_eigen γ hγ hs hx hμ hne
  cases β
  · simp only [atlasRealBasis, realifyBasis_apply, realifyVec]
    exact key _ (atlas_basis_eigen 𝔛 P A H i)
  · simp only [atlasRealBasis, realifyBasis_apply, realifyVec]
    exact key _ (by rw [map_smul, atlas_basis_eigen, smul_comm])

theorem atlas_heat_summable_doubled {t : ℝ} (ht : 0 < t) :
    Summable fun p : ComplexFibreIntegratedResolventBasisIndex 𝔛 P A H × Bool =>
      Real.exp (-t * complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H p.1) :=
  summable_doubled_iff.2 (complexFibreIntegratedHeatReal_spectral_summable_and_bound 𝔛 P A H ht).1

/-- **(a)+(b) on the closed surface.** A sorted `ℕ`-indexed Hilbert eigenbasis of the AtlasPort
resolvent (all `s > 0` at once), with finite heat trace equal to twice the AtlasPort heat trace. -/
theorem atlas_exists_sorted_resolvent
    [Infinite (ComplexFibreIntegratedResolventBasisIndex 𝔛 P A H)] :
    ∃ (b : HilbertBasis ℕ ℝ (Realify (ComplexFibreLineL2 𝔛 P A H))) (ℓ : ℕ → ℝ),
      Monotone ℓ ∧ (∀ j, 0 ≤ ℓ j) ∧
      (∀ (s : ℝ) (hs : 0 < s) (j : ℕ),
        ((atlasClosedForm 𝔛 P A H γ hγ).toFormData s hs).resolvent (b j) = (s + ℓ j)⁻¹ • b j) ∧
      (∀ t : ℝ, 0 < t → Summable fun j => Real.exp (-t * ℓ j)) ∧
      (∀ t : ℝ, 0 < t → spectralTrace ℓ t =
        2 * spectralTrace (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H) t) := by
  set g : ComplexFibreIntegratedResolventBasisIndex 𝔛 P A H × Bool → ℝ :=
    fun p => complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H p.1
  have hfin := finite_le_of_summable_exp one_pos (atlas_heat_summable_doubled 𝔛 P A H one_pos)
  obtain ⟨e, he⟩ := exists_equiv_nat_monotone g hfin
  refine ⟨(atlasRealBasis 𝔛 P A H).reindexEquiv e, g ∘ e, he, fun j =>
    complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg 𝔛 P A H (e j).1,
    fun s hs j => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [HilbertBasis.reindexEquiv_apply]
    exact atlasRealBasis_resolvent 𝔛 P A H γ hγ hs (e j)
  · exact (e.summable_iff (f := fun p => Real.exp (-t * g p))).2
      (atlas_heat_summable_doubled 𝔛 P A H ht)
  · rw [spectralTrace_comp_equiv]
    unfold spectralTrace
    exact tsum_doubled (complexFibreIntegratedHeatReal_spectral_summable_and_bound 𝔛 P A H ht).1

/-- **`Infinite I` from positive area**, via the proved small-time heat asymptotic
`θ(t) = a/(πt) + O(1)` (`a = complexFibrePartitionHeatAreaIntegral`): a finite index set would
bound `θ` by its cardinality. -/
theorem atlas_infinite_index_of_area_pos
    (ha : 0 < (complexFibrePartitionHeatAreaIntegral 𝔛 P A).re) :
    Infinite (ComplexFibreIntegratedResolventBasisIndex 𝔛 P A H) := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  haveI := Fintype.ofFinite (ComplexFibreIntegratedResolventBasisIndex 𝔛 P A H)
  obtain ⟨τ, hτ, -, Bc, hB, hasym⟩ := exists_complexFibreIntegratedHeatTraceAsymptotic 𝔛 P A H
  set a := complexFibrePartitionHeatAreaIntegral 𝔛 P A
  set K : ℝ := (complexFibrePartitionHeatAreaLogIntegral 𝔛 P A / ((24 * Real.pi : ℝ) : ℂ)).re +
    (complexFibrePartitionHeatLineLogIntegral 𝔛 P H / ((8 * Real.pi : ℝ) : ℂ)).re
  set N : ℝ := ((Fintype.card (ComplexFibreIntegratedResolventBasisIndex 𝔛 P A H) : ℕ) : ℝ)
  have hθle : ∀ t, 0 < t → ∑' i, Real.exp (-t *
      complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H i) ≤ N := by
    intro t ht
    rw [tsum_fintype]
    have : ∀ i, Real.exp (-t * complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H i)
        ≤ 1 := fun i => by
      rw [Real.exp_le_one_iff]
      have := complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg 𝔛 P A H i
      nlinarith
    calc _ ≤ ∑ _i : ComplexFibreIntegratedResolventBasisIndex 𝔛 P A H, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => this i
      _ = N := by simp [N]
  have hbound : ∀ t, 0 < t → t ≤ τ → a.re / (Real.pi * t) ≤ N + |K| + Bc * Real.sqrt τ := by
    intro t ht htτ
    have h := hasym t ht htτ
    rw [norm_sub_rev] at h
    have hre := (Complex.re_le_norm _).trans h
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.div_ofReal_re] at hre
    have h1 := hθle t ht
    have h2 : Bc * Real.sqrt t ≤ Bc * Real.sqrt τ :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htτ) hB
    have h3 : K ≤ |K| := le_abs_self K
    have hK : K = (complexFibrePartitionHeatAreaLogIntegral 𝔛 P A).re / (24 * Real.pi) +
        (complexFibrePartitionHeatLineLogIntegral 𝔛 P H).re / (8 * Real.pi) := by
      simp only [K, Complex.div_ofReal_re]
    linarith
  set M : ℝ := N + |K| + Bc * Real.sqrt τ + 1
  have hM : 0 < M := by
    have : 0 ≤ N := by simp [N]
    positivity
  set t : ℝ := min τ (a.re / (Real.pi * M))
  have ht : 0 < t := lt_min hτ (by positivity)
  have htτ : t ≤ τ := min_le_left _ _
  have hlt : M ≤ a.re / (Real.pi * t) := by
    have h1 : t ≤ a.re / (Real.pi * M) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [Real.pi_pos]
  have := hbound t ht htτ
  linarith

variable (hI : IStable γ)

include hI

/-- **The full hypothesis list on an AtlasPort surface**, from `Infinite I` (e.g. positive area),
`I`-stability of the trace kernel, density of `ι(ker γ)` (residual) and Hilbert–Schmidt of the
Poisson operator (residual, T1/T2). -/
theorem atlas_exists_kreinSpectralInputs
    [Infinite (ComplexFibreIntegratedResolventBasisIndex 𝔛 P A H)] {s : ℝ} (hs : 0 < s)
    (hd : DirichletDense ((atlasClosedForm 𝔛 P A H γ hγ).toFormData s hs))
    (hP : IsHilbertSchmidt ((atlasClosedForm 𝔛 P A H γ hγ).toFormData s hs).poisson) :
    ∃ S : KreinSpectralInputs (atlasClosedForm 𝔛 P A H γ hγ) s hs,
      ∀ t, 0 < t → spectralTrace S.ℓ t =
        2 * spectralTrace (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H) t := by
  obtain ⟨b, ℓ, hℓ, hℓ0, hG, hθ, htr⟩ := atlas_exists_sorted_resolvent 𝔛 P A H γ hγ
  have hJ := complexFibreIntegratedGlobalGraphInput_isCompactOperator 𝔛 P A H
  obtain ⟨S, -, hSℓ, -⟩ := KreinSpectralInputs.ofSorted (F := atlasClosedForm 𝔛 P A H γ hγ)
    (hs := hs) b hℓ hℓ0 (hG s hs) hθ
    (dirichletRealBasis (atlasGraphData 𝔛 P A H) γ hγ hI hs hJ hd)
    (dirichletEigenvalue (atlasGraphData 𝔛 P A H) γ hγ hI hs)
    (dirichletEigenvalue_nonneg (atlasGraphData 𝔛 P A H) γ hγ hI hs hJ hd)
    (dirichletRealBasis_apply (atlasGraphData 𝔛 P A H) γ hγ hI hs hJ hd) hP
  exact ⟨S, fun t ht => hSℓ ▸ htr t ht⟩

/-- **Target statement on an AtlasPort surface.** With the residuals `DirichletDense` and
Hilbert–Schmidt of the Poisson operator, there are Dirichlet eigenvalues `m` (sorted, `≥ 0`,
read off a Hilbert eigenbasis of `G_D(s)`, finite heat trace) such that
`Tr(R(s)⁻¹ R′(s)) = ∫₀^∞ e^{-st} (2 θ(t) − θ_D(t)) dt`, `θ` the AtlasPort heat trace. -/
theorem atlas_trace_dtnInv_deriv_eq_laplace
    [Infinite (ComplexFibreIntegratedResolventBasisIndex 𝔛 P A H)] {s : ℝ} (hs : 0 < s)
    (hd : DirichletDense ((atlasClosedForm 𝔛 P A H γ hγ).toFormData s hs))
    (hP : IsHilbertSchmidt ((atlasClosedForm 𝔛 P A H γ hγ).toFormData s hs).poisson) :
    ∃ m : ℕ → ℝ,
      (∃ c : HilbertBasis ℕ ℝ (Realify (ComplexFibreLineL2 𝔛 P A H)), ∀ j,
        ((atlasClosedForm 𝔛 P A H γ hγ).toFormData s hs).dirichletResolvent (c j) =
          (s + m j)⁻¹ • c j) ∧
      Monotone m ∧ (∀ j, 0 ≤ m j) ∧ (∀ t : ℝ, 0 < t → Summable fun j => Real.exp (-t * m j)) ∧
      IntegrableOn (fun t => Real.exp (-(s * t)) *
        (2 * spectralTrace (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H) t -
          spectralTrace m t)) (Ioi 0) ∧
      trace (((atlasClosedForm 𝔛 P A H γ hγ).toFormData s hs).dtnInv ∘L
          deriv (atlasClosedForm 𝔛 P A H γ hγ).R s) =
        ∫ t in Ioi 0, Real.exp (-(s * t)) *
          (2 * spectralTrace (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H) t -
            spectralTrace m t) := by
  obtain ⟨S, hS⟩ := atlas_exists_kreinSpectralInputs 𝔛 P A H γ hγ hI hs hd hP
  obtain ⟨hint, htr⟩ := S.trace_eq_laplace
  have hcongr : EqOn (fun t => Real.exp (-(s * t)) * (spectralTrace S.ℓ t - spectralTrace S.m t))
      (fun t => Real.exp (-(s * t)) *
        (2 * spectralTrace (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H) t -
          spectralTrace S.m t)) (Ioi 0) := fun t ht => by
    simp only; rw [hS t ht]
  refine ⟨S.m, ⟨S.c, S.hGD⟩, S.hm, S.hm0, S.hθD, hint.congr_fun hcongr measurableSet_Ioi, ?_⟩
  rw [htr]
  exact setIntegral_congr_fun measurableSet_Ioi hcongr

end Atlas

end ArithCoh.Jorgenson.Gluing.SpectralInputs
