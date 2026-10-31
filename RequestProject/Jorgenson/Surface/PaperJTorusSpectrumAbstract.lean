module

public import RequestProject.Jorgenson.Surface.PaperJTransfer
public import RequestProject.Jorgenson.ForwardSquareSpectrumIndexCore

/-!
# From an explicit eigenbasis to `PositiveSpectrumMatch`

Abstract Hilbert-space input for the flat-torus spectrum identification.

* `closure_span_eq_top_of_parseval`: an orthonormal family satisfying Parseval's identity on a
  dense set has dense span (Bessel + Pythagoras).
* `eigenspace_eq_span_of_hilbertBasis`, `finrank_eigenspace_of_hilbertBasis`: if a Hilbert basis
  diagonalises a self-adjoint operator with real eigenvalues `ν`, then the `μ`-eigenspace is the
  span of the basis vectors with `ν k = μ`, and its dimension is their number.
* `resolvent_smooth_eigen`: a smooth section `s` whose `∂̄`-pairing against every smooth section is
  `λ` times its `L²` pairing is an eigenvector of AtlasPort's weak resolvent with eigenvalue
  `(1 + λ)⁻¹`.
* `positiveSpectrumMatch_of_hilbertBasis`: a Hilbert basis of the AtlasPort `L²` space of resolvent
  eigenvectors with eigenvalues `(1 + ν k / c)⁻¹` gives `PositiveSpectrumMatch … ν c`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ComplexConjugate
open Filter Topology

set_option linter.unusedSectionVars false

namespace ArithCoh.Archimedean.AtlasPort.PaperJ.TorusSpectrum

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- An orthonormal family satisfying Parseval on a dense set has dense span. -/
theorem closure_span_eq_top_of_parseval {κ : Type*} {v : κ → E} (hv : Orthonormal ℂ v)
    {D : Set E} (hD : Dense D)
    (hpars : ∀ x ∈ D, ∑' k, ‖⟪v k, x⟫_ℂ‖ ^ 2 = ‖x‖ ^ 2) :
    (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤ := by
  set K := (Submodule.span ℂ (Set.range v)).topologicalClosure with hK
  have hvK : ∀ k, v k ∈ K := fun k =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)
  have hKc : IsClosed (K : Set E) := Submodule.isClosed_topologicalClosure _
  haveI : CompleteSpace K := hKc.completeSpace_coe
  have hsub : D ⊆ K := by
    intro x hx
    set p : E := K.starProjection x
    set r : E := x - p
    have hr : r ∈ Kᗮ := K.sub_starProjection_mem_orthogonal x
    have hp : p ∈ K := K.starProjection_apply_mem x
    have hinner : ∀ k, ⟪v k, x⟫_ℂ = ⟪v k, p⟫_ℂ := by
      intro k
      have : x = p + r := by simp [r]
      rw [this, inner_add_right, Submodule.inner_right_of_mem_orthogonal (hvK k) hr, add_zero]
    have hbessel := hv.tsum_inner_products_le p
    simp_rw [← hinner] at hbessel
    rw [hpars x hx] at hbessel
    have hpyth : ‖x‖ ^ 2 = ‖p‖ ^ 2 + ‖r‖ ^ 2 := by
      have h0 : ⟪p, r⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal hp hr
      have : x = p + r := by simp [r]
      rw [this, sq, sq, sq]
      exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
    have hr0 : ‖r‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖r‖]
    have : r = 0 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hr0
      exact norm_eq_zero.mp this
    have hxp : x = p := sub_eq_zero.mp this
    rw [hxp]
    exact hp
  rw [eq_top_iff]
  intro x _
  have : closure D ⊆ (K : Set E) := closure_minimal hsub hKc
  exact this (hD.closure_eq ▸ Set.mem_univ x)

variable {κ : Type*} (b : HilbertBasis κ ℂ E) (T : E →L[ℂ] E) (hT : IsSelfAdjoint T)
  (ν : κ → ℝ) (hb : ∀ k, T (b k) = (ν k : ℂ) • b k)

include hT hb in
/-- The coefficient of a `μ`-eigenvector on a basis vector with `ν k ≠ μ` vanishes. -/
theorem inner_eq_zero_of_mem_eigenspace {μ : ℂ} {x : E}
    (hx : x ∈ Module.End.eigenspace T.toLinearMap μ) {k : κ} (hk : (ν k : ℂ) ≠ μ) :
    ⟪b k, x⟫_ℂ = 0 := by
  rw [Module.End.mem_eigenspace_iff] at hx
  have h1 : ⟪b k, T x⟫_ℂ = μ * ⟪b k, x⟫_ℂ := by
    change ⟪b k, T.toLinearMap x⟫_ℂ = _
    rw [hx, inner_smul_right]
  have h2 : ⟪b k, T x⟫_ℂ = (ν k : ℂ) * ⟪b k, x⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, hT.adjoint_eq, hb k, inner_smul_left,
      Complex.conj_ofReal]
  have h3 : ((ν k : ℂ) - μ) * ⟪b k, x⟫_ℂ = 0 := by rw [sub_mul, ← h1, ← h2, sub_self]
  exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hk)

include hb in
theorem basis_mem_eigenspace {μ : ℂ} {k : κ} (hk : (ν k : ℂ) = μ) :
    b k ∈ Module.End.eigenspace T.toLinearMap μ := by
  rw [Module.End.mem_eigenspace_iff]
  change T (b k) = _
  rw [hb k, hk]

include hT hb in
/-- If the `μ`-eigenspace is finite dimensional, only finitely many basis vectors have `ν k = μ`. -/
theorem finite_fiber_of_hilbertBasis (μ : ℂ)
    [FiniteDimensional ℂ (Module.End.eigenspace T.toLinearMap μ)] :
    Finite {k // (ν k : ℂ) = μ} := by
  let w : {k // (ν k : ℂ) = μ} → Module.End.eigenspace T.toLinearMap μ :=
    fun k => ⟨b k.val, basis_mem_eigenspace b T ν hb k.property⟩
  have hli : LinearIndependent ℂ w := by
    apply LinearIndependent.of_comp (Module.End.eigenspace T.toLinearMap μ).subtype
    exact b.orthonormal.linearIndependent.comp _ Subtype.val_injective
  exact hli.finite_of_isNoetherian

include hT hb in
/-- The `μ`-eigenspace is spanned by the basis vectors with `ν k = μ` (finite case). -/
theorem eigenspace_eq_span_of_hilbertBasis (μ : ℂ)
    [FiniteDimensional ℂ (Module.End.eigenspace T.toLinearMap μ)] :
    Module.End.eigenspace T.toLinearMap μ =
      Submodule.span ℂ (Set.range (fun k : {k // (ν k : ℂ) = μ} => b k.val)) := by
  classical
  haveI := finite_fiber_of_hilbertBasis b T hT ν hb μ
  haveI : Fintype {k // (ν k : ℂ) = μ} := Fintype.ofFinite _
  apply le_antisymm
  · intro x hx
    have hs := b.hasSum_repr x
    let s : Finset κ := (Finset.univ : Finset {k // (ν k : ℂ) = μ}).map
      ⟨Subtype.val, Subtype.val_injective⟩
    have hzero : ∀ k ∉ s, b.repr x k • b k = 0 := by
      intro k hk
      have hk' : (ν k : ℂ) ≠ μ := by
        intro h
        exact hk (Finset.mem_map.mpr ⟨⟨k, h⟩, Finset.mem_univ _, rfl⟩)
      rw [b.repr_apply_apply, inner_eq_zero_of_mem_eigenspace b T hT ν hb hx hk', zero_smul]
    have hx' : x = ∑ k ∈ s, b.repr x k • b k :=
      hs.unique (hasSum_sum_of_ne_finset_zero hzero)
    rw [hx']
    apply Submodule.sum_mem
    intro k hk
    obtain ⟨k', _, rfl⟩ := Finset.mem_map.mp hk
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k', rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact basis_mem_eigenspace b T ν hb k.property

include hT hb in
/-- The multiplicity of `μ` is the number of basis vectors with `ν k = μ`. -/
theorem finrank_eigenspace_of_hilbertBasis (μ : ℂ)
    [FiniteDimensional ℂ (Module.End.eigenspace T.toLinearMap μ)] :
    Module.finrank ℂ (Module.End.eigenspace T.toLinearMap μ) =
      Nat.card {k // (ν k : ℂ) = μ} := by
  classical
  haveI := finite_fiber_of_hilbertBasis b T hT ν hb μ
  haveI : Fintype {k // (ν k : ℂ) = μ} := Fintype.ofFinite _
  rw [eigenspace_eq_span_of_hilbertBasis b T hT ν hb μ, finrank_span_eq_card, Nat.card_eq_fintype_card]
  exact b.orthonormal.linearIndependent.comp _ Subtype.val_injective

end Abstract

/-! ### AtlasPort -/

section AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)
  (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

/-- A smooth section whose `∂̄`-pairing is `λ` times its `L²` pairing against every smooth section
is an eigenvector of the weak resolvent `(1 + ∂̄*∂̄)⁻¹` with eigenvalue `(1 + λ)⁻¹`. -/
theorem resolvent_smooth_eigen (s : ComplexFibreLineEnergySection 𝔛 P A H) {lam : ℝ}
    (hlam : 0 ≤ lam)
    (h : ∀ v : ComplexFibreLineEnergySection 𝔛 P A H,
      ⟪complexFibreLineL2SmoothDbar 𝔛 P H A s, complexFibreLineL2SmoothDbar 𝔛 P H A v⟫_ℂ =
        (lam : ℂ) * ⟪complexFibreLineL2Embedding 𝔛 P A H s,
          complexFibreLineL2Embedding 𝔛 P A H v⟫_ℂ) :
    complexFibreIntegratedWeakResolvent 𝔛 P A H (complexFibreLineL2Embedding 𝔛 P A H s) =
      (((1 + lam)⁻¹ : ℝ) : ℂ) • complexFibreLineL2Embedding 𝔛 P A H s := by
  set e := complexFibreLineL2Embedding 𝔛 P A H s
  set f : ComplexFibreLineL2 𝔛 P A H := ((1 + lam : ℝ) : ℂ) • e
  set u := complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H s
  have hcl : IsClosed {v : complexFibreIntegratedGlobalGraph 𝔛 P A H |
      ⟪complexFibreIntegratedGlobalGraphInput 𝔛 P A H u,
          complexFibreIntegratedGlobalGraphInput 𝔛 P A H v⟫_ℂ +
        ⟪complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H u,
          complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H v⟫_ℂ =
        ⟪f, complexFibreIntegratedGlobalGraphInput 𝔛 P A H v⟫_ℂ} := by
    apply isClosed_eq
    · exact (continuous_const.inner
        (complexFibreIntegratedGlobalGraphInput 𝔛 P A H).continuous).add
        (continuous_const.inner (complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H).continuous)
    · exact continuous_const.inner (complexFibreIntegratedGlobalGraphInput 𝔛 P A H).continuous
  have hweak : ComplexFibreIntegratedWeakEquation 𝔛 P A H f u := by
    intro v
    refine (complexFibreIntegratedGlobalGraphOfSmooth_denseRange 𝔛 P A H).induction_on v hcl ?_
    intro w
    change ⟪e, complexFibreLineL2Embedding 𝔛 P A H w⟫_ℂ +
        ⟪complexFibreLineL2SmoothDbar 𝔛 P H A s, complexFibreLineL2SmoothDbar 𝔛 P H A w⟫_ℂ =
      ⟪f, complexFibreLineL2Embedding 𝔛 P A H w⟫_ℂ
    rw [h w, inner_smul_left, Complex.conj_ofReal]
    push_cast
    ring
  have hu := complexFibreIntegratedWeakSolution_unique 𝔛 P A H f u hweak
  have hRf : complexFibreIntegratedWeakResolvent 𝔛 P A H f = e := by
    change complexFibreIntegratedGlobalGraphInput 𝔛 P A H
      (complexFibreIntegratedWeakSolution 𝔛 P A H f) = e
    rw [← hu]
    rfl
  have hne : ((1 + lam : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show (1 + lam : ℝ) ≠ 0 by linarith)
  rw [map_smul] at hRf
  calc complexFibreIntegratedWeakResolvent 𝔛 P A H e
      = (((1 + lam : ℝ) : ℂ))⁻¹ • (((1 + lam : ℝ) : ℂ) • complexFibreIntegratedWeakResolvent 𝔛 P A H e) := by
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
    _ = _ := by rw [hRf]; push_cast; rfl

local instance resolventEigenspaceFiniteDimensional (μ : ℂ) :
    FiniteDimensional ℂ (complexFibreIntegratedResolventEigenspace 𝔛 P A H μ) := by
  by_cases hμ : μ = 0
  · subst μ
    rw [complexFibreIntegratedResolventEigenspace_zero 𝔛 P A H]
    infer_instance
  · exact complexFibreIntegratedResolventEigenspace_finiteDimensional 𝔛 P A H μ hμ

/-- **Assembly.** A Hilbert basis of resolvent eigenvectors with eigenvalues `(1 + ν k / c)⁻¹`
identifies the positive AtlasPort spectrum of `c • Δ` with the positive part of `ν`. -/
theorem positiveSpectrumMatch_of_hilbertBasis {κ : Type*}
    (b : HilbertBasis κ ℂ (ComplexFibreLineL2 𝔛 P A H)) (ν : κ → ℝ) {c : ℝ} (hc : 0 < c)
    (hb : ∀ k, complexFibreIntegratedWeakResolvent 𝔛 P A H (b k) =
      (((1 + ν k / c)⁻¹ : ℝ) : ℂ) • b k) :
    PositiveSpectrumMatch 𝔛 P A H
      (fun k : ArithCoh.Jorgenson.ForwardHeatZeta.PositiveIndex ν => ν k.val) c := by
  classical
  set T := complexFibreIntegratedWeakResolvent 𝔛 P A H
  have hT : IsSelfAdjoint T := complexFibreIntegratedWeakResolvent_isSelfAdjoint 𝔛 P A H
  let ρ : κ → ℝ := fun k => (1 + ν k / c)⁻¹
  have hb' : ∀ k, T (b k) = (ρ k : ℂ) • b k := hb
  haveI : ∀ μ, FiniteDimensional ℂ (Module.End.eigenspace T.toLinearMap μ) :=
    resolventEigenspaceFiniteDimensional 𝔛 P A H
  let fib : ℂ → Type _ := fun μ => {k // (ρ k : ℂ) = μ}
  haveI hfin : ∀ μ, Finite (fib μ) := fun μ =>
    finite_fiber_of_hilbertBasis b T hT ρ hb' μ
  have hcard : ∀ μ, Module.finrank ℂ (complexFibreIntegratedResolventEigenspace 𝔛 P A H μ) =
      Nat.card (fib μ) := fun μ => finrank_eigenspace_of_hilbertBasis b T hT ρ hb' μ
  let e1 : ComplexFibreIntegratedResolventBasisIndex 𝔛 P A H ≃ Σ μ : ℂ, fib μ :=
    Equiv.sigmaCongrRight fun μ => (finCongr (hcard μ)).trans (Finite.equivFin (fib μ)).symm
  let e2 : (Σ μ : ℂ, fib μ) ≃ κ := Equiv.sigmaFiberEquiv (fun k => (ρ k : ℂ))
  let e := e1.trans e2
  have he : ∀ i, (ρ (e i) : ℂ) = i.1 := by
    intro i
    exact ((Finite.equivFin (fib i.1)).symm ((finCongr (hcard i.1)) i.2)).property
  have hval : ∀ i, c * complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H i =
      ν (e i) := by
    intro i
    unfold complexFibreIntegratedResolventBasisLaplacianEigenvalue
    rw [← he i, Complex.ofReal_re]
    simp only [ρ, inv_inv]
    field_simp
    ring
  refine ⟨Equiv.subtypeEquiv e ?_, ?_⟩
  · intro i
    rw [← hval i]
    exact ⟨fun h => mul_ne_zero hc.ne' h, fun h h0 => h (by rw [h0, mul_zero])⟩
  · intro i
    exact hval i.val

end AtlasPort

end ArithCoh.Archimedean.AtlasPort.PaperJ.TorusSpectrum
