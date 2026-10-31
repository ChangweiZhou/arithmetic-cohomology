module

public import RequestProject.Archimedean.LinearPMapNonzeroEigenspaces
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The abstract Hodge-star comparison of two densely defined operators

Let `T : E → F`, `T' : E' → F'` be densely defined operators between complex Hilbert spaces and
let `J : F → E'`, `J' : F' → E` be conjugate-linear bijections with `⟪J a, J b⟫ = ⟪b, a⟫`
(antiunitaries). Assume the *integration-by-parts identity*

  `⟪T u, J⁻¹ s⟫ = -⟪u, J' (T' s)⟫`   for `u ∈ dom T`, `s ∈ dom T'`,

that both ranges are closed, and that the two weak kernels are mapped into the opposite
strong domains (`ker T* ⊆ J⁻¹ dom T'`, `ker T'* ⊆ J'⁻¹ dom T`; on a surface this is the smoothness
of harmonic forms). Then (`graph_adjoint_to_graph`) `J × (−J'⁻¹)` maps the graph of `T*` into the
graph of `T'`, and (`finrank_eigenspace_eq`) for every real `r` the `r`-eigenspace of `T T*` and the
`r`-eigenspace of `T'* T'` have the same dimension, through `J`.

No closedness of `T`, `T'` is needed beyond what is stated.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ComplexConjugate

namespace ArithCoh.Archimedean.AtlasPort.HodgeStar

open ArithCoh.Archimedean

set_option linter.unusedSectionVars false

variable {E F E' F' : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [CompleteSpace E']
  [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [CompleteSpace F']

/-- Graph membership in the Hilbert adjoint of a densely defined operator. -/
theorem mem_adjoint_graph_iff {T : E →ₗ.[ℂ] F} (hT : Dense (T.domain : Set E)) (y : F) (w : E) :
    (y, w) ∈ T.adjoint.graph ↔ ∀ x : T.domain, ⟪w, (x : E)⟫_ℂ = ⟪y, T x⟫_ℂ := by
  constructor
  · intro h x
    obtain ⟨y', hy, hw⟩ := (LinearPMap.mem_graph_iff _).mp h
    change (y' : F) = y at hy
    change T.adjoint y' = w at hw
    rw [← hw, ← hy]
    exact LinearPMap.adjoint_isFormalAdjoint hT y' x
  · intro h
    have hy : y ∈ T.adjoint.domain := LinearPMap.mem_adjoint_domain_of_exists y ⟨w, h⟩
    rw [LinearPMap.mem_graph_iff]
    refine ⟨⟨y, hy⟩, rfl, ?_⟩
    exact LinearPMap.adjoint_apply_eq hT ⟨y, hy⟩ h

theorem graph_mem {T : E →ₗ.[ℂ] F} (x : T.domain) : ((x : E), T x) ∈ T.graph :=
  T.mem_graph x

theorem exists_of_mem_graph {T : E →ₗ.[ℂ] F} {p : E × F} (hp : p ∈ T.graph) :
    ∃ x : T.domain, (x : E) = p.1 ∧ T x = p.2 :=
  (LinearPMap.mem_graph_iff _).mp hp

section Abstract

variable (T : E →ₗ.[ℂ] F) (T' : E' →ₗ.[ℂ] F') (J : F ≃ₗ⋆[ℂ] E') (J' : F' ≃ₗ⋆[ℂ] E)

/-- The hypotheses of the abstract Hodge-star comparison. -/
structure Data : Prop where
  dense : Dense (T.domain : Set E)
  dense' : Dense (T'.domain : Set E')
  inner_J : ∀ a b, ⟪J a, J b⟫_ℂ = ⟪b, a⟫_ℂ
  inner_J' : ∀ a b, ⟪J' a, J' b⟫_ℂ = ⟪b, a⟫_ℂ
  ibp : ∀ (u : T.domain) (s : T'.domain), ⟪T u, J.symm s⟫_ℂ = -⟪(u : E), J' (T' s)⟫_ℂ
  range : IsClosed (Set.range T)
  range' : IsClosed (Set.range T')
  ker : ∀ y : F, (y, 0) ∈ T.adjoint.graph → J y ∈ T'.domain
  ker' : ∀ h : F', (h, 0) ∈ T'.adjoint.graph → J' h ∈ T.domain

variable {T T' J J'}

theorem Data.inner_symm_left (hD : Data T T' J J') (a : F) (b : E') :
    ⟪a, J.symm b⟫_ℂ = ⟪b, J a⟫_ℂ := by
  have h := hD.inner_J (J.symm b) a
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

theorem Data.inner_symm_left' (hD : Data T T' J J') (a : F') (b : E) :
    ⟪a, J'.symm b⟫_ℂ = ⟪b, J' a⟫_ℂ := by
  have h := hD.inner_J' (J'.symm b) a
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- The swapped data satisfy the same hypotheses. -/
theorem Data.swap (hD : Data T T' J J') : Data T' T J' J where
  dense := hD.dense'
  dense' := hD.dense
  inner_J := hD.inner_J'
  inner_J' := hD.inner_J
  ibp := by
    intro s u
    -- ⟪T' s, J'⁻¹ u⟫ = ⟪u, J' T' s⟫ = -conj ⟪T u, J⁻¹ s⟫ ... = -⟪s, J (T u)⟫
    rw [hD.inner_symm_left' (T' s) (u : E)]
    have h := hD.ibp u s
    have h1 : ⟪(u : E), J' (T' s)⟫_ℂ = -⟪T u, J.symm s⟫_ℂ := by rw [h, neg_neg]
    rw [h1, hD.inner_symm_left (T u) (s : E')]
  range := hD.range'
  range' := hD.range
  ker := hD.ker'
  ker' := hD.ker

/-- Easy direction: `J⁻¹ (dom T') ⊆ dom T*`, with `T* J⁻¹ s = -J' T' s`. -/
theorem Data.adjoint_graph_of_graph (hD : Data T T' J J') (s : T'.domain) :
    (J.symm s, -J' (T' s)) ∈ T.adjoint.graph := by
  rw [mem_adjoint_graph_iff hD.dense]
  intro u
  have h := hD.ibp u s
  calc ⟪-J' (T' s), (u : E)⟫_ℂ = -conj ⟪(u : E), J' (T' s)⟫_ℂ := by
        rw [inner_neg_left, inner_conj_symm]
    _ = conj ⟪T u, J.symm s⟫_ℂ := by rw [h, map_neg]
    _ = _ := inner_conj_symm _ _

/-- The decomposition step: every `T*`-graph point maps into the `T'`-graph. -/
theorem Data.graph_of_adjoint_graph (hD : Data T T' J J') {y : F} {w : E}
    (hy : (y, w) ∈ T.adjoint.graph) : (J y, -J'.symm w) ∈ T'.graph := by
  classical
  let R : Submodule ℂ F' := LinearMap.range T'.toFun
  have hRc : IsClosed (R : Set F') := by
    have : (R : Set F') = Set.range T' := by
      ext z
      simp [R]
    rw [this]
    exact hD.range'
  haveI : CompleteSpace R := hRc.completeSpace_coe
  obtain ⟨a, ha, h, hh, hk⟩ := R.exists_add_mem_mem_orthogonal (-J'.symm w)
  obtain ⟨u', rfl⟩ := ha
  -- `h` is a weak `T'*`-harmonic form
  have hh0 : (h, 0) ∈ T'.adjoint.graph := by
    rw [mem_adjoint_graph_iff hD.dense']
    intro x
    rw [inner_zero_left]
    exact ((Submodule.mem_orthogonal' R h).mp hh (T' x) ⟨x, rfl⟩).symm
  have hv := hD.ker' h hh0
  let v : T.domain := ⟨J' h, hv⟩
  -- `T v = 0`
  have hTv : T v = 0 := by
    have hg := hD.swap.adjoint_graph_of_graph v
    -- (J'⁻¹ (J' h), -J (T v)) ∈ T'*.graph
    change (J'.symm (J' h), -J (T v)) ∈ T'.adjoint.graph at hg
    rw [LinearEquiv.symm_apply_apply] at hg
    have h0 := LinearPMap.mem_graph_snd_inj T'.adjoint hg hh0 rfl
    have : J (T v) = 0 := neg_eq_zero.mp h0
    exact (map_eq_zero_iff J J.injective).mp this
  -- `h = 0`
  have hzero : h = 0 := by
    have h1 : ⟪h, h⟫_ℂ = ⟪h, -J'.symm w⟫_ℂ := by
      rw [hk, inner_add_right, (Submodule.mem_orthogonal' R h).mp hh _ ⟨u', rfl⟩, zero_add]
    have h2 : ⟪h, -J'.symm w⟫_ℂ = -⟪w, J' h⟫_ℂ := by
      rw [inner_neg_right, hD.inner_symm_left']
    have h3 : ⟪w, J' h⟫_ℂ = 0 := by
      have := (mem_adjoint_graph_iff hD.dense y w).mp hy v
      change ⟪w, J' h⟫_ℂ = ⟪y, T v⟫_ℂ at this
      rw [this, hTv, inner_zero_right]
    rw [h2, h3, neg_zero] at h1
    exact inner_self_eq_zero.mp h1
  subst hzero
  rw [add_zero] at hk
  -- `T* (y - J⁻¹ u') = 0`
  have hgu := hD.adjoint_graph_of_graph u'
  change (J.symm u', -J' (T'.toFun u')) ∈ T.adjoint.graph at hgu
  have hTu : -J' (T'.toFun u') = w := by
    change -J' (T' u') = w
    have : T' u' = -J'.symm w := hk.symm
    rw [this, map_neg, LinearEquiv.apply_symm_apply, neg_neg]
  rw [hTu] at hgu
  have hdiff : (y - J.symm u', 0) ∈ T.adjoint.graph := by
    have := T.adjoint.graph.sub_mem hy hgu
    simpa using this
  have hs := hD.ker _ hdiff
  rw [map_sub, LinearEquiv.apply_symm_apply] at hs
  let s : T'.domain := ⟨J y - u', hs⟩
  -- `T' s = 0`
  have hTs : T' s = 0 := by
    have hg := hD.adjoint_graph_of_graph s
    change (J.symm (J y - u'), -J' (T' s)) ∈ T.adjoint.graph at hg
    rw [map_sub, LinearEquiv.symm_apply_apply] at hg
    have h0 := LinearPMap.mem_graph_snd_inj T.adjoint hg hdiff rfl
    have : J' (T' s) = 0 := neg_eq_zero.mp h0
    exact (map_eq_zero_iff J' J'.injective).mp this
  have hsum : J y = (s : E') + (u' : E') := by
    change J y = (J y - u') + u'
    abel
  have hgs := graph_mem s
  rw [hTs] at hgs
  have hg := T'.graph.add_mem hgs (graph_mem u')
  change ((s : E') + (u' : E'), 0 + T' u') ∈ T'.graph at hg
  rw [← hsum, zero_add] at hg
  change (J y, T'.toFun u') ∈ T'.graph at hg
  rw [show T'.toFun u' = -J'.symm w from hk.symm] at hg
  exact hg

/-- The eigenspaces correspond: `T T* y = r y` iff `T'* T' (J y) = r (J y)`, `r` real. -/
theorem Data.mem_one_of_mem_zero (hD : Data T T' J J') (r : ℝ) {y : F}
    (hy : y ∈ partialCompositionEigenspace T.adjoint T (r : ℂ)) :
    J y ∈ partialCompositionEigenspace T' T'.adjoint (r : ℂ) := by
  rw [mem_partialCompositionEigenspace_graph] at hy ⊢
  obtain ⟨w, hw, hTw⟩ := hy
  refine ⟨-J'.symm w, hD.graph_of_adjoint_graph hw, ?_⟩
  obtain ⟨x, hx, hTx⟩ := exists_of_mem_graph hTw
  have h := hD.swap.adjoint_graph_of_graph x
  change (J'.symm x, -J (T x)) ∈ T'.adjoint.graph at h
  rw [hx, hTx] at h
  change (J'.symm w, -J ((r : ℂ) • y)) ∈ T'.adjoint.graph at h
  have h2 : (-J'.symm w, J ((r : ℂ) • y)) ∈ T'.adjoint.graph := by
    simpa only [Prod.neg_mk, neg_neg] using T'.adjoint.graph.neg_mem h
  have hr : J ((r : ℂ) • y) = (r : ℂ) • J y := by
    rw [LinearEquiv.map_smulₛₗ, Complex.conj_ofReal]
  rwa [hr] at h2

theorem Data.mem_zero_of_mem_one (hD : Data T T' J J') (r : ℝ) {x : E'}
    (hx : x ∈ partialCompositionEigenspace T' T'.adjoint (r : ℂ)) :
    J.symm x ∈ partialCompositionEigenspace T.adjoint T (r : ℂ) := by
  rw [mem_partialCompositionEigenspace_graph] at hx ⊢
  obtain ⟨z, hz, hTz⟩ := hx
  obtain ⟨x', hx', hT'x⟩ := exists_of_mem_graph hz
  have h1 := hD.adjoint_graph_of_graph x'
  rw [hx', hT'x] at h1
  change (J.symm x, -J' z) ∈ T.adjoint.graph at h1
  refine ⟨-J' z, h1, ?_⟩
  have h2 := hD.swap.graph_of_adjoint_graph hTz
  have hr : J.symm ((r : ℂ) • x) = (r : ℂ) • J.symm x := by
    rw [LinearEquiv.map_smulₛₗ, Complex.conj_ofReal]
  change (J' z, -J.symm ((r : ℂ) • x)) ∈ T.graph at h2
  have h3 : (-J' z, J.symm ((r : ℂ) • x)) ∈ T.graph := by
    simpa only [Prod.neg_mk, neg_neg] using T.graph.neg_mem h2
  rwa [hr] at h3

/-- **Equal multiplicities.** -/
theorem Data.finrank_eigenspace_eq (hD : Data T T' J J') (r : ℝ) :
    Module.finrank ℂ (partialCompositionEigenspace T.adjoint T (r : ℂ)) =
      Module.finrank ℂ (partialCompositionEigenspace T' T'.adjoint (r : ℂ)) := by
  set S₁ := partialCompositionEigenspace T.adjoint T (r : ℂ)
  set S₂ := partialCompositionEigenspace T' T'.adjoint (r : ℂ)
  let e : S₁ ≃ₗ[ℝ] S₂ :=
    { toFun := fun y => ⟨J (y : F), hD.mem_one_of_mem_zero r y.property⟩
      invFun := fun x => ⟨J.symm (x : E'), hD.mem_zero_of_mem_one r x.property⟩
      left_inv := fun y => Subtype.ext (J.symm_apply_apply (y : F))
      right_inv := fun x => Subtype.ext (J.apply_symm_apply (x : E'))
      map_add' := fun a b => Subtype.ext (map_add J (a : F) (b : F))
      map_smul' := fun c a => by
        apply Subtype.ext
        change J ((c : ℂ) • (a : F)) = (c : ℂ) • J a
        rw [LinearEquiv.map_smulₛₗ, Complex.conj_ofReal] }
  have h := e.finrank_eq
  rw [finrank_real_of_complex, finrank_real_of_complex] at h
  omega

end Abstract

end ArithCoh.Archimedean.AtlasPort.HodgeStar
