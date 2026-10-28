module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Deligne 1.3, operator-theoretic core: `T*T` and `TT*` have the same nonzero spectrum

For two partially defined linear maps `T : E →. F` and `S : F →. E` (no closedness,
density or boundedness is needed) and a nonzero scalar `μ`, the `μ`-eigenspace of
the composite `S ∘ T` (domain conditions included: `x ∈ dom T`, `T x ∈ dom S`) is
linearly equivalent to the `μ`-eigenspace of `T ∘ S`: the maps are `x ↦ T x` and
`y ↦ μ⁻¹ S y` (`compEigenspaceEquiv`). When `S` is a formal adjoint of `T`
(e.g. `S = T*` for the Hilbert-space adjoint) the forward map multiplies norms
by `√μ` (`compEigenspace_norm_sq`). Hence for `T = ∂̄` the nonzero eigenvalues of
`∂̄*∂̄` on `V^{0,0}` and of `∂̄∂̄*` on `V^{0,1}` coincide *with multiplicity*.

Multiplicities then determine the spectral zeta function: two eigenvalue families
with the same (finite) fibre cardinalities are reindexed by an eigenvalue-preserving
bijection (`exists_equiv_of_fiber_card`), so their Dirichlet series coincide
(`dirichlet_eq_of_fiber_card`), so do any analytic continuations on a
preconnected open set reaching `Re s > 1` (`continuation_eqOn_of_dirichlet`), and
so do the regularized determinants `det' = exp(-ζ'(0))` (`zetaDet_eq_of_dirichlet`).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Topology

namespace ArithCoh.Jorgenson.DeligneQuillen

section Algebra

variable {R E F : Type*} [Field R] [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]

/-- Pairs `(x, T x)` with `T x ∈ dom S` and `S (T x) = μ x`: the graph of the
`μ`-eigenproblem of the composite `S ∘ T`. -/
def eigenGraph (T : E →ₗ.[R] F) (S : F →ₗ.[R] E) (μ : R) : Submodule R (E × F) where
  carrier := {p | p ∈ T.graph ∧ (p.2, μ • p.1) ∈ S.graph}
  add_mem' := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine ⟨T.graph.add_mem h1 h1', ?_⟩
    have := S.graph.add_mem h2 h2'
    simpa [smul_add] using this
  zero_mem' := ⟨T.graph.zero_mem, by simpa using S.graph.zero_mem⟩
  smul_mem' := by
    rintro c ⟨x, y⟩ ⟨h1, h2⟩
    refine ⟨T.graph.smul_mem c h1, ?_⟩
    have := S.graph.smul_mem c h2
    simpa [smul_comm c μ x] using this

theorem mem_eigenGraph {T : E →ₗ.[R] F} {S : F →ₗ.[R] E} {μ : R} {p : E × F} :
    p ∈ eigenGraph T S μ ↔ p ∈ T.graph ∧ (p.2, μ • p.1) ∈ S.graph := Iff.rfl

/-- The `μ`-eigenspace of the composite partial operator `S ∘ T`. -/
def compEigenspace (T : E →ₗ.[R] F) (S : F →ₗ.[R] E) (μ : R) : Submodule R E :=
  (eigenGraph T S μ).map (LinearMap.fst R E F)

/-- Membership is the literal eigen-equation with both domain conditions. -/
theorem mem_compEigenspace {T : E →ₗ.[R] F} {S : F →ₗ.[R] E} {μ : R} {x : E} :
    x ∈ compEigenspace T S μ ↔
      ∃ hx : x ∈ T.domain, ∃ hy : T ⟨x, hx⟩ ∈ S.domain, S ⟨T ⟨x, hx⟩, hy⟩ = μ • x := by
  constructor
  · rintro ⟨⟨x', y⟩, ⟨h1, h2⟩, rfl⟩
    obtain ⟨u, hu1, hu2⟩ := (T.mem_graph_iff).1 h1
    obtain ⟨v, hv1, hv2⟩ := (S.mem_graph_iff).1 h2
    simp only at hu1 hu2 hv1 hv2
    subst hu1
    simp only [LinearMap.fst_apply, Subtype.coe_eta]
    have hy : T u ∈ S.domain := by rw [hu2, ← hv1]; exact v.2
    refine ⟨u.2, hy, ?_⟩
    have hv : (⟨T u, hy⟩ : S.domain) = v := Subtype.ext (by simp [hv1, hu2])
    rw [hv, hv2]
  · rintro ⟨hx, hy, he⟩
    refine ⟨(x, T ⟨x, hx⟩), ⟨T.mem_graph ⟨x, hx⟩, ?_⟩, rfl⟩
    have := S.mem_graph ⟨T ⟨x, hx⟩, hy⟩
    simpa [he] using this

/-- The eigen-graph projects isomorphically onto the eigenspace (`T` is a function). -/
def eigenGraphEquivFst (T : E →ₗ.[R] F) (S : F →ₗ.[R] E) (μ : R) :
    eigenGraph T S μ ≃ₗ[R] compEigenspace T S μ :=
  LinearEquiv.ofBijective ((LinearMap.fst R E F).submoduleMap (eigenGraph T S μ))
    ⟨by
      rintro ⟨⟨x, y⟩, h⟩ ⟨⟨x', y'⟩, h'⟩ hxx
      have hx : x = x' := congrArg Subtype.val hxx
      have hy : y = y' := T.mem_graph_snd_inj h.1 h'.1 hx
      subst hx; subst hy; rfl,
    LinearMap.submoduleMap_surjective _ _⟩

/-- The swap `(x, y) ↦ (y, μ x)`, a linear equivalence when `μ ≠ 0`. -/
def eigenSwap (μ : R) (hμ : μ ≠ 0) : (E × F) ≃ₗ[R] (F × E) where
  toFun p := (p.2, μ • p.1)
  invFun q := (μ⁻¹ • q.2, q.1)
  map_add' p q := by simp [smul_add]
  map_smul' c p := by simp [smul_comm c μ]
  left_inv p := by simp [smul_smul, inv_mul_cancel₀ hμ]
  right_inv q := by simp [smul_smul, mul_inv_cancel₀ hμ]

theorem eigenGraph_map_swap (T : E →ₗ.[R] F) (S : F →ₗ.[R] E) (μ : R) (hμ : μ ≠ 0) :
    (eigenGraph T S μ).map (eigenSwap (E := E) (F := F) μ hμ : (E × F) →ₗ[R] (F × E)) =
      eigenGraph S T μ := by
  ext ⟨y, x'⟩
  constructor
  · rintro ⟨⟨x, y₀⟩, ⟨h1, h2⟩, he⟩
    simp only [eigenSwap, LinearEquiv.coe_coe, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨h2, ?_⟩
    simpa using T.graph.smul_mem μ h1
  · rintro ⟨h1, h2⟩
    refine ⟨(μ⁻¹ • x', y), ⟨?_, ?_⟩, ?_⟩
    · have := T.graph.smul_mem μ⁻¹ h2
      simpa [smul_smul, inv_mul_cancel₀ hμ] using this
    · simpa [smul_smul, mul_inv_cancel₀ hμ] using h1
    · simp [eigenSwap, smul_smul, mul_inv_cancel₀ hμ]

/-- **Core of Lemma 1.3.** For `μ ≠ 0`, the `μ`-eigenspace of `S ∘ T` is linearly
equivalent to the `μ`-eigenspace of `T ∘ S`; the forward map is `x ↦ T x`. -/
def compEigenspaceEquiv (T : E →ₗ.[R] F) (S : F →ₗ.[R] E) (μ : R) (hμ : μ ≠ 0) :
    compEigenspace T S μ ≃ₗ[R] compEigenspace S T μ :=
  (eigenGraphEquivFst T S μ).symm.trans
    (((eigenSwap μ hμ).submoduleMap (eigenGraph T S μ)).trans
      ((LinearEquiv.ofEq _ _ (eigenGraph_map_swap T S μ hμ)).trans
        (eigenGraphEquivFst S T μ)))

theorem compEigenspaceEquiv_apply (T : E →ₗ.[R] F) (S : F →ₗ.[R] E) (μ : R) (hμ : μ ≠ 0)
    (x : compEigenspace T S μ) (hx : (x : E) ∈ T.domain) :
    (compEigenspaceEquiv T S μ hμ x : F) = T ⟨x, hx⟩ := by
  set p := (eigenGraphEquivFst T S μ).symm x with hp
  have hpx : (p : E × F).1 = x := by
    have := congrArg Subtype.val ((eigenGraphEquivFst T S μ).apply_symm_apply x)
    exact this
  have hpT : (p : E × F).2 = T ⟨x, hx⟩ := by
    have h1 := p.2.1
    exact T.mem_graph_snd_inj h1 (T.mem_graph ⟨x, hx⟩) hpx
  change ((eigenSwap μ hμ) (p : E × F)).1 = _
  simp [eigenSwap, hpT]

/-- Multiplicities agree: the eigenspaces of `S ∘ T` and `T ∘ S` at `μ ≠ 0` have
the same dimension. -/
theorem finrank_compEigenspace_eq (T : E →ₗ.[R] F) (S : F →ₗ.[R] E) (μ : R) (hμ : μ ≠ 0) :
    Module.finrank R (compEigenspace T S μ) = Module.finrank R (compEigenspace S T μ) :=
  (compEigenspaceEquiv T S μ hμ).finrank_eq

end Algebra

section Hilbert

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- With `S` a formal adjoint of `T` (in particular `S = T†`), the forward map is a
homothety of ratio `√μ` on the eigenspace of `T*T` at the real eigenvalue `μ`. -/
theorem compEigenspace_norm_sq {T : E →ₗ.[ℂ] F} {S : F →ₗ.[ℂ] E} (hTS : T.IsFormalAdjoint S)
    (μ : ℝ) {x : E} (hx : x ∈ T.domain) (hy : T ⟨x, hx⟩ ∈ S.domain)
    (he : S ⟨T ⟨x, hx⟩, hy⟩ = (μ : ℂ) • x) :
    ‖T ⟨x, hx⟩‖ ^ 2 = μ * ‖x‖ ^ 2 := by
  have h := hTS ⟨x, hx⟩ ⟨T ⟨x, hx⟩, hy⟩
  rw [he, inner_smul_right] at h
  have h2 := congrArg Complex.re h
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h2
  simpa [← Complex.ofReal_pow, Complex.re_ofReal_mul] using h2

end Hilbert

section Zeta

/-- Two eigenvalue families with equal finite fibre cardinalities are related by an
eigenvalue-preserving bijection of their index types. -/
theorem exists_equiv_of_fiber_card {ι κ : Type*} (lam : ι → ℝ) (mu : κ → ℝ)
    [∀ r, Finite {i // lam i = r}] [∀ r, Finite {j // mu j = r}]
    (hcard : ∀ r, Nat.card {i // lam i = r} = Nat.card {j // mu j = r}) :
    ∃ e : ι ≃ κ, ∀ i, mu (e i) = lam i := by
  have hfib : ∀ r, Nonempty ({i // lam i = r} ≃ {j // mu j = r}) :=
    fun r => Finite.card_eq.mp (hcard r)
  let f : ∀ r, {i // lam i = r} ≃ {j // mu j = r} := fun r => (hfib r).some
  refine ⟨(Equiv.sigmaFiberEquiv lam).symm.trans
    ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv mu)), fun i => ?_⟩
  simp only [Equiv.trans_apply, Equiv.sigmaCongrRight_apply, Equiv.sigmaFiberEquiv_apply]
  exact (f (lam i) ⟨i, rfl⟩).2

/-- The Dirichlet series `∑ λ⁻ˢ` depends only on the multiplicities. -/
theorem dirichlet_eq_of_fiber_card {ι κ : Type*} (lam : ι → ℝ) (mu : κ → ℝ)
    [∀ r, Finite {i // lam i = r}] [∀ r, Finite {j // mu j = r}]
    (hcard : ∀ r, Nat.card {i // lam i = r} = Nat.card {j // mu j = r}) (s : ℂ) :
    ∑' i, ((lam i : ℂ) ^ (-s)) = ∑' j, ((mu j : ℂ) ^ (-s)) := by
  obtain ⟨e, he⟩ := exists_equiv_of_fiber_card lam mu hcard
  rw [← e.tsum_eq]
  simp only [he]

/-- Uniqueness of the continuation: two zeta functions, analytic on a preconnected
open set `U` and agreeing with one Dirichlet series on `U ∩ {Re s > 1}` (nonempty),
agree on `U`. -/
theorem continuation_eqOn_of_dirichlet {ζ₁ ζ₂ D : ℂ → ℂ} {U : Set ℂ}
    (h₁ : AnalyticOnNhd ℂ ζ₁ U) (h₂ : AnalyticOnNhd ℂ ζ₂ U) (hU : IsPreconnected U)
    (hUo : IsOpen U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hre : 1 < z₀.re)
    (hD₁ : ∀ s ∈ U, 1 < s.re → ζ₁ s = D s) (hD₂ : ∀ s ∈ U, 1 < s.re → ζ₂ s = D s) :
    Set.EqOn ζ₁ ζ₂ U := by
  refine h₁.eqOn_of_preconnected_of_eventuallyEq h₂ hU hz₀ ?_
  have hopen : IsOpen (U ∩ {s : ℂ | 1 < s.re}) :=
    hUo.inter (isOpen_lt continuous_const Complex.continuous_re)
  filter_upwards [hopen.mem_nhds ⟨hz₀, hre⟩] with s hs
  rw [hD₁ s hs.1 hs.2, hD₂ s hs.1 hs.2]

/-- Regularized determinant `det' = exp(-ζ'(0))` of a zeta function. -/
def zetaDet (ζ : ℂ → ℂ) : ℝ := Real.exp (-(deriv ζ 0).re)

theorem zetaDet_pos (ζ : ℂ → ℂ) : 0 < zetaDet ζ := Real.exp_pos _

/-- Equal multiplicities (equivalently, a common Dirichlet series) give equal `det'`,
for continuations analytic on a preconnected open set containing `0`. -/
theorem zetaDet_eq_of_dirichlet {ζ₁ ζ₂ D : ℂ → ℂ} {U : Set ℂ}
    (h₁ : AnalyticOnNhd ℂ ζ₁ U) (h₂ : AnalyticOnNhd ℂ ζ₂ U) (hU : IsPreconnected U)
    (hUo : IsOpen U) (h0 : (0 : ℂ) ∈ U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hre : 1 < z₀.re)
    (hD₁ : ∀ s ∈ U, 1 < s.re → ζ₁ s = D s) (hD₂ : ∀ s ∈ U, 1 < s.re → ζ₂ s = D s) :
    zetaDet ζ₁ = zetaDet ζ₂ := by
  have heq := continuation_eqOn_of_dirichlet h₁ h₂ hU hUo hz₀ hre hD₁ hD₂
  have hev : ζ₁ =ᶠ[𝓝 0] ζ₂ := Filter.eventually_of_mem (hUo.mem_nhds h0) heq
  unfold zetaDet
  rw [hev.deriv_eq]

end Zeta

end ArithCoh.Jorgenson.DeligneQuillen
