module

public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Data.Complex.Basic

/-! Nonzero eigenspaces of two partial compositions are canonically equivalent.
The construction retains both domain conditions through the actual graphs.
No boundedness, adjointness, closedness or spectral completeness is assumed.
In particular it applies to an unbounded operator and its genuine adjoint. -/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean

variable {E F : Type*} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup F] [Module ℂ F]

/-- Swap the two components, multiplying the former input by the eigenvalue. -/
def partialEigenSwap (lam : ℂ) : E × F →ₗ[ℂ] F × E where
  toFun p := (p.2, lam • p.1)
  map_add' p q := by
    change (p.2 + q.2, lam • (p.1 + q.1)) = (p.2 + q.2, lam • p.1 + lam • q.1)
    rw [smul_add]
  map_smul' c p := by
    change (c • p.2, lam • (c • p.1)) = (c • p.2, c • (lam • p.1))
    rw [smul_comm lam c p.1]

theorem partialEigenSwap_twice (lam : ℂ) (p : E × F) :
    partialEigenSwap lam (partialEigenSwap lam p) = lam • p := rfl

/-- A pair represents an eigenvector of S T precisely when T x = y and
S y = lam x, with each equality lying in the literal partial-operator graph. -/
def partialEigenPairs (T : E →ₗ.[ℂ] F) (S : F →ₗ.[ℂ] E) (lam : ℂ) :
    Submodule ℂ (E × F) :=
  T.graph ⊓ S.graph.comap (partialEigenSwap lam)

theorem mem_partialEigenPairs (T : E →ₗ.[ℂ] F) (S : F →ₗ.[ℂ] E)
    (lam : ℂ) (p : E × F) :
    p ∈ partialEigenPairs T S lam ↔ p ∈ T.graph ∧ (p.2, lam • p.1) ∈ S.graph := Iff.rfl

theorem partialEigenSwap_mem (T : E →ₗ.[ℂ] F) (S : F →ₗ.[ℂ] E)
    (lam : ℂ) {p : E × F} (hp : p ∈ partialEigenPairs T S lam) :
    partialEigenSwap lam p ∈ partialEigenPairs S T lam := by
  refine ⟨hp.2, ?_⟩
  change partialEigenSwap lam (partialEigenSwap lam p) ∈ T.graph
  rw [partialEigenSwap_twice]
  exact T.graph.smul_mem lam hp.1

def partialEigenPairsSwapMap (T : E →ₗ.[ℂ] F) (S : F →ₗ.[ℂ] E)
    (lam : ℂ) : partialEigenPairs T S lam →ₗ[ℂ] partialEigenPairs S T lam where
  toFun p := ⟨partialEigenSwap lam p.val, partialEigenSwap_mem T S lam p.property⟩
  map_add' p q := by
    apply Subtype.ext
    exact map_add (partialEigenSwap lam) p.val q.val
  map_smul' c p := by
    apply Subtype.ext
    exact map_smul (partialEigenSwap lam) c p.val

/-- Swapping the two actual graphs is invertible at every nonzero eigenvalue. -/
def partialEigenPairsEquivSwap (T : E →ₗ.[ℂ] F) (S : F →ₗ.[ℂ] E)
    (lam : ℂ) (hlam : lam ≠ 0) : partialEigenPairs T S lam ≃ₗ[ℂ] partialEigenPairs S T lam where
  toFun := partialEigenPairsSwapMap T S lam
  invFun q := lam⁻¹ • partialEigenPairsSwapMap S T lam q
  left_inv p := by
    apply Subtype.ext
    change lam⁻¹ • partialEigenSwap lam (partialEigenSwap lam p.val) = p.val
    rw [partialEigenSwap_twice, inv_smul_smul₀ hlam]
  right_inv q := by
    apply Subtype.ext
    change partialEigenSwap lam (lam⁻¹ • partialEigenSwap lam q.val) = q.val
    rw [map_smul, partialEigenSwap_twice, inv_smul_smul₀ hlam]
  map_add' := map_add (partialEigenPairsSwapMap T S lam)
  map_smul' := map_smul (partialEigenPairsSwapMap T S lam)

/-- The actual input of a paired eigenvector. -/
def partialEigenPairsInput (T : E →ₗ.[ℂ] F) (S : F →ₗ.[ℂ] E)
    (lam : ℂ) : partialEigenPairs T S lam →ₗ[ℂ] E :=
  (LinearMap.fst ℂ E F).comp (partialEigenPairs T S lam).subtype

theorem partialEigenPairsInput_injective (T : E →ₗ.[ℂ] F) (S : F →ₗ.[ℂ] E)
    (lam : ℂ) : Function.Injective (partialEigenPairsInput T S lam) := by
  intro p q hpq
  apply Subtype.ext
  exact Prod.ext hpq (T.mem_graph_snd_inj p.property.1 q.property.1 hpq)

/-- The eigenspace of S T in E, including both unbounded domain conditions. -/
def partialCompositionEigenspace (T : E →ₗ.[ℂ] F) (S : F →ₗ.[ℂ] E)
    (lam : ℂ) : Submodule ℂ E :=
  LinearMap.range (partialEigenPairsInput T S lam)

theorem mem_partialCompositionEigenspace_graph (T : E →ₗ.[ℂ] F) (S : F →ₗ.[ℂ] E)
    (lam : ℂ) (x : E) :
    x ∈ partialCompositionEigenspace T S lam ↔
      ∃ y : F, (x, y) ∈ T.graph ∧ (y, lam • x) ∈ S.graph := by
  constructor
  · rintro ⟨p, hp⟩
    change p.val.1 = x at hp
    subst x
    exact ⟨p.val.2, p.property⟩
  · rintro ⟨y, hy⟩
    exact ⟨⟨(x, y), hy⟩, rfl⟩

/-- Expanded domain-sensitive eigenvalue equation. -/
theorem mem_partialCompositionEigenspace (T : E →ₗ.[ℂ] F) (S : F →ₗ.[ℂ] E)
    (lam : ℂ) (x : E) :
    x ∈ partialCompositionEigenspace T S lam ↔
      ∃ hx : x ∈ T.domain, ∃ hy : T ⟨x, hx⟩ ∈ S.domain,
        S ⟨T ⟨x, hx⟩, hy⟩ = lam • x := by
  rw [mem_partialCompositionEigenspace_graph]
  constructor
  · rintro ⟨y, hT, hS⟩
    obtain ⟨u, rfl, rfl⟩ := (LinearPMap.mem_graph_iff T).mp hT
    obtain ⟨v, hv, hSv⟩ := (LinearPMap.mem_graph_iff S).mp hS
    change (v : F) = T u at hv
    have hd : T u ∈ S.domain := hv ▸ v.property
    refine ⟨u.property, hd, ?_⟩
    exact (congrArg S (Subtype.ext hv.symm)).trans hSv
  · rintro ⟨hx, hy, he⟩
    exact ⟨T ⟨x, hx⟩, T.mem_graph ⟨x, hx⟩,
      (LinearPMap.mem_graph_iff S).mpr ⟨⟨T ⟨x, hx⟩, hy⟩, rfl, he⟩⟩

/-- Projection identifies the graph-pair model with the literal input eigenspace. -/
def partialEigenPairsEquivInput (T : E →ₗ.[ℂ] F) (S : F →ₗ.[ℂ] E)
    (lam : ℂ) : partialEigenPairs T S lam ≃ₗ[ℂ] partialCompositionEigenspace T S lam :=
  LinearEquiv.ofInjective (partialEigenPairsInput T S lam)
    (partialEigenPairsInput_injective T S lam)

/-- Nonzero eigenspaces of S T and T S are equivalent, without discarding domains. -/
def partialCompositionEigenspaceEquivSwap (T : E →ₗ.[ℂ] F) (S : F →ₗ.[ℂ] E)
    (lam : ℂ) (hlam : lam ≠ 0) :
    partialCompositionEigenspace T S lam ≃ₗ[ℂ] partialCompositionEigenspace S T lam :=
  (partialEigenPairsEquivInput T S lam).symm.trans
    ((partialEigenPairsEquivSwap T S lam hlam).trans (partialEigenPairsEquivInput S T lam))

/-- The forward map is the original operator, with its actual domain membership. -/
theorem partialCompositionEigenspaceEquivSwap_apply
    (T : E →ₗ.[ℂ] F) (S : F →ₗ.[ℂ] E) (lam : ℂ) (hlam : lam ≠ 0)
    (x : partialCompositionEigenspace T S lam) (hx : (x : E) ∈ T.domain) :
    (partialCompositionEigenspaceEquivSwap T S lam hlam x : F) = T ⟨x.val, hx⟩ := by
  let p := (partialEigenPairsEquivInput T S lam).symm x
  have hp : p.val.1 = x.val :=
    congrArg Subtype.val ((partialEigenPairsEquivInput T S lam).apply_symm_apply x)
  change p.val.2 = T ⟨x.val, hx⟩
  have hg : (x.val, p.val.2) ∈ T.graph := hp ▸ p.property.1
  exact T.mem_graph_snd_inj hg (T.mem_graph ⟨x.val, hx⟩) rfl

/-- The inverse is lam⁻¹ times the other original operator on its actual domain. -/
theorem partialCompositionEigenspaceEquivSwap_symm_apply
    (T : E →ₗ.[ℂ] F) (S : F →ₗ.[ℂ] E) (lam : ℂ) (hlam : lam ≠ 0)
    (y : partialCompositionEigenspace S T lam) (hy : (y : F) ∈ S.domain) :
    ((partialCompositionEigenspaceEquivSwap T S lam hlam).symm y : E) =
      lam⁻¹ • S ⟨y.val, hy⟩ := by
  let p := (partialEigenPairsEquivInput S T lam).symm y
  have hp : p.val.1 = y.val :=
    congrArg Subtype.val ((partialEigenPairsEquivInput S T lam).apply_symm_apply y)
  change lam⁻¹ • p.val.2 = lam⁻¹ • S ⟨y.val, hy⟩
  congr 1
  have hg : (y.val, p.val.2) ∈ S.graph := hp ▸ p.property.1
  exact S.mem_graph_snd_inj hg (S.mem_graph ⟨y.val, hy⟩) rfl

/-- Each nonzero eigenvalue has equal multiplicity in the two orders. -/
theorem partialCompositionEigenspace_finrank_eq
    (T : E →ₗ.[ℂ] F) (S : F →ₗ.[ℂ] E) (lam : ℂ) (hlam : lam ≠ 0) :
    Module.finrank ℂ (partialCompositionEigenspace T S lam) =
      Module.finrank ℂ (partialCompositionEigenspace S T lam) :=
  (partialCompositionEigenspaceEquivSwap T S lam hlam).finrank_eq

end ArithCoh.Archimedean
