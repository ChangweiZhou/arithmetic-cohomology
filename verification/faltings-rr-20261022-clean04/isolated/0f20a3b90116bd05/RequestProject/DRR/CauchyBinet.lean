module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.ExteriorPower.Pairing
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Determinant

/-!
# A Cauchy–Binet identity from exterior-power functoriality

Let `V` be a vector space over a field `K` with a basis `b` indexed by `Fin n`, and let
`x : Fin m → V`, `f : Fin m → Dual K V` satisfy `v = ∑ k, f k v • x k` for all `v` (a "dual basis
family" for `V`).  Then

  `1 = ∑ s ∈ powersetCard (Fin m) n, det_{b*}(f ∘ s) * det_b(x ∘ s)`.

This is the Cauchy–Binet formula for the identity `(x_k)_k · (f_k)_k = id` (not available in
Mathlib); the proof applies the functor `⋀^n` to the factorisation `id_V = π ∘ ι` through `K^m` and
reads off coordinates in the basis of `⋀^n K^m` indexed by `n`-subsets.

It is the key input for the duality `St(P^∨) = St(P)⁻¹` of the Steinitz class (`Duality.lean`).
-/

@[expose] public section

open scoped Set.powersetCard

namespace ArithCoh.DRR

section CauchyBinet

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem one_eq_sum_det_mul_det {n m : ℕ} (b : Module.Basis (Fin n) K V) (x : Fin m → V)
    (f : Fin m → Module.Dual K V) (h : ∀ v, ∑ k, f k v • x k = v) :
    (1 : K) = ∑ s : Set.powersetCard (Fin m) n,
      b.dualBasis.det (fun i => f (Set.powersetCard.ofFinEmbEquiv.symm s i)) *
        b.det (fun i => x (Set.powersetCard.ofFinEmbEquiv.symm s i)) := by
  classical
  let W := Fin m → K
  let ιK : V →ₗ[K] W := LinearMap.pi f
  let πK : W →ₗ[K] V := Fintype.linearCombination K x
  have hπι : πK ∘ₗ ιK = LinearMap.id := by
    ext v
    show Fintype.linearCombination K x (LinearMap.pi f v) = v
    rw [Fintype.linearCombination_apply]
    simpa using h v
  let bW : Module.Basis (Fin m) K W := Pi.basisFun K (Fin m)
  let ω : ⋀[K]^n V := exteriorPower.ιMulti K n b
  have h1 : exteriorPower.map n πK (exteriorPower.map n ιK ω) = ω := by
    have := congrArg (fun F => F ω) (exteriorPower.map_comp (n := n) ιK πK)
    simp only [hπι, exteriorPower.map_id, LinearMap.id_coe, id_eq, LinearMap.coe_comp,
      Function.comp_apply] at this
    exact this.symm
  let B := bW.exteriorPower n
  let a : Set.powersetCard (Fin m) n → Fin n → Fin m :=
    fun s i => Set.powersetCard.ofFinEmbEquiv.symm s i
  have h2 : ∀ s, B.repr (exteriorPower.map n ιK ω) s =
      (Matrix.of fun i j => f (a s j) (b i)).det := by
    intro s
    rw [exteriorPower.basis_repr_apply, show ω = exteriorPower.ιMulti K n b from rfl,
      exteriorPower.map_apply_ιMulti, exteriorPower.ιMultiDual_apply_ιMulti]
    rfl
  have h3 : ∀ s, exteriorPower.map n πK (B s) = exteriorPower.ιMulti K n (fun i => x (a s i)) := by
    intro s
    rw [exteriorPower.basis_apply]
    unfold exteriorPower.ιMulti_family
    rw [exteriorPower.map_apply_ιMulti]
    congr 1
    funext i
    show Fintype.linearCombination K x (Pi.basisFun K (Fin m) (a s i)) = x (a s i)
    rw [Pi.basisFun_apply, Fintype.linearCombination_apply_single, one_smul]
  have hsum : exteriorPower.map n ιK ω = ∑ s, (B.repr (exteriorPower.map n ιK ω) s) • B s :=
    (B.sum_repr _).symm
  have key : ω = ∑ s, (Matrix.of fun i j => f (a s j) (b i)).det •
      exteriorPower.ιMulti K n (fun i => x (a s i)) := by
    calc ω = exteriorPower.map n πK (exteriorPower.map n ιK ω) := h1.symm
      _ = exteriorPower.map n πK (∑ s, (B.repr (exteriorPower.map n ιK ω) s) • B s) := by
          rw [← hsum]
      _ = ∑ s, (B.repr (exteriorPower.map n ιK ω) s) • exteriorPower.map n πK (B s) := by
          rw [map_sum]
          exact Finset.sum_congr rfl (fun s _ => map_smul _ _ _)
      _ = _ := by
          apply Finset.sum_congr rfl
          intro s _
          rw [h2, h3]
  have hfin := congrArg (exteriorPower.alternatingMapLinearEquiv b.det) key
  rw [show ω = exteriorPower.ιMulti K n b from rfl,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, Module.Basis.det_self, map_sum] at hfin
  rw [hfin]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_smul, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, smul_eq_mul]
  congr 1
  rw [Module.Basis.det_apply]
  congr 1
  ext i j
  simp [Module.Basis.toMatrix_apply]
  rfl

/-- Reindexing a basis reindexes its dual basis. -/
theorem dualBasis_reindex {ι ι' : Type*} [Finite ι] [Finite ι'] [DecidableEq ι] [DecidableEq ι'] (b : Module.Basis ι K V)
    (e : ι ≃ ι') : (b.reindex e).dualBasis = b.dualBasis.reindex e := by
  apply Module.Basis.eq_of_apply_eq
  intro i'
  ext v
  simp [Module.Basis.reindex_apply]

/-- **Cauchy–Binet, general index type.**  If `v = ∑ k, f k v • x k` for all `v`, there is a finite
family of index maps `g s : ι → Fin m` with `1 = ∑ s, det_{b*}(f ∘ g s) * det_b(x ∘ g s)`. -/
theorem exists_one_eq_sum_det_mul_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K V) {m : ℕ} (x : Fin m → V) (f : Fin m → Module.Dual K V)
    (h : ∀ v, ∑ k, f k v • x k = v) :
    ∃ (S : Type) (_ : Fintype S) (g : S → ι → Fin m), (1 : K) =
      ∑ s, b.dualBasis.det (fun q => f (g s q)) * b.det (fun q => x (g s q)) := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have h1 := one_eq_sum_det_mul_det (b.reindex e) x f h
  refine ⟨Set.powersetCard (Fin m) (Fintype.card ι), inferInstance,
    fun s q => Set.powersetCard.ofFinEmbEquiv.symm s (e q), ?_⟩
  rw [h1]
  apply Finset.sum_congr rfl
  intro s _
  rw [dualBasis_reindex, Module.Basis.det_reindex, Module.Basis.det_reindex]
  rfl

end CauchyBinet

end ArithCoh.DRR
