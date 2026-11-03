import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
# Bases cut out of an ambient basis

General infrastructure. Let `ψ : V → M` be injective and `e` a basis of `M`. Suppose that every
`ψ v` is supported on the image of an injective `ι : Fin r → α`, and that there are `s j : V`
with `ψ (s j) = e (ι j)`. Then `s` is a basis of `V` (`subBasis`), with coordinates read off
`e` (`subBasis_repr`).
-/

noncomputable section

open Module

namespace ArithCoh.Infrastructure

variable {R V M α : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup M]
  [Module R M] {r : ℕ} (e : Basis α R M) (ψ : V →ₗ[R] M) (hψ : Function.Injective ψ)
  (ι : Fin r → α) (hι : Function.Injective ι) (s : Fin r → V) (hs : ∀ j, ψ (s j) = e (ι j))
  (hsupp : ∀ v a, a ∉ Set.range ι → e.repr (ψ v) a = 0)

/-- The coordinate map. -/
def subCoord : V →ₗ[R] (Fin r → R) where
  toFun v j := e.repr (ψ v) (ι j)
  map_add' a b := by ext j; simp
  map_smul' c a := by ext j; simp

include hι hs in
lemma subCoord_sum (c : Fin r → R) : subCoord e ψ ι (∑ j, c j • s j) = c := by
  ext i
  simp only [subCoord, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, hs,
    Basis.repr_self, Finset.sum_apply, Finsupp.coe_finset_sum, Finsupp.coe_smul,
    Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Finsupp.single_apply, (Function.Injective.eq_iff hι), hj]
  · simp

include hψ hι hs hsupp in
lemma sum_subCoord (v : V) : ∑ j, subCoord e ψ ι v j • s j = v := by
  apply hψ
  rw [map_sum]
  simp only [map_smul, hs]
  refine e.ext_elem fun a => ?_
  simp only [map_sum, map_smul, Basis.repr_self, Finsupp.coe_finset_sum, Finsupp.coe_smul,
    Finset.sum_apply, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, subCoord, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases ha : a ∈ Set.range ι
  · obtain ⟨i, rfl⟩ := ha
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Finsupp.single_apply, (Function.Injective.eq_iff hι), hj]
    · simp
  · rw [hsupp v a ha]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : ι j ≠ a := fun h => ha ⟨j, h⟩
    simp [Finsupp.single_apply, this]

include hψ hι hs hsupp in
/-- **The basis of `V` cut out of `e`.** -/
def subBasis : Basis (Fin r) R V :=
  Basis.ofEquivFun
    (LinearEquiv.ofLinear (subCoord e ψ ι)
      { toFun := fun c => ∑ j, c j • s j
        map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c a => by simp [Finset.smul_sum, smul_smul] }
      (LinearMap.ext fun c => subCoord_sum e ψ ι hι s hs c)
      (LinearMap.ext fun v => sum_subCoord e ψ hψ ι hι s hs hsupp v))

@[simp] lemma subBasis_apply (j : Fin r) : subBasis e ψ hψ ι hι s hs hsupp j = s j := by
  simp only [subBasis, Basis.coe_ofEquivFun, LinearEquiv.ofLinear_symm_apply, LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [Pi.single_apply, hi]
  · simp

@[simp] lemma subBasis_repr (v : V) (j : Fin r) :
    (subBasis e ψ hψ ι hι s hs hsupp).repr v j = e.repr (ψ v) (ι j) := by
  simp [subBasis, subCoord]

end ArithCoh.Infrastructure
