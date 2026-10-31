import Mathlib.RingTheory.Polynomial.Tower
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.RingTheory.Adjoin.Polynomial
import Mathlib.Algebra.Polynomial.Derivative
/-! # The residue map of `O ⊗_K K'` and Taylor expansion (worker wF1, row Z15 (v))

`O` a `K`-algebra, `π : O →ₐ[K] K'` (FRR: the residue map of the DVR `O_{X_K,x}` onto `K' = κ(x)`).
* `frrZResφ π : O ⊗_K K' → K'`, `o ⊗ c ↦ π(o) c`, the residue map at the `K'`-rational point of `X_{K'}`
  over `x` (`frrZResφ_tmul`, `frrZResφ_left`, `frrZResφ_right`);
* `frrZ_tensor_eq_aeval`: if `K' = K[α]`, every element of `O ⊗_K K'` is `p(1 ⊗ α)` with `p ∈ O[X]`;
* `frrZ_taylor`: `g(y) = 0 ⇒ (y − a)(g'(a) + k (y − a)) = −g(a)`;
* `frrZ_eval_sub`: `p(y) = p(a) + (y − a) q`.
-/
noncomputable section
set_option autoImplicit false
open Polynomial
open scoped TensorProduct
namespace ArithCoh.Deligne.FRR
variable {K O K' : Type*} [Field K] [CommRing O] [Algebra K O] [Field K'] [Algebra K K']
variable (π : O →ₐ[K] K')

/-- The residue map `O ⊗_K K' → K'`, `o ⊗ c ↦ π(o) c`. -/
def frrZResφ : O ⊗[K] K' →ₐ[K] K' :=
  Algebra.TensorProduct.lift π (AlgHom.id K K') fun _ _ => Commute.all _ _

theorem frrZResφ_tmul (o : O) (c : K') : frrZResφ π (o ⊗ₜ c) = π o * c := by
  simp [frrZResφ]

theorem frrZResφ_left (o : O) : frrZResφ π (algebraMap O (O ⊗[K] K') o) = π o := by
  simp [Algebra.TensorProduct.algebraMap_apply, frrZResφ_tmul]

theorem frrZResφ_right (c : K') : frrZResφ π ((1 : O) ⊗ₜ c) = c := by
  simp [frrZResφ_tmul]

/-- `O ⊗_K K'` is generated over `O` by `1 ⊗ α` when `K' = K[α]`. -/
theorem frrZ_tensor_eq_aeval (α : K') (hα : Algebra.adjoin K {α} = ⊤) (r : O ⊗[K] K') :
    ∃ p : O[X], r = aeval ((1 : O) ⊗ₜ[K] α) p := by
  induction r using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul o c =>
    have hc : c ∈ Algebra.adjoin K {α} := hα ▸ Algebra.mem_top
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hc
    obtain ⟨q, rfl⟩ := hc
    refine ⟨C o * q.map (algebraMap K O), ?_⟩
    rw [map_mul, aeval_C, aeval_map_algebraMap]
    have : aeval ((1 : O) ⊗ₜ[K] α) q =
        (Algebra.TensorProduct.includeRight : K' →ₐ[K] O ⊗[K] K') (aeval α q) := by
      rw [← aeval_algHom_apply]; rfl
    rw [this, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rfl
  | add r s hr hs =>
    obtain ⟨p, rfl⟩ := hr
    obtain ⟨q, rfl⟩ := hs
    exact ⟨p + q, by rw [map_add]⟩

variable {R : Type*} [CommRing R] [Algebra K R] [Algebra O R] [IsScalarTower K O R]

/-- Taylor expansion at `a`: `(y − a)(g'(a) + k (y − a)) = −g(a)` when `g(y) = 0`. -/
theorem frrZ_taylor (g : K[X]) (a : O) (y : R) (hy : aeval y g = 0) :
    ∃ k : R, (y - algebraMap O R a) * (algebraMap O R (aeval a (derivative g)) +
      k * (y - algebraMap O R a)) = -algebraMap O R (aeval a g) := by
  obtain ⟨k, hk⟩ := binomExpansion (g.map (algebraMap K R)) (algebraMap O R a) (y - algebraMap O R a)
  refine ⟨k, ?_⟩
  rw [add_sub_cancel, eval_map_algebraMap, hy, derivative_map, eval_map_algebraMap,
    eval_map_algebraMap, aeval_algebraMap_apply, aeval_algebraMap_apply] at hk
  linear_combination -hk

/-- `p(y) = p(a) + (y − a) q`. -/
theorem frrZ_eval_sub (p : O[X]) (a : O) (y : R) :
    ∃ q : R, aeval y p = algebraMap O R (aeval a p) + (y - algebraMap O R a) * q := by
  obtain ⟨q, hq⟩ := sub_dvd_eval_sub y (algebraMap O R a) (p.map (algebraMap O R))
  refine ⟨q, ?_⟩
  rw [eval_map_algebraMap, eval_map_algebraMap, aeval_algebraMap_apply] at hq
  linear_combination hq

end ArithCoh.Deligne.FRR
