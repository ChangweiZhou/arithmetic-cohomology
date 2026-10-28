import FaltingsRRResidueDualityDelta
import Mathlib.RingTheory.Trace.Basic

/-! # Finite residue duality, part 6: diagonal-commuting tensors over the generic fibre

For a finite separable field extension `L/K`, a `K`-basis `d` of `L` and its trace-dual basis
`d^∨`, put `e = Σ_k d^∨_k ⊗ d_k ∈ L ⊗_K L`.

* `traceContract_mul_diagIdem`: `Σ Tr(c x d^∨_k) d_k = c x`.
* `eq_of_traceContract_eq`: the contractions `traceContract c` (`c ∈ L`) are jointly injective.
* `eq_mul_diagIdem`: every tensor `w` killed by the diagonal ideal equals `(μ(w) ⊗ 1) · e`.

With `w` the image of the diagonal element `δ` of a complete-intersection presentation this gives
`δ = (J ⊗ 1) · e`, which identifies the Noether different with `(B : Bᵛ)`.
-/

noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open Module

namespace ArithCoh.Faltings.ResidueDuality

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [Algebra.IsSeparable K L] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `e = Σ_k d^∨_k ⊗ d_k`. -/
def diagIdem (d : Basis ι K L) : L ⊗[K] L := ∑ k, d.traceDual k ⊗ₜ d k

/-- Expansion in `d` through the trace-dual basis. -/
theorem sum_trace_mul_traceDual_smul (d : Basis ι K L) (x : L) :
    ∑ k, Algebra.trace K L (x * d.traceDual k) • d k = x := by
  conv_rhs => rw [← d.sum_repr x]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  have h := Basis.traceDual_repr_apply d.traceDual x k
  rw [Basis.traceDual_traceDual] at h
  rw [h, Algebra.traceForm_apply]

/-- Expansion in `d^∨` through `d`. -/
theorem sum_trace_mul_smul_traceDual (d : Basis ι K L) (x : L) :
    ∑ k, Algebra.trace K L (x * d k) • d.traceDual k = x := by
  conv_rhs => rw [← d.traceDual.sum_repr x]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Basis.traceDual_repr_apply, Algebra.traceForm_apply]

theorem traceContract_mul_diagIdem (d : Basis ι K L) (c x : L) :
    traceContract K L c ((x ⊗ₜ (1 : L)) * diagIdem d) = c * x := by
  rw [diagIdem, Finset.mul_sum, map_sum]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, traceContract_tmul]
  rw [← sum_trace_mul_traceDual_smul d (c * x)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc]

/-- The contractions are jointly injective. -/
theorem eq_of_traceContract_eq (d : Basis ι K L) {w w' : L ⊗[K] L}
    (h : ∀ c : L, traceContract K L c w = traceContract K L c w') : w = w' := by
  let Θ : L ⊗[K] L →ₗ[K] (ι → L) := LinearMap.pi fun m => traceContract K L (d m)
  let Θ' : (ι → L) →ₗ[K] L ⊗[K] L :=
    ∑ m, (TensorProduct.mk K L L (d.traceDual m)).comp (LinearMap.proj m)
  have hinv : ∀ z, Θ' (Θ z) = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [Θ, Θ', LinearMap.coeFn_sum, Finset.sum_apply, LinearMap.comp_apply,
        LinearMap.proj_apply, LinearMap.pi_apply, traceContract_tmul, TensorProduct.mk_apply,
        TensorProduct.tmul_smul]
      conv_rhs => rw [← sum_trace_mul_smul_traceDual d a]
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [TensorProduct.smul_tmul', mul_comm]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hΘ : Θ w = Θ w' := funext fun m => h (d m)
  rw [← hinv w, ← hinv w', hΘ]

/-- **Diagonal-commuting tensors are multiples of `e`.** -/
theorem eq_mul_diagIdem (d : Basis ι K L) (w : L ⊗[K] L)
    (hw : ∀ y : L, w * (y ⊗ₜ (1 : L)) = w * ((1 : L) ⊗ₜ y)) :
    w = (Algebra.TensorProduct.lmul' K w ⊗ₜ (1 : L)) * diagIdem d := by
  refine eq_of_traceContract_eq d fun c => ?_
  rw [traceContract_eq w hw c, traceContract_mul_diagIdem]

end ArithCoh.Faltings.ResidueDuality
