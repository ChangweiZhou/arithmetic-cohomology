import RequestProject.Deligne.FRR.ZDualLattice
import Mathlib.RingTheory.Trace.Basic

/-! # Serre duality for every lattice bundle `O(D)` on a curve finite over `ℙ¹_k` (worker wF1)

`k` any field, `F/E` finite separable, `b₀, b₁` `E`-bases of `F` with `b₁ = b₀·g`,
`g ∈ GL_r(k[x^±])`: the bundle `I = (Σ k[x]b₀ᵢ, Σ k[y]b₁ⱼ)` (e.g. `O(D)` on two affine charts
finite free over `k[x]`, `k[y]`). No algebraic closure and no Kähler differentials are used.
* `zdDual1 x b₁ = x⁻²·b₁^∨` (trace-dual basis, `dy ↦ x⁻² dx`); `zd_b0_eq`;
  **`zd_dual_transition`**: the trace-dual bundle `Iᵛ = (Σ k[x]b₀^∨, Σ k[y]x⁻²b₁^∨)` is glued by
  `dualM g′ = x⁻²g′ᵀ`.
* **`zd_lattice_h1_eq_h0_dual`**: `h¹(I) = h⁰(Iᵛ)`; **`zd_lattice_h0_eq_h1_dual`**: `h⁰(I) = h¹(Iᵛ)`.
  Proof: `zd_lat_isQIso` for `I` and for `Iᵛ`, and the duality of `p1BundleData g g'`.
`ZDualLatticeTrace` identifies `Iᵛ` chartwise with the trace dual `{z : Tr(z·I) ⊆ S}`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Polynomial LaurentPolynomial Module Matrix
namespace ArithCoh.Deligne.FRR
universe u

variable {k E F : Type u} [Field k] [Field E] [Algebra k E] [Field F] [Algebra E F] [Algebra k F]
  [IsScalarTower k E F] [FiniteDimensional E F] [Algebra.IsSeparable E F] {r : ℕ}
  {x : Eˣ} {g g' : Matrix (Fin r) (Fin r) k[T;T⁻¹]} {b0 b1 : Basis (Fin r) E F}

/-- The chart-`U₁` frame of the dual lattice: `x⁻²·b₁^∨` (the `dy ↦ x⁻² dx` twist). -/
def zdDual1 (x : Eˣ) (b1 : Basis (Fin r) E F) : Fin r → F :=
  fun j => ((x ^ (-2 : ℤ) : Eˣ) : E) • b1.traceDual j

theorem zdDual1_linearIndependent (x : Eˣ) (b1 : Basis (Fin r) E F) :
    LinearIndependent E (zdDual1 x b1) := by
  have h := b1.traceDual.linearIndependent.units_smul (fun _ => x ^ (-2 : ℤ))
  convert h using 1

theorem zdφ01_T (x : Eˣ) (n : ℤ) : zdφ01 k x (T n) = ((x ^ n : Eˣ) : E) :=
  LaurentPolynomial.eval₂_T _ _ n

/-- The inverse transition: `b₀ᵢ = Σₗ g′ₗᵢ(x) b₁ₗ`. -/
theorem zd_b0_eq (hgg : g * g' = 1) (hg : ∀ j, b1 j = ∑ i, zdφ01 k x (g i j) • b0 i) (i : Fin r) :
    b0 i = ∑ l, zdφ01 k x (g' l i) • b1 l := by
  rw [Finset.sum_congr rfl fun l _ => by rw [hg l]]
  conv_rhs => arg 2; ext l; rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  have e : ∀ m, ∑ l, zdφ01 k x (g' l i) * zdφ01 k x (g m l) = zdφ01 k x ((g * g') m i) := by
    intro m; rw [Matrix.mul_apply, map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_mul, mul_comm]
  simp only [smul_smul, ← Finset.sum_smul, e, hgg, Matrix.one_apply]
  rw [Finset.sum_eq_single i (fun m _ hm => by rw [if_neg hm, map_zero, zero_smul])
    (fun h => absurd (Finset.mem_univ i) h), if_pos rfl, map_one, one_smul]

/-- **The transition of the dual lattice is `dualM g′ = x⁻² g′ᵀ`**:
`x⁻² b₁^∨ⱼ = Σᵢ (x⁻² g′ⱼᵢ)(x) b₀^∨ᵢ`. -/
theorem zd_dual_transition (hgg : g * g' = 1) (hg : ∀ j, b1 j = ∑ i, zdφ01 k x (g i j) • b0 i)
    (j : Fin r) : zdDual1 x b1 j = ∑ i, zdφ01 k x (dualM g' i j) • b0.traceDual i := by
  conv_lhs => rw [← b0.traceDual.sum_repr (zdDual1 x b1 j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [Basis.traceDual_repr_apply, Algebra.traceForm_apply, zdDual1, smul_mul_assoc, map_smul,
    zd_b0_eq hgg hg i, Finset.mul_sum, map_sum]
  simp only [dualM, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, map_mul, zdφ01_T]
  congr 1
  simp only [mul_smul_comm, map_smul, Basis.trace_traceDual_mul, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

variable (hx : Transcendental k (x : E)) (hgg : g * g' = 1) (hg'g : g' * g = 1)
  (hg : ∀ j, b1 j = ∑ i, zdφ01 k x (g i j) • b0 i)

include hx hgg hg'g in
/-- **Serre duality for a lattice bundle on a curve finite over `ℙ¹_k`**:
`h¹(I) = h⁰(Iᵛ)`, where `I = (Σ k[x]b₀ᵢ, Σ k[y]b₁ⱼ)` glued in `Σ k[x^±]b₀ᵢ` by `b₁ = b₀·g`, and
`Iᵛ = (Σ k[x]b₀^∨ᵢ, Σ k[y]x⁻²b₁^∨ⱼ)` is its trace dual twisted by `dx`. -/
theorem zd_lattice_h1_eq_h0_dual :
    finrank k (zdLat (zdφ01 k x) b0 ⧸ LinearMap.range (zdLatCech x hg)) =
      finrank k (LinearMap.ker (zdLatCech x (zd_dual_transition hgg hg))) := by
  rw [← (zd_lat_isQIso hx b0.linearIndependent b1.linearIndependent hg).cohH1Equiv.finrank_eq]
  refine ((p1BundleData g g' hgg hg'g).finrank_h0_dual_eq_h1).symm.trans ?_
  exact (zd_lat_isQIso hx b0.traceDual.linearIndependent (zdDual1_linearIndependent x b1)
    (zd_dual_transition hgg hg)).cohH0Equiv.finrank_eq

include hx hgg hg'g in
/-- **The other degree**: `h⁰(I) = h¹(Iᵛ)`. -/
theorem zd_lattice_h0_eq_h1_dual :
    finrank k (LinearMap.ker (zdLatCech x hg)) =
      finrank k (zdLat (zdφ01 k x) b0.traceDual ⧸
        LinearMap.range (zdLatCech x (zd_dual_transition hgg hg))) := by
  rw [← (zd_lat_isQIso hx b0.linearIndependent b1.linearIndependent hg).cohH0Equiv.finrank_eq]
  refine ((p1BundleData g g' hgg hg'g).finrank_h1_dual_eq_h0).symm.trans ?_
  exact (zd_lat_isQIso hx b0.traceDual.linearIndependent (zdDual1_linearIndependent x b1)
    (zd_dual_transition hgg hg)).cohH1Equiv.finrank_eq

end ArithCoh.Deligne.FRR
