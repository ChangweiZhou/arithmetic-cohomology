import RequestProject.Deligne.FRR.ZDualLatticeTrace
import RequestProject.Deligne.FRR.ZDualLatticeSerre

/-! # Row Z15 `hdual` (R4), step (a): the dual lattice `H⁰` as `I₀ᵛ ∩ x⁻² I₁ᵛ` (worker wF1)

Pure algebra in the setting of `ZDualLatticeSerre` (`k ⊆ E ⊆ F`, `F/E` finite separable, `x ∈ Eˣ`).
* `zd_ker_cech_equiv`: `ker(zdLatCech) ≃ₗ zdLat a ⊓ zdLat a'` inside `F` (`m₁ = m₀`);
* `zdTrDual0 M = {z : ∀ m ∈ M, Tr_{F/E}(z m) ∈ k[x]}`, `zdTrDual1 M = {z : ∀ m ∈ M, Tr_{F/E}(x² z m) ∈ k[y]}`
  (trace duals of a `k`-subspace `M ⊆ F`; they depend only on `M`);
* **`zd_h0_dual_finrank`**: for a lattice model `b₀, b₁, g` of `M₀ = Σ k[x]b₀`, `M₁ = Σ k[y]b₁`,
  `finrank_k ker(zdLatCech (zd_dual_transition …)) = finrank_k (zdTrDual0 M₀ ⊓ zdTrDual1 M₁)`, so `hD0` of
  `frrZ_hdual_of_comparisons` is basis-free: `faltingsZetaH0 (κ − d) = dim_K (I₀ᵛ ∩ x⁻² I₁ᵛ)`.
-/

noncomputable section
set_option autoImplicit false
open Polynomial Module

namespace ArithCoh.Deligne.FRR
universe u

variable {k E F : Type u} [Field k] [Field E] [Algebra k E] [Field F] [Algebra E F] [Algebra k F]
  [IsScalarTower k E F] {r : ℕ} (x : Eˣ) {g : Matrix (Fin r) (Fin r) (LaurentPolynomial k)} {a a' : Fin r → F}
  (hg : ∀ j, a' j = ∑ i, zdφ01 k x (g i j) • a i)

/-- `ker(zdLatCech) ≃ zdLat a ⊓ zdLat a'` (both components are the same element of `F`). -/
def zd_ker_cech_equiv :
    LinearMap.ker (zdLatCech x hg) ≃ₗ[k] (zdLat (zdφ0 k x) a ⊓ zdLat (zdφ1 k x) a' : Submodule k F) where
  toFun p := ⟨(p.1.1 : F), p.1.1.2, by
    have h := congrArg Subtype.val p.2
    simp only [cech2_apply, Submodule.coe_sub, Submodule.coe_inclusion, ZeroMemClass.coe_zero,
      sub_eq_zero] at h
    exact h ▸ p.1.2.2⟩
  invFun z := ⟨(⟨z, z.2.1⟩, ⟨z, z.2.2⟩), by
    simp only [LinearMap.mem_ker]
    exact Subtype.ext (by simp)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv p := by
    have h := congrArg Subtype.val p.2
    simp only [cech2_apply, Submodule.coe_sub, Submodule.coe_inclusion, ZeroMemClass.coe_zero,
      sub_eq_zero] at h
    exact Subtype.ext (Prod.ext rfl (Subtype.ext h.symm))
  right_inv _ := rfl

variable [FiniteDimensional E F] [Algebra.IsSeparable E F]

/-- `M ↦ {z : ∀ m ∈ M, Tr(z m) ∈ k[x]}`. -/
def zdTrDual0 (M : Submodule k F) : Submodule k F where
  carrier := {z | ∀ m ∈ M, Algebra.trace E F (z * m) ∈ (zdφ0 k x).range}
  add_mem' {z z'} hz hz' m hm := by
    rw [add_mul, map_add]; exact Subalgebra.add_mem _ (hz m hm) (hz' m hm)
  zero_mem' m _ := by rw [zero_mul, map_zero]; exact Subalgebra.zero_mem _
  smul_mem' c z hz m hm := by
    rw [smul_mul_assoc, ← algebraMap_smul E, map_smul, smul_eq_mul]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c) (hz m hm)

/-- `M ↦ {z : ∀ m ∈ M, Tr(x² z m) ∈ k[y]}`. -/
def zdTrDual1 (M : Submodule k F) : Submodule k F where
  carrier := {z | ∀ m ∈ M, Algebra.trace E F ((((x ^ (2 : ℤ) : Eˣ) : E) • z) * m) ∈ (zdφ1 k x).range}
  add_mem' {z z'} hz hz' m hm := by
    rw [smul_add, add_mul, map_add]; exact Subalgebra.add_mem _ (hz m hm) (hz' m hm)
  zero_mem' m _ := by rw [smul_zero, zero_mul, map_zero]; exact Subalgebra.zero_mem _
  smul_mem' c z hz m hm := by
    rw [smul_comm, smul_mul_assoc, ← algebraMap_smul E, map_smul, smul_eq_mul]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c) (hz m hm)

variable {g' : Matrix (Fin r) (Fin r) (LaurentPolynomial k)} {b0 b1 : Basis (Fin r) E F} (hgg : g * g' = 1)
  (hgb : ∀ j, b1 j = ∑ i, zdφ01 k x (g i j) • b0 i)

/-- **The dual lattice `H⁰` is `I₀ᵛ ∩ x⁻² I₁ᵛ`.** -/
theorem zd_h0_dual_finrank :
    finrank k (LinearMap.ker (zdLatCech x (zd_dual_transition hgg hgb))) =
      finrank k (zdTrDual0 (E := E) x (zdLat (zdφ0 k x) b0) ⊓ zdTrDual1 x (zdLat (zdφ1 k x) b1) : Submodule k F) := by
  rw [(zd_ker_cech_equiv x (zd_dual_transition hgg hgb)).finrank_eq]
  have e0 : zdLat (zdφ0 k x) b0.traceDual = zdTrDual0 (E := E) x (zdLat (zdφ0 k x) b0) :=
    Submodule.ext fun z => zd_mem_lat_traceDual_iff (zdφ0 k x) b0 z
  have e1 : zdLat (zdφ1 k x) (zdDual1 x b1) = zdTrDual1 x (zdLat (zdφ1 k x) b1) :=
    Submodule.ext fun z => zd_mem_lat_dual1_iff (k := k) x b1 z
  rw [e0, e1]

end ArithCoh.Deligne.FRR
