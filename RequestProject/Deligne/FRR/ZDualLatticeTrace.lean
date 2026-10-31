import RequestProject.Deligne.FRR.ZDualLatticeSerre

/-! # The dual lattice bundle is the trace dual (worker wF1, Z15 `hdual`)

* **`zd_mem_lat_traceDual_iff`**: `Σ S·b^∨ᵢ = {z ∈ F : Tr_{F/E}(z · Σ S·bᵢ) ⊆ S}` (charts `U₀`, `U₀₁`);
* **`zd_mem_lat_dual1_iff`**: `Σ k[y]·x⁻²b₁^∨ⱼ = {z : Tr(x² z · Σ k[y]b₁ⱼ) ⊆ k[y]}` (chart `U₁`).
So `H⁰(Iᵛ)` in `zd_lattice_h1_eq_h0_dual` is `{z ∈ F : Tr(z I₀) ⊆ k[x], Tr(x² z I₁) ⊆ k[y]}`: the
global `z dx` integral against `I` (chartwise `= I⁻¹·Oᵛ` by `zd_traceDual_mul`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Polynomial LaurentPolynomial Module Matrix
namespace ArithCoh.Deligne.FRR
universe u

variable {k E F : Type u} [Field k] [Field E] [Algebra k E] [Field F] [Algebra E F] [Algebra k F]
  [IsScalarTower k E F] [FiniteDimensional E F] [Algebra.IsSeparable E F] {r : ℕ}
  {S : Type u} [CommRing S] [Algebra k S]

omit [FiniteDimensional E F] [Algebra.IsSeparable E F] in
theorem zdC_single (φ : S →ₐ[k] E) (a : Fin r → F) (i : Fin r) :
    zdC φ a (Pi.single i 1) = a i := by
  rw [zdC_apply, Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero,
    zero_smul]) (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, map_one, one_smul]

omit [FiniteDimensional E F] [Algebra.IsSeparable E F] in
theorem zd_mem_lat (φ : S →ₐ[k] E) (a : Fin r → F) (i : Fin r) : a i ∈ zdLat φ a :=
  ⟨Pi.single i 1, zdC_single φ a i⟩

/-- **The dual lattice is the trace dual**: `Σ S·b^∨ᵢ = {z ∈ F : Tr(z · Σ S·bᵢ) ⊆ S}`. So on each
chart, the dual side of `zd_lattice_h1_eq_h0_dual` is `Hom_S(I, S)` through `Tr_{F/E}`. -/
theorem zd_mem_lat_traceDual_iff (φ : S →ₐ[k] E) (b : Basis (Fin r) E F) (z : F) :
    z ∈ zdLat φ b.traceDual ↔ ∀ m ∈ zdLat φ b, Algebra.trace E F (z * m) ∈ φ.range := by
  constructor
  · rintro ⟨p, rfl⟩ _ ⟨q, rfl⟩
    refine ⟨∑ i, p i * q i, ?_⟩
    simp only [zdC_apply, Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_smul_comm, map_smul,
      Basis.trace_traceDual_mul, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, map_mul]
    rfl
  · intro h
    choose p hp using fun i => h (b i) (zd_mem_lat φ b i)
    refine ⟨p, ?_⟩
    conv_rhs => rw [← b.traceDual.sum_repr z]
    rw [zdC_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Basis.traceDual_repr_apply, Algebra.traceForm_apply, ← hp i]
    rfl

omit [FiniteDimensional E F] [Algebra.IsSeparable E F] in
theorem zdC_smul (φ : S →ₐ[k] E) (c : E) (a : Fin r → F) (p : Fin r → S) :
    zdC φ (fun i => c • a i) p = c • zdC φ a p := by
  simp only [zdC_apply, Finset.smul_sum, smul_smul, mul_comm c]

/-- **The chart-`U₁` dual lattice**: `z ∈ Σ k[y]·x⁻²b₁^∨ⱼ ↔ Tr(x² z · Σ k[y]b₁ⱼ) ⊆ k[y]`, i.e. `z dx`
with `z dx = (x² z)·(−dy)` integral against `I₁` for the `k[y]`-trace pairing. -/
theorem zd_mem_lat_dual1_iff (x : Eˣ) (b1 : Basis (Fin r) E F) (z : F) :
    z ∈ zdLat (zdφ1 k x) (zdDual1 x b1) ↔
      ∀ m ∈ zdLat (zdφ1 k x) b1,
        Algebra.trace E F ((((x ^ (2 : ℤ) : Eˣ) : E) • z) * m) ∈ (zdφ1 k x).range := by
  rw [← zd_mem_lat_traceDual_iff]
  have hu : (((x ^ (2 : ℤ) : Eˣ) : E)) * ((x ^ (-2 : ℤ) : Eˣ) : E) = 1 := by
    rw [← Units.val_mul, ← _root_.zpow_add, show (2 : ℤ) + -2 = 0 by norm_num, zpow_zero, Units.val_one]
  have hu' : ((x ^ (-2 : ℤ) : Eˣ) : E) * (((x ^ (2 : ℤ) : Eˣ) : E)) = 1 := by
    rw [mul_comm, hu]
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨p, ?_⟩
    change _ = ((x ^ (2 : ℤ) : Eˣ) : E) • zdC (zdφ1 k x) (fun j => ((x ^ (-2 : ℤ) : Eˣ) : E) •
      b1.traceDual j) p
    rw [zdC_smul, smul_smul, hu, one_smul]
  · rintro ⟨p, hp⟩
    refine ⟨p, ?_⟩
    change zdC (zdφ1 k x) (fun j => ((x ^ (-2 : ℤ) : Eˣ) : E) • b1.traceDual j) p = z
    rw [zdC_smul, hp, smul_smul, hu', one_smul]

end ArithCoh.Deligne.FRR
