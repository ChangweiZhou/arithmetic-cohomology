import RequestProject.Deligne.FRR.ZDualLatticeBasis

/-! # Lattice model of `O(D)` from its chart sections (worker wF1, Z15 `hdual`, input (R2))

* `zdφ01_inv` (`T ↦ x⁻¹` is `T ↦ x` after `invert`), `zd_laurent_split`;
* **`zd_mem_lat01_iff`**: `Σ k[x^±]wᵢ = ⋃ₙ x⁻ⁿ·Σ k[x]wᵢ`; **`zd_mem_lat01_iff_inv`**: `= ⋃ₙ xⁿ·Σ k[y]wᵢ`;
* `zd_hfrac_inv`: `E = k(x)` gives `E = k(x⁻¹)`;
* **`zd_lattice_model_exists`**: from finitely many generators of `I₀ ⊆ F` over `k[x]` and of `I₁` over
  `k[y]`, each spanning `F` over `E`, with the same localization over `U₀ ∩ U₁`, there are `E`-bases
  `b₀, b₁` and a gluing `g ∈ GL_r(k[x^±])` with `Σ k[x]b₀ = I₀`, `Σ k[y]b₁ = I₁` and `h¹(I) = h⁰(Iᵛ)`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Polynomial LaurentPolynomial Module Matrix
namespace ArithCoh.Deligne.FRR
universe u

variable {k E F : Type u} [Field k] [Field E] [Algebra k E] [Field F] [Algebra E F] [Algebra k F]
  [IsScalarTower k E F] {r : ℕ}

theorem zdφ01_inv (x : Eˣ) (u : k[T;T⁻¹]) : zdφ01 k x⁻¹ u = zdφ01 k x (invert u) := by
  induction u using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | C_mul_T n a =>
    rw [map_mul, map_mul, invert_C, invert_T, map_mul, zdφ01_T, zdφ01_T, _root_.inv_zpow']
    rw [show (C a : k[T;T⁻¹]) = algebraMap k k[T;T⁻¹] a from rfl, AlgHom.commutes, AlgHom.commutes]

/-- Every Laurent value is a polynomial value times `x⁻ⁿ`. -/
theorem zd_laurent_split (x : Eˣ) (u : k[T;T⁻¹]) :
    ∃ (n : ℕ) (p : k[X]), zdφ01 k x u * ((x ^ (n : ℤ) : Eˣ) : E) = zdφ0 k x p := by
  obtain ⟨n, p, hp⟩ := exists_T_pow u
  exact ⟨n, p, by rw [← zdφ01_T (k := k), ← map_mul, ← hp, zdφ01_toLaurent]⟩

/-- **`k[x^±]`-lattice = `⋃ₙ x⁻ⁿ·(k[x]-lattice)`**: `m ∈ Σ k[x^±]wᵢ ↔ ∃ N, xᴺ m ∈ Σ k[x]wᵢ`. -/
theorem zd_mem_lat01_iff (x : Eˣ) (w : Fin r → F) (m : F) :
    m ∈ zdLat (zdφ01 k x) w ↔ ∃ N : ℕ, ((x ^ (N : ℤ) : Eˣ) : E) • m ∈ zdLat (zdφ0 k x) w := by
  constructor
  · rintro ⟨u, rfl⟩
    choose n p hp using fun i => zd_laurent_split (k := k) x (u i)
    refine ⟨∑ i, n i, fun i => p i * X ^ (∑ j, n j - n i), ?_⟩
    rw [zdC_apply, zdC_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hle : n i ≤ ∑ j, n j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [smul_smul]
    congr 1
    rw [map_mul, ← hp i, map_pow, aeval_X]
    have e : ((x ^ ((∑ j, n j : ℕ) : ℤ) : Eˣ) : E) = ((x ^ (n i : ℤ) : Eˣ) : E) *
        (x : E) ^ (∑ j, n j - n i) := by
      rw [zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← pow_add,
        Nat.add_sub_cancel' hle]
    rw [e]; ring
  · rintro ⟨N, p, hp⟩
    refine ⟨fun i => T (-(N : ℤ)) * toLaurent (p i), ?_⟩
    rw [zdC_apply] at hp
    have hm : m = ((x ^ (-(N : ℤ)) : Eˣ) : E) • (((x ^ (N : ℤ) : Eˣ) : E) • m) := by
      rw [smul_smul, ← Units.val_mul, ← _root_.zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul]
    rw [zdC_apply, hm, ← hp, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, map_mul, zdφ01_T, zdφ01_toLaurent]

/-- **Chart `U₁`**: `m ∈ Σ k[x^±]wᵢ ↔ ∃ N, x⁻ᴺ m ∈ Σ k[y]wᵢ` (`y = x⁻¹`). -/
theorem zd_mem_lat01_iff_inv (x : Eˣ) (w : Fin r → F) (m : F) :
    m ∈ zdLat (zdφ01 k x) w ↔ ∃ N : ℕ, ((x⁻¹ ^ (N : ℤ) : Eˣ) : E) • m ∈ zdLat (zdφ1 k x) w := by
  have h : m ∈ zdLat (zdφ01 k x) w ↔ m ∈ zdLat (zdφ01 k x⁻¹) w := by
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨fun i => invert (u i), ?_⟩
      simp only [zdC_apply, zdφ01_inv]
      exact Finset.sum_congr rfl fun i _ => by rw [involutive_invert (u i)]
    · rintro ⟨u, rfl⟩
      exact ⟨fun i => invert (u i), by simp only [zdC_apply, zdφ01_inv]⟩
  rw [h, zd_mem_lat01_iff]

/-- `E = k(x)` implies `E = k(x⁻¹)` (in the `hfrac` form of `zd_exists_lattice_basis`). -/
theorem zd_hfrac_inv (x : Eˣ)
    (hfrac : ∀ e : E, ∃ p q : k[X], zdφ0 k x q ≠ 0 ∧ e * zdφ0 k x q = zdφ0 k x p) :
    ∀ e : E, ∃ p q : k[X], zdφ1 k x q ≠ 0 ∧ e * zdφ1 k x q = zdφ1 k x p := by
  intro e
  obtain ⟨p, q, hq, h⟩ := hfrac e
  obtain ⟨n, p', hp'⟩ := zd_laurent_split (k := k) x⁻¹ (invert (toLaurent p))
  obtain ⟨m, q', hq'⟩ := zd_laurent_split (k := k) x⁻¹ (invert (toLaurent q))
  rw [zdφ01_inv, show invert (invert (toLaurent p)) = toLaurent p from involutive_invert _,
    zdφ01_toLaurent] at hp'
  rw [zdφ01_inv, show invert (invert (toLaurent q)) = toLaurent q from involutive_invert _,
    zdφ01_toLaurent] at hq'
  -- `zdφ0 k x⁻¹ = zdφ1 k x` definitionally
  change zdφ0 k x p * _ = zdφ1 k x p' at hp'
  change zdφ0 k x q * _ = zdφ1 k x q' at hq'
  refine ⟨p' * X ^ m, q' * X ^ n, ?_, ?_⟩
  · rw [map_mul, ← hq', map_pow, aeval_X]
    exact mul_ne_zero (mul_ne_zero hq (Units.ne_zero _)) (pow_ne_zero _ (Units.ne_zero _))
  · rw [map_mul, map_mul, ← hp', ← hq', map_pow, map_pow, aeval_X, zpow_natCast, zpow_natCast,
      Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    linear_combination (((x⁻¹ : Eˣ) : E) ^ m * ((x⁻¹ : Eˣ) : E) ^ n) * h

variable [FiniteDimensional E F] [Algebra.IsSeparable E F] {x : Eˣ} (hx : Transcendental k (x : E))
  (hfrac : ∀ e : E, ∃ p q : k[X], zdφ0 k x q ≠ 0 ∧ e * zdφ0 k x q = zdφ0 k x p)

include hx hfrac in
/-- **Serre duality for `O(D)` from its chart sections** (input (R2) discharged): let
`I₀ = Σ k[x]a₀ᵢ`, `I₁ = Σ k[y]a₁ⱼ ⊆ F` be finitely generated, each spanning `F` over `E = k(x)`, with
the same localization `⋃ₙ x⁻ⁿI₀ = ⋃ₙ xⁿI₁` (the sections over `U₀ ∩ U₁`). Then they are lattices on
`E`-bases `b₀, b₁` glued by some `g ∈ GL_r(k[x^±])`, and `h¹(I) = h⁰(Iᵛ)`. -/
theorem zd_lattice_model_exists {n0 n1 : ℕ} (a0 : Fin n0 → F) (a1 : Fin n1 → F)
    (h0 : Submodule.span E (Set.range a0) = ⊤) (h1 : Submodule.span E (Set.range a1) = ⊤)
    (hglue : ∀ m : F, (∃ N : ℕ, ((x ^ (N : ℤ) : Eˣ) : E) • m ∈ zdLat (zdφ0 k x) a0) ↔
      (∃ N : ℕ, ((x⁻¹ ^ (N : ℤ) : Eˣ) : E) • m ∈ zdLat (zdφ1 k x) a1)) :
    ∃ (b0 b1 : Basis (Fin (finrank E F)) E F) (g g' : Matrix (Fin (finrank E F)) (Fin (finrank E F))
      k[T;T⁻¹]) (hgg : g * g' = 1) (hg'g : g' * g = 1)
      (hg : ∀ j, b1 j = ∑ i, zdφ01 k x (g i j) • b0 i),
      zdLat (zdφ0 k x) b0 = zdLat (zdφ0 k x) a0 ∧ zdLat (zdφ1 k x) b1 = zdLat (zdφ1 k x) a1 ∧
      finrank k (zdLat (zdφ01 k x) b0 ⧸ LinearMap.range (zdLatCech x hg)) =
        finrank k (LinearMap.ker (zdLatCech x (zd_dual_transition hgg hg))) := by
  obtain ⟨b0, hb0⟩ := zd_exists_lattice_basis (zdφ0 k x) (zdφ0_injective hx) hfrac a0 h0
  obtain ⟨b1, hb1⟩ := zd_exists_lattice_basis (zdφ1 k x) (zdφ1_injective hx)
    (zd_hfrac_inv x hfrac) a1 h1
  have hov : zdLat (zdφ01 k x) b0 = zdLat (zdφ01 k x) b1 := by
    ext m
    rw [zd_mem_lat01_iff, zd_mem_lat01_iff_inv, hb0, hb1]
    exact hglue m
  obtain ⟨g, g', hgg, hg'g, hg⟩ := zd_exists_glue hx hov
  exact ⟨b0, b1, g, g', hgg, hg'g, hg, hb0, hb1, zd_lattice_h1_eq_h0_dual hx hgg hg'g hg⟩

end ArithCoh.Deligne.FRR
