import RequestProject.Deligne.SerreRank
import RequestProject.Deligne.P1Bundle
import Mathlib.RingTheory.Algebraic.Basic

/-! # Lattice bundles on a curve finite over `ℙ¹_k` (worker wF1, Z15 `hdual`)

`k ⊆ E ⊆ F` fields, `x ∈ Eˣ` transcendental over `k` (`E ⊇ k(x)`, `F` the function field).
* `zdφ0 = aeval x : k[X] → E`, `zdφ1 = aeval x⁻¹`, `zdφ01 : k[T^±] → E` (`T ↦ x`); `zdφ01_toLaurent`,
  `zdφ01_invert`; all three are injective (`zdφ0_injective`, `zdφ1_injective`, `zdφ01_injective`).
* `zdC φ a`, `zdLat φ a = Σ S·aᵢ ⊆ F` (`S = k[x], k[y], k[x^±]`), `zdLatEquiv : S^r ≃ₗ[k] zdLat φ a`
  for `a` linearly independent over `E`.
* `zdLatCech x hg`: the Čech complex `Σ k[x]aᵢ × Σ k[y]a'ⱼ → Σ k[x^±]aᵢ`, `(m₀, m₁) ↦ m₁ − m₀`
  (restrictions are inclusions in `F`), for a gluing `a'ⱼ = Σᵢ gᵢⱼ(x) aᵢ`.
* **`zd_lat_isQIso`**: it is D4d-1's coordinate complex `cech2 iA (rB g)`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Polynomial LaurentPolynomial Module Matrix
namespace ArithCoh.Deligne.FRR
universe u

section Base
variable (k : Type u) {E : Type u} [Field k] [Field E] [Algebra k E] (x : Eˣ)

/-- `k[x] ⊆ E`: `X ↦ x`. -/
abbrev zdφ0 : k[X] →ₐ[k] E := aeval (x : E)
/-- `k[y] ⊆ E`, `y = x⁻¹`: `X ↦ x⁻¹`. -/
abbrev zdφ1 : k[X] →ₐ[k] E := aeval ((x⁻¹ : Eˣ) : E)

/-- `k[x^±] ⊆ E`: `T ↦ x`. -/
def zdφ01 : k[T;T⁻¹] →ₐ[k] E :=
  { LaurentPolynomial.eval₂ (algebraMap k E) x with
    commutes' := fun c => by
      change LaurentPolynomial.eval₂ (algebraMap k E) x (C c) = _
      exact LaurentPolynomial.eval₂_C _ _ _ }

theorem zdφ01_toLaurent (p : k[X]) : zdφ01 k x (toLaurent p) = zdφ0 k x p := by
  change LaurentPolynomial.eval₂ (algebraMap k E) x (toLaurent p) = _
  rw [LaurentPolynomial.eval₂_toLaurent, aeval_def]

theorem zdφ01_invert (p : k[X]) : zdφ01 k x (invert (toLaurent p)) = zdφ1 k x p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, map_add]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, Polynomial.toLaurent_C,
      Polynomial.toLaurent_X, map_mul, map_pow, invert_C, invert_T, map_mul, map_pow, aeval_C,
      aeval_X]
    change LaurentPolynomial.eval₂ (algebraMap k E) x (C c) *
      LaurentPolynomial.eval₂ (algebraMap k E) x (T (-1)) ^ n = _
    rw [LaurentPolynomial.eval₂_C, show (-1 : ℤ) = -((1 : ℕ) : ℤ) by norm_num,
      LaurentPolynomial.eval₂_T_neg_n, pow_one]

variable {k x} (hx : Transcendental k (x : E))
include hx

theorem zdφ0_injective : Function.Injective (zdφ0 k x) :=
  transcendental_iff_injective.mp hx

theorem zdφ01_injective : Function.Injective (zdφ01 k x) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  obtain ⟨n, p, hp⟩ := exists_T_pow u
  have h0 : zdφ0 k x p = 0 := by rw [← zdφ01_toLaurent, hp, map_mul, hu, zero_mul]
  rw [zdφ0_injective hx (h0.trans (map_zero _).symm), map_zero] at hp
  exact ((isUnit_T (n : ℤ)).mul_left_eq_zero).mp hp.symm

theorem zdφ1_injective : Function.Injective (zdφ1 k x) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  rw [← zdφ01_invert, ← map_zero (zdφ01 k x)] at hp
  have := zdφ01_injective hx hp
  rw [← map_zero (invert (R := k)), invert.injective.eq_iff] at this
  exact Polynomial.toLaurent_injective (this.trans (map_zero _).symm)

end Base

section Lattice
variable {k E F : Type u} [Field k] [Field E] [Algebra k E] [Field F] [Algebra E F] [Algebra k F]
  [IsScalarTower k E F] {r : ℕ}

/-- `p ↦ Σᵢ φ(pᵢ)·aᵢ`: the coordinates of the `S`-lattice spanned by `a` (`S = k[x], k[y], k[x^±]`). -/
def zdC {S : Type u} [CommRing S] [Algebra k S] (φ : S →ₐ[k] E) (a : Fin r → F) :
    (Fin r → S) →ₗ[k] F where
  toFun p := ∑ i, φ (p i) • a i
  map_add' p q := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c p := by simp [Finset.smul_sum, smul_assoc]

theorem zdC_apply {S : Type u} [CommRing S] [Algebra k S] (φ : S →ₐ[k] E) (a : Fin r → F)
    (p : Fin r → S) : zdC φ a p = ∑ i, φ (p i) • a i := rfl

theorem zdC_injective {S : Type u} [CommRing S] [Algebra k S] {φ : S →ₐ[k] E} {a : Fin r → F}
    (hφ : Function.Injective φ) (ha : LinearIndependent E a) : Function.Injective (zdC φ a) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  funext i
  exact hφ ((Fintype.linearIndependent_iff.mp ha (fun i => φ (p i)) hp i).trans (map_zero φ).symm)

/-- The `S`-lattice `Σ S·aᵢ ⊆ F`, as a `k`-subspace. -/
abbrev zdLat {S : Type u} [CommRing S] [Algebra k S] (φ : S →ₐ[k] E) (a : Fin r → F) :
    Submodule k F := LinearMap.range (zdC φ a)

/-- Coordinates of a lattice with a free basis: `S^r ≃ Σ S·aᵢ`. -/
def zdLatEquiv {S : Type u} [CommRing S] [Algebra k S] {φ : S →ₐ[k] E} {a : Fin r → F}
    (hφ : Function.Injective φ) (ha : LinearIndependent E a) : (Fin r → S) ≃ₗ[k] zdLat φ a :=
  LinearEquiv.ofInjective _ (zdC_injective hφ ha)

variable (x : Eˣ) {g : Matrix (Fin r) (Fin r) k[T;T⁻¹]} {a a' : Fin r → F}

theorem zdC0_eq (p : Fin r → k[X]) : zdC (zdφ0 k x) a p = zdC (zdφ01 k x) a (iA k r p) := by
  simp only [zdC_apply, iA_apply, zdφ01_toLaurent]

theorem zdC1_eq (hg : ∀ j, a' j = ∑ i, zdφ01 k x (g i j) • a i) (q : Fin r → k[X]) :
    zdC (zdφ1 k x) a' q = zdC (zdφ01 k x) a (rB g q) := by
  simp only [zdC_apply, rB_apply, mulVec, dotProduct, iI_apply, hg, Finset.smul_sum, map_sum,
    map_mul, zdφ01_invert, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

theorem zdLat0_le : zdLat (zdφ0 k x) a ≤ zdLat (zdφ01 k x) a := by
  rintro _ ⟨p, rfl⟩; exact ⟨iA k r p, (zdC0_eq x p).symm⟩

theorem zdLat1_le (hg : ∀ j, a' j = ∑ i, zdφ01 k x (g i j) • a i) :
    zdLat (zdφ1 k x) a' ≤ zdLat (zdφ01 k x) a := by
  rintro _ ⟨q, rfl⟩; exact ⟨rB g q, (zdC1_eq x hg q).symm⟩

/-- **The two-chart Čech complex of the lattice bundle** `(Σ k[x]aᵢ, Σ k[y]a'ⱼ) → Σ k[x^±]aᵢ`,
`(m₀, m₁) ↦ m₁ − m₀` (restrictions are inclusions in `F`). -/
abbrev zdLatCech (hg : ∀ j, a' j = ∑ i, zdφ01 k x (g i j) • a i) :
    (zdLat (zdφ0 k x) a × zdLat (zdφ1 k x) a') →ₗ[k] zdLat (zdφ01 k x) a :=
  cech2 (Submodule.inclusion (zdLat0_le x)) (Submodule.inclusion (zdLat1_le x hg))

variable {x} (hx : Transcendental k (x : E)) (ha : LinearIndependent E a)
  (ha' : LinearIndependent E a') (hg : ∀ j, a' j = ∑ i, zdφ01 k x (g i j) • a i)

include hx ha ha' in
/-- The lattice Čech complex is D4d-1's coordinate complex `cech2 iA (rB g)`. -/
theorem zd_lat_isQIso :
    IsQIso (cech2 (iA k r) (rB g)) (zdLatCech x hg)
      (((zdLatEquiv (zdφ0_injective hx) ha).prodCongr (zdLatEquiv (zdφ1_injective hx) ha')).toLinearMap)
      (zdLatEquiv (zdφ01_injective hx) ha).toLinearMap :=
  isQIso_of_iso _ _ (LinearMap.ext fun pq => Subtype.ext (by
    obtain ⟨p, q⟩ := pq
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, cech2_apply, map_sub,
      LinearEquiv.prodCongr_apply, Submodule.coe_sub, Submodule.coe_inclusion, zdLatEquiv,
      LinearEquiv.ofInjective_apply]
    rw [zdC0_eq x p, zdC1_eq x hg q]))

end Lattice

end ArithCoh.Deligne.FRR
