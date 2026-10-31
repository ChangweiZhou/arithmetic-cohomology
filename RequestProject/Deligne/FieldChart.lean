import RequestProject.Deligne.P1Cover

/-!
# Chart coordinates on the overlap (curves over a field, part 1)

Abstract algebra for building a `P1Cover` from chart data. Fix a commutative ring `A₀₁` over a
field `k` and a unit `u₀ ∈ A₀₁ˣ` (the coordinate `x` on the overlap); `ψ : k[T^±] → A₀₁` is
`T ↦ u₀`. For a chart ring `A` with a basis `b` over `k[X]` and a restriction `σ : A → A₀₁`
compatible with `θ : k[X] → k[T^±]`, `chartMap` sends `v ∈ k[T^±]ⁿ` to `∑ ψ(vᵢ) σ(bᵢ)`.

* `chartMap_smul`: `chartMap` is `ψ`-semilinear;
* `chartMap_coords`: on the `θ`-image of the coordinates of `a ∈ A`, it is `σ a`;
* `chartMap_injective`, `chartMap_surjective`: it is bijective when `σ` is injective and
  `A₀₁ = A[1/θ(X)]` (`hloc`), given the clearing of denominators `hfill`;
* `fill_toLaurent`, `fill_invert`: `hfill` for `θ = (X ↦ T)` and `θ = (X ↦ T⁻¹)`.
-/

noncomputable section

open Polynomial LaurentPolynomial Module

universe u

namespace ArithCoh.Deligne

namespace FieldChart

variable {k : Type u} [Field k]

/-- Clearing denominators: every `v ∈ k[T^±]ⁿ` is `T^{-N}` times a polynomial vector. -/
lemma fill_toLaurent {n : ℕ} (v : Lam k n) :
    ∃ (N : ℕ) (w : Fin n → k[X]), (T 1 : k[T;T⁻¹]) ^ N • v = fun i => toLaurent (w i) := by
  choose m f hf using fun i => LaurentPolynomial.exists_T_pow (v i)
  refine ⟨∑ i, m i, fun i => X ^ (∑ j, m j - m i) * f i, funext fun i => ?_⟩
  have hle : m i ≤ ∑ j, m j := Finset.single_le_sum (fun j _ => Nat.zero_le (m j))
    (Finset.mem_univ i)
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_pow, Polynomial.toLaurent_X, hf]
  rw [T_pow, T_pow, mul_left_comm, ← T_add, mul_comm]
  congr 2
  push_cast [Nat.cast_sub hle]
  ring

/-- Clearing denominators in `y = x⁻¹`. -/
lemma fill_invert {n : ℕ} (v : Lam k n) :
    ∃ (N : ℕ) (w : Fin n → k[X]), (T (-1) : k[T;T⁻¹]) ^ N • v =
      fun i => invert (toLaurent (w i)) := by
  obtain ⟨N, w, h⟩ := fill_toLaurent (fun i => invert (v i))
  refine ⟨N, w, funext fun i => ?_⟩
  have hinv : ∀ f : k[T;T⁻¹], invert (invert f) = f := fun f => by
    simpa using (invert (R := k)).symm_apply_apply f
  have := congrArg (fun z => invert (z i)) h
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_pow, invert_T, hinv] at this ⊢
  exact this

variable {A01 : Type u} [CommRing A01] [Algebra k A01] (u0 : A01ˣ)

/-- `ψ : k[T^±] → A₀₁`, `T ↦ u₀`. -/
abbrev ψ : k[T;T⁻¹] →+* A01 := LaurentPolynomial.eval₂ (algebraMap k A01) u0

variable {A : Type u} [CommRing A] [Algebra k[X] A] (σ : A →+* A01) {n : ℕ}
  (b : Basis (Fin n) k[X] A)

/-- **The coordinates of the overlap from a chart basis**: `v ↦ ∑ ψ(vᵢ) σ(bᵢ)`. -/
def chartMap : Lam k n →ₗ[k] A01 where
  toFun v := ∑ i, ψ u0 (v i) * σ (b i)
  map_add' v w := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LaurentPolynomial.smul_eq_C_mul, map_mul, LaurentPolynomial.eval₂_C, Algebra.smul_def,
      mul_assoc]

lemma chartMap_apply (v : Lam k n) : chartMap u0 σ b v = ∑ i, ψ u0 (v i) * σ (b i) := rfl

lemma chartMap_smul (p : k[T;T⁻¹]) (v : Lam k n) :
    chartMap u0 σ b (p • v) = ψ u0 p * chartMap u0 σ b v := by
  simp only [chartMap_apply, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]

variable (θ : k[X] →+* k[T;T⁻¹]) (hθ : ∀ p, σ (algebraMap k[X] A p) = ψ u0 (θ p))
include hθ

lemma chartMap_coords (a : A) :
    chartMap u0 σ b (fun i => θ (b.equivFun a i)) = σ a := by
  conv_rhs => rw [← b.sum_equivFun a]
  simp only [chartMap_apply, map_sum, Algebra.smul_def, map_mul, hθ]

lemma chartMap_injective (hσ : Function.Injective σ) (hu : IsUnit (θ X))
    (hfill : ∀ v : Lam k n, ∃ (N : ℕ) (w : Fin n → k[X]), θ X ^ N • v = fun i => θ (w i)) :
    Function.Injective (chartMap u0 σ b) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨N, w, hw⟩ := hfill v
  have h1 : chartMap u0 σ b (θ X ^ N • v) = 0 := by rw [chartMap_smul, hv, mul_zero]
  have h2 := chartMap_coords u0 σ b θ hθ (b.equivFun.symm w)
  rw [LinearEquiv.apply_symm_apply, ← hw, h1] at h2
  have h3 : b.equivFun.symm w = 0 := hσ (by rw [← h2, map_zero])
  have h4 : w = 0 := by
    have := congrArg b.equivFun h3
    rwa [LinearEquiv.apply_symm_apply, map_zero] at this
  obtain ⟨t, ht⟩ := hu.pow N
  have h5 : (t : k[T;T⁻¹]) • v = 0 := by rw [ht, hw, h4]; funext i; simp
  calc v = ((t⁻¹ : (k[T;T⁻¹])ˣ) : k[T;T⁻¹]) • ((t : k[T;T⁻¹]) • v) := by
        rw [smul_smul, Units.inv_mul, one_smul]
    _ = 0 := by rw [h5, smul_zero]

lemma chartMap_surjective (hu : IsUnit (θ X))
    (hloc : ∀ z : A01, ∃ (N : ℕ) (a : A), ψ u0 (θ X) ^ N * z = σ a) :
    Function.Surjective (chartMap u0 σ b) := by
  intro z
  obtain ⟨N, a, ha⟩ := hloc z
  obtain ⟨t, ht⟩ := hu.pow N
  refine ⟨((t⁻¹ : (k[T;T⁻¹])ˣ) : k[T;T⁻¹]) • fun i => θ (b.equivFun a i), ?_⟩
  rw [chartMap_smul, chartMap_coords u0 σ b θ hθ, ← ha, ← mul_assoc, ← map_pow, ← ht,
    ← map_mul, Units.inv_mul, map_one, one_mul]

end FieldChart

end ArithCoh.Deligne
