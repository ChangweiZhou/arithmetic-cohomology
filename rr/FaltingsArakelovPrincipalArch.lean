import FaltingsPrimeHorizontalSplit
import RequestProject.Faltings.Calculus.ArakelovPrincipalProductFormula
import Mathlib.FieldTheory.Fixed
import Mathlib.RingTheory.Norm.Basic

/-! # A02 (M5b), item (c), archimedean half: the embedding sums and the product formula

For a finite separable extension `L / K` of a number field and `σ : K →+* ℂ`, the components
`i` of `ℂ ⊗_{K,σ} L` (`primeHorizontalPointIndex K L`, the points of a horizontal prime with
generic field `L` over `σ`) give the embeddings `τ_i = primeHorizontalEmbedding K L i`:

* `primeHorizontalEmbedding_bijective`: `i ↦ τ_i` is a bijection onto `L →ₐ[K] ℂ`;
* `arakelovEmbedding_logSum_eq_norm`: `Σ_i log ‖τ_i x‖ = log ‖σ (N_{L/K} x)‖`;
* `arakelovArchimedean_logSum_eq_neg_finite`: for `y ∈ Kˣ`,
  `Σ_w ε_w log ‖σ_w y‖ = − log ∏_{v finite} ‖y‖_v` (product formula on `K`);
* `arakelovEmbedding_placeSum_eq_neg_finite`: hence
  `Σ_w ε_w Σ_{i over σ_w} log ‖τ_i x‖ = − log ∏_{v finite} ‖N_{L/K} x‖_v`.

With `x = f|_p` this is the archimedean side of `ArakelovPrincipalFiniteProduct`; what remains for
item (c) is (i) the value of `f` at the point `i` of `p_w` is `τ_i (f|_p)`, and (ii) the finite
half `Σ_q ord_q(f) (p,q)_fin = − log ∏_{v finite} ‖N(f|_p)‖_v`.

No private declaration of another module is named in this file.
-/
noncomputable section
set_option autoImplicit false
open NumberField
open scoped TensorProduct BigOperators

namespace ArithCoh.Faltings.RiemannRochConstruction

section Embeddings
variable (K L : Type) [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]

/-- `#(components of ℂ ⊗_K L) = [L : K]`. -/
theorem primeHorizontalPointIndex_card (σ : K →+* ℂ) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Fintype (primeHorizontalPointIndex K L) := Fintype.ofFinite _
    Fintype.card (primeHorizontalPointIndex K L) = Module.finrank K L := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Fintype (primeHorizontalPointIndex K L) := Fintype.ofFinite _
  rw [← Module.finrank_fintype_fun_eq_card ℂ,
    ← (primeHorizontalCoordinateSplit K L).toLinearEquiv.finrank_eq,
    Module.finrank_baseChange]

/-- The components of `ℂ ⊗_K L` are exactly the `K`-embeddings `L → ℂ`. -/
theorem primeHorizontalEmbedding_bijective (σ : K →+* ℂ) :
    letI : Algebra K ℂ := σ.toAlgebra
    Function.Bijective (primeHorizontalEmbedding K L) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Fintype (primeHorizontalPointIndex K L) := Fintype.ofFinite _
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨primeHorizontalEmbedding_injective K L, ?_⟩
  rw [primeHorizontalPointIndex_card K L σ, AlgHom.card]

/-- **`Σ_i log ‖τ_i x‖ = log ‖σ (N_{L/K} x)‖`.** -/
theorem arakelovEmbedding_logSum_eq_norm (σ : K →+* ℂ) (x : L) (hx : x ≠ 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Fintype (primeHorizontalPointIndex K L) := Fintype.ofFinite _
    ∑ i : primeHorizontalPointIndex K L, Real.log ‖primeHorizontalEmbedding K L i x‖ =
      Real.log ‖σ (Algebra.norm K x)‖ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Fintype (primeHorizontalPointIndex K L) := Fintype.ofFinite _
  have hb := primeHorizontalEmbedding_bijective K L σ
  rw [Function.Bijective.sum_comp hb (fun τ : L →ₐ[K] ℂ => Real.log ‖τ x‖)]
  have hN : σ (Algebra.norm K x) = ∏ τ : L →ₐ[K] ℂ, τ x :=
    Algebra.norm_eq_prod_embeddings K ℂ x
  rw [hN, norm_prod, Real.log_prod]
  intro τ _
  exact norm_ne_zero_iff.mpr ((map_ne_zero τ).mpr hx)

end Embeddings

section ProductFormula
variable {K : Type} [Field K] [NumberField K]

/-- **Product formula on `K`, logarithmic form**: `Σ_w ε_w log ‖σ_w y‖ = − log ∏_{v finite} ‖y‖_v`. -/
theorem arakelovArchimedean_logSum_eq_neg_finite {y : K} (hy : y ≠ 0) :
    ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log ‖w.embedding y‖ =
      -Real.log (ArithCoh.Faltings.Calculus.principalFiniteMass y) := by
  have h0 := ArithCoh.Faltings.Calculus.principalLogDegree_eq_zero (K := K) hy
  unfold ArithCoh.Faltings.Calculus.principalLogDegree
    ArithCoh.Faltings.Calculus.principalArchimedeanMass at h0
  rw [Real.log_prod] at h0
  · simp only [Real.log_pow] at h0
    have hw : ∀ w : InfinitePlace K, ‖w.embedding y‖ = w y := fun w => w.norm_embedding_eq y
    simp only [hw]
    linarith
  · intro w _
    exact pow_ne_zero _ ((map_ne_zero w).mpr hy)

/-- **The archimedean half of item (c).** For `x ∈ Lˣ`:
`Σ_w ε_w Σ_{i over σ_w} log ‖τ_i x‖ = − log ∏_{v finite} ‖N_{L/K} x‖_v`. -/
theorem arakelovEmbedding_placeSum_eq_neg_finite (L : Type) [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] (x : L) (hx : x ≠ 0) :
    ∑ w : InfinitePlace K, (w.mult : ℝ) *
        (letI : Algebra K ℂ := w.embedding.toAlgebra
        letI : Fintype (primeHorizontalPointIndex K L) := Fintype.ofFinite _
        ∑ i : primeHorizontalPointIndex K L, Real.log ‖primeHorizontalEmbedding K L i x‖) =
      -Real.log (ArithCoh.Faltings.Calculus.principalFiniteMass (Algebra.norm K x)) := by
  have hN : Algebra.norm K x ≠ 0 := (Algebra.norm_ne_zero_iff).mpr hx
  rw [← arakelovArchimedean_logSum_eq_neg_finite hN]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [arakelovEmbedding_logSum_eq_norm K L w.embedding x hx]

end ProductFormula

end ArithCoh.Faltings.RiemannRochConstruction
