import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finsupp.Order

/-!
# A02 at genus one: the algebraic core of `h⁰(O(K_{X_K})) = 1` (milestone A02G)

FRR's `faltingsTheorem7a_of_section` (rr/FaltingsDeligneA02C01Imports.lean on gifted-allen) needs a rational
`s` with `K + div s ≥ 0` at the horizontal primes. The consumer patch
`docs/consumer_patches/FaltingsA02GenusOneSection.lean` produces it from
`h⁰(O(K)) = h⁰(ω) = h⁰(ω_σ) = h¹(O_σ) = h¹(O_{X_K}) = g = 1`
(the third equality is A06's `arakelovAlgebraicSerreDualityRank_proof`). The pieces of that chain that do not
mention FRR's surface are proved here, over Mathlib only:

* `frrA02G_finrank_tower`: for `R → K → A` (`K`, `A` fields) and any `R`-module `M`,
  `finrank_A (A ⊗_R M) = finrank_K (K ⊗_R M)`. With `R = 𝓞_K`, `A = ℂ` (via `σ`) and `M = H^q(X, L)` this
  identifies FRR's `originalHRRank C L q` with `finrank_ℂ (ℂ ⊗_{𝓞_K} H^q(X, L))`, which FRR's
  `arithmeticPointH0/H1` identify with `finrank_ℂ H^q(X_σ, L_σ)`.
* `frrA02G_genus_eq_one`: `deg K = 2g − 2` and `deg K = 0` give `g = 1`.
* `frrA02G_horizontal_of_effective`: `D + div s ≥ 0` everywhere gives it at the horizontal primes.
-/

noncomputable section
open scoped TensorProduct

namespace ArithCoh.Deligne.FRR

/-- `finrank_A (A ⊗_R M) = finrank_K (K ⊗_R M)` for a tower `R → K → A` of a ring and two fields
(`A ⊗_K (K ⊗_R M) ≅ A ⊗_R M`, and `K ⊗_R M` is free over the field `K`). -/
theorem frrA02G_finrank_tower (R K A M : Type*) [CommRing R] [Field K] [Field A]
    [Algebra R K] [Algebra K A] [Algebra R A] [IsScalarTower R K A]
    [AddCommGroup M] [Module R M] :
    Module.finrank A (A ⊗[R] M) = Module.finrank K (K ⊗[R] M) :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange R K A A M).finrank_eq.symm.trans
    Module.finrank_baseChange

/-- Genus one from the canonical degree: `deg K = 2g − 2` and `deg K = 0` force `g = 1`. -/
theorem frrA02G_genus_eq_one (g : ℕ) (d : ℝ) (hd : d = 2 * (g : ℝ) - 2) (h0 : d = 0) : g = 1 := by
  have : (g : ℝ) = 1 := by linarith
  exact_mod_cast this

/-- An everywhere effective `D + div s` is effective at the primes satisfying any predicate `P`
(here: the horizontal primes). -/
theorem frrA02G_horizontal_of_effective {ι : Type*} (P : ι → Prop) (d e : ι →₀ ℤ)
    (h : 0 ≤ d + e) : ∀ q, P q → 0 ≤ d q + e q := fun q _ => by
  simpa only [Finsupp.coe_add, Pi.add_apply] using h q

end ArithCoh.Deligne.FRR
