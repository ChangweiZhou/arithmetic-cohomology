import RequestProject.Deligne.FRR.LocalLengthCard
import RequestProject.Deligne.FRR.FiniteModuleBaseChange

/-! # Base change of local intersection sums (FRR row A05, finite part)

Let `R` be a chart ring of `X` and `R'` a chart ring of `X' = X ×_{O_K} O_{K'}`. Let `N` be a finite
`O_K`-module of finite `R`-length, for example `N = R/(I + J)`, and let `N'` be its base change, for
example `R'/(I + J)R' ≅ O_{K'} ⊗ R/(I + J)`. Then the local intersection sums satisfy

  `Σ_{m' ∈ s'} ℓ_{R'_{m'}}(N'_{m'}) log #(R'/m') = [K' : K] · Σ_{m ∈ s} ℓ_{R_m}(N_m) log #(R/m)`.

* **`sum_localLength_baseChange`**: the identity above, for any `N'` in bijection with
  `O_{K'} ⊗_{O_K} N`. It follows from `log_card_eq_sum_localLength` on both sides and
  `card_tensor_ringOfIntegers_eq_pow`.
-/

open NumberField Module TensorProduct

namespace ArithCoh.Deligne.FRR

variable {K K' : Type*} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']

universe u v in
/-- **The finite part of `(·,·)` scales by `[K' : K]`.** -/
theorem sum_localLength_baseChange {R : Type*} [CommRing R] {R' : Type*} [CommRing R']
    (N : Type u) [AddCommGroup N] [Module R N] [Module (𝓞 K) N] [Finite N]
    (hN : IsFiniteLength R N) (s : Finset (MaximalSpectrum R))
    (hs : ∀ m ∉ s, localLength m.asIdeal N = 0)
    (N' : Type v) [AddCommGroup N'] [Module R' N'] [Finite N'] (hN' : IsFiniteLength R' N')
    (s' : Finset (MaximalSpectrum R')) (hs' : ∀ m ∉ s', localLength m.asIdeal N' = 0)
    (e : N' ≃ 𝓞 K' ⊗[𝓞 K] N) :
    ∑ m ∈ s', ((localLength m.asIdeal N').toNat : ℝ) * Real.log (Nat.card (R' ⧸ m.asIdeal) : ℝ) =
      (finrank K K' : ℝ) * ∑ m ∈ s,
        ((localLength m.asIdeal N).toNat : ℝ) * Real.log (Nat.card (R ⧸ m.asIdeal) : ℝ) := by
  rw [← log_card_eq_sum_localLength s' N' hN' hs', ← log_card_eq_sum_localLength s N hN hs,
    Nat.card_congr e, log_card_tensor_ringOfIntegers]

end ArithCoh.Deligne.FRR
