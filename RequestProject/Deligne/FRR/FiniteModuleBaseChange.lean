import RequestProject.Deligne.FRR.PlaceDegreeSums
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.Quotient.Card
import Mathlib.RingTheory.Ideal.Norm.RelNorm

/-! # X03 for finite modules: `#(O_{K'} ⊗_{O_K} M) = #M^{[K' : K]}`

Faltings p. 405: `χ(M ⊗_R R') = [K' : K] · χ(M)`. This file proves the finite-module case, which
covers torsion `H¹` and the local lengths `log #(O_X/(I + J))`, by induction on `#M`. The
inputs are:
* flatness of `O_{K'}` over `O_K` (torsion-free over a Dedekind domain);
* `O_{K'} ⊗ O_K/J ≅ O_{K'}/J O_{K'}`;
* `N(J O_{K'}) = N(J)^{[K' : K]}`, with the degree identified by
  `finrank_fractionRing_ringOfIntegers`.

* `card_quotient_map_eq_pow`, `card_tensor_span_singleton`
* **`card_tensor_ringOfIntegers_eq_pow`**, `log_card_tensor_ringOfIntegers`
-/

open NumberField Module TensorProduct

namespace ArithCoh.Deligne.FRR

variable {K K' : Type*} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']

attribute [local instance] FractionRing.liftAlgebra in
/-- `#(O_{K'} / J O_{K'}) = #(O_K / J)^{[K' : K]}`. -/
theorem card_quotient_map_eq_pow (J : Ideal (𝓞 K)) :
    Nat.card (𝓞 K' ⧸ J.map (algebraMap (𝓞 K) (𝓞 K'))) =
      Nat.card (𝓞 K ⧸ J) ^ finrank K K' := by
  have h := Ideal.absNorm_algebraMap (R := 𝓞 K) (S := 𝓞 K') J
  rw [finrank_fractionRing_ringOfIntegers] at h
  simpa [Ideal.absNorm_apply, Submodule.cardQuot_apply] using h

/-- `#(O_{K'} ⊗ (O_K · m)) = #(O_K · m)^{[K' : K]}` for a cyclic submodule. -/
theorem card_tensor_span_singleton {M : Type*} [AddCommGroup M] [Module (𝓞 K) M] (m : M) :
    Nat.card (𝓞 K' ⊗[𝓞 K] (Submodule.span (𝓞 K) {m})) =
      Nat.card (Submodule.span (𝓞 K) {m}) ^ finrank K K' := by
  let e : (𝓞 K ⧸ Ideal.torsionOf (𝓞 K) M m) ≃ₗ[𝓞 K] Submodule.span (𝓞 K) {m} :=
    Ideal.quotTorsionOfEquivSpanSingleton (𝓞 K) M m
  let J : Ideal (𝓞 K) := Ideal.torsionOf (𝓞 K) M m
  let f : 𝓞 K' ⊗[𝓞 K] (𝓞 K ⧸ J) ≃ₗ[𝓞 K] 𝓞 K' ⊗[𝓞 K] (Submodule.span (𝓞 K) {m}) :=
    TensorProduct.congr (LinearEquiv.refl _ _) e
  let g : (𝓞 K' ⧸ J.map (algebraMap (𝓞 K) (𝓞 K'))) ≃ₐ[𝓞 K'] 𝓞 K' ⊗[𝓞 K] (𝓞 K ⧸ J) :=
    Algebra.TensorProduct.quotIdealMapEquivTensorQuot (𝓞 K') J
  rw [← Nat.card_congr f.toEquiv, ← Nat.card_congr g.toEquiv, ← Nat.card_congr e.toEquiv]
  exact card_quotient_map_eq_pow J


universe u in
/-- **X03, finite modules.** For a finite `O_K`-module `M`,
`#(O_{K'} ⊗_{O_K} M) = #M^{[K' : K]}`, so `log #` scales by `[K' : K]`. -/
theorem card_tensor_ringOfIntegers_eq_pow {M : Type u} [AddCommGroup M] [Module (𝓞 K) M]
    [Finite M] : Nat.card (𝓞 K' ⊗[𝓞 K] M) = Nat.card M ^ finrank K K' := by
  induction hn : Nat.card M using Nat.strong_induction_on generalizing M with
  | _ n ih =>
  rcases subsingleton_or_nontrivial M with hM | hM
  · have h1 : Nat.card M = 1 := by
      letI : Unique M := uniqueOfSubsingleton 0
      exact Nat.card_unique
    have h2 : Nat.card (𝓞 K' ⊗[𝓞 K] M) = 1 := by
      letI : Unique (𝓞 K' ⊗[𝓞 K] M) := uniqueOfSubsingleton 0
      exact Nat.card_unique
    rw [← hn, h1, h2, one_pow]
  · obtain ⟨m, hm⟩ := exists_ne (0 : M)
    let N : Submodule (𝓞 K) M := Submodule.span (𝓞 K) {m}
    have hcard : Nat.card M = Nat.card N * Nat.card (M ⧸ N) :=
      Submodule.card_eq_card_quotient_mul_card N
    have hNnt : Nontrivial N :=
      ⟨⟨⟨m, Submodule.mem_span_singleton_self m⟩, 0, fun h => hm (congrArg Subtype.val h)⟩⟩
    have hN1 : 1 < Nat.card N := Finite.one_lt_card_iff_nontrivial.mpr hNnt
    haveI : Finite (M ⧸ N) := Finite.of_surjective N.mkQ (Submodule.mkQ_surjective N)
    have hlt : Nat.card (M ⧸ N) < n := by
      rw [← hn, hcard]
      have hpos : 0 < Nat.card (M ⧸ N) := Nat.card_pos
      nlinarith
    have hQ := ih (Nat.card (M ⧸ N)) hlt (M := M ⧸ N) rfl
    let φ : 𝓞 K' ⊗[𝓞 K] N →ₗ[𝓞 K] 𝓞 K' ⊗[𝓞 K] M := TensorProduct.map LinearMap.id N.subtype
    have hφ : Function.Injective φ :=
      Module.Flat.lTensor_preserves_injective_linearMap N.subtype N.injective_subtype
    have hT : Nat.card (𝓞 K' ⊗[𝓞 K] M) =
        Nat.card (LinearMap.range φ) * Nat.card ((𝓞 K' ⊗[𝓞 K] M) ⧸ LinearMap.range φ) :=
      Submodule.card_eq_card_quotient_mul_card _
    have hR : Nat.card (LinearMap.range φ) = Nat.card (𝓞 K' ⊗[𝓞 K] N) :=
      (Nat.card_congr (LinearEquiv.ofInjective φ hφ).toEquiv).symm
    have hq : Nat.card ((𝓞 K' ⊗[𝓞 K] M) ⧸ LinearMap.range φ) =
        Nat.card (𝓞 K' ⊗[𝓞 K] (M ⧸ N)) :=
      (Nat.card_congr (TensorProduct.tensorQuotientEquiv (𝓞 K') N).toEquiv).symm
    rw [hT, hR, hq, hQ, card_tensor_span_singleton m, ← mul_pow, ← hcard, hn]


universe u in
/-- `log #(O_{K'} ⊗ M) = [K' : K] · log #M`: the finite parts of `χ` and of the local
intersection numbers `log #(O_X/(I + J))` scale by `[K' : K]` under flat base change. -/
theorem log_card_tensor_ringOfIntegers {M : Type u} [AddCommGroup M] [Module (𝓞 K) M]
    [Finite M] : Real.log (Nat.card (𝓞 K' ⊗[𝓞 K] M) : ℝ) =
      (finrank K K' : ℝ) * Real.log (Nat.card M : ℝ) := by
  rw [card_tensor_ringOfIntegers_eq_pow, Nat.cast_pow, Real.log_pow]

end ArithCoh.Deligne.FRR
