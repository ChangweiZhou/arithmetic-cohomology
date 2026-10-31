import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.RamificationInertia.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Algebraic.Integral

/-! # Degree sums over the places of `K'` above a place of `K` (FRR rows A05, X03, Z17)

Faltings, *Calculus on arithmetic surfaces*, pp. 391 and 405: a base change `O_K → O_{K'}`
multiplies intersection numbers and Euler characteristics by `[K' : K]`. The local input is
the pair of fundamental identities proved here:

* `card_embeddings_extending`: a complex embedding `ψ` of `K` has exactly `[K' : K]`
  extensions to `K'`.
* `sum_mult_comap_eq` (infinite places): `Σ_{w | v} mult w = [K' : K] · mult v`, with
  `mult = ε_v ∈ {1, 2}`. Mathlib has this only over `ℚ` (`sum_mult_eq`) or for Galois `K'/K`.
* `sum_ramificationIdx_mul_log_absNorm` (finite places):
  `Σ_{P | p} e_P · log N P = [K' : K] · log N p`.
* `finrank_fractionRing_ringOfIntegers`: `[Frac O_{K'} : Frac O_K] = [K' : K]`. This
  identifies FRR's `actualRRBaseChangeDegree` (rr/FaltingsRRBaseChange.lean) with
  `Module.finrank K K'`, which FRR records as not yet proved.
-/

open NumberField Module

namespace ArithCoh.Deligne.FRR

variable {K K' : Type*} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']

open scoped Classical in
/-- Embeddings of `K'` extending a fixed `ψ : K →+* ℂ` number `[K' : K]`. -/
theorem card_embeddings_extending (ψ : K →+* ℂ) :
    (Finset.univ.filter (fun φ : K' →+* ℂ => φ.comp (algebraMap K K') = ψ)).card =
      finrank K K' := by
  letI : Algebra K ℂ := ψ.toAlgebra
  rw [← AlgHom.card K K' ℂ]
  symm
  refine Finset.card_bij (fun (f : K' →ₐ[K] ℂ) _ => (f : K' →+* ℂ)) ?_ ?_ ?_
  · intro f _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    ext x
    exact f.commutes x
  · intro f _ g _ h
    exact AlgHom.coe_ringHom_injective h
  · intro φ hφ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ
    refine ⟨{ φ with commutes' := fun x => ?_ }, Finset.mem_univ _, ?_⟩
    · exact RingHom.congr_fun hφ x
    · rfl


open InfinitePlace in
open scoped Classical in
/-- `Σ_{w | v} mult w = [K' : K] · mult v`. -/
theorem sum_mult_comap_eq (v : InfinitePlace K) :
    ∑ w ∈ Finset.univ.filter (fun w : InfinitePlace K' => w.comap (algebraMap K K') = v),
      mult w = finrank K K' * mult v := by
  set S := Finset.univ.filter
    (fun φ : K' →+* ℂ => InfinitePlace.mk (φ.comp (algebraMap K K')) = v) with hS
  have h1 : S.card = ∑ w ∈ Finset.univ.filter
      (fun w : InfinitePlace K' => w.comap (algebraMap K K') = v), mult w := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun φ => InfinitePlace.mk φ)]
    · refine Finset.sum_congr rfl fun w hw => ?_
      rw [← card_filter_mk_eq w]
      congr 1
      ext φ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hS] at hw ⊢
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        rw [← comap_mk, h, hw]
    · intro φ hφ
      have hφ' : InfinitePlace.mk (φ.comp (algebraMap K K')) = v := by simpa [hS] using hφ
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      rw [comap_mk, hφ']
  have h2 : S.card = ∑ ψ ∈ Finset.univ.filter (fun ψ : K →+* ℂ => InfinitePlace.mk ψ = v),
      finrank K K' := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun φ => φ.comp (algebraMap K K'))]
    · refine Finset.sum_congr rfl fun ψ hψ => ?_
      rw [← card_embeddings_extending (K' := K') ψ]
      congr 1
      ext φ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hS] at hψ ⊢
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨h ▸ hψ, h⟩
    · intro φ hφ
      simpa [hS] using hφ
  rw [← h1, h2, Finset.sum_const, card_filter_mk_eq, smul_eq_mul, mul_comm]


open Ideal in
open scoped Classical in
/-- The finite-place weight identity `Σ_{P | p} e_P · log N P = [K' : K] · log N p`. -/
theorem sum_ramificationIdx_mul_log_absNorm (p : Ideal (𝓞 K)) [p.IsMaximal] (hp : p ≠ ⊥) :
    ∑ P ∈ primesOverFinset p (𝓞 K'),
        (ramificationIdx (algebraMap (𝓞 K) (𝓞 K')) p P : ℝ) * Real.log (absNorm P : ℝ) =
      (finrank K K' : ℝ) * Real.log (absNorm p : ℝ) := by
  have hsum := sum_ramification_inertia (𝓞 K') K K' (p := p) hp
  have hterm : ∀ P ∈ primesOverFinset p (𝓞 K'),
      (ramificationIdx (algebraMap (𝓞 K) (𝓞 K')) p P : ℝ) * Real.log (absNorm P : ℝ) =
        ((ramificationIdx (algebraMap (𝓞 K) (𝓞 K')) p P * p.inertiaDeg P : ℕ) : ℝ) *
          Real.log (absNorm p : ℝ) := by
    intro P hP
    have hP' : P ∈ primesOver p (𝓞 K') := (mem_primesOverFinset_iff hp _).mp hP
    haveI : P.LiesOver p := hP'.2
    rw [absNorm_eq_pow_inertiaDeg_of_liesOver P p inferInstance hp, Nat.cast_pow, Real.log_pow]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  exact_mod_cast congrArg (fun n : ℕ => (n : ℝ) * Real.log (absNorm p : ℝ)) hsum

attribute [local instance] FractionRing.liftAlgebra in
/-- `[Frac(O_{K'}) : Frac(O_K)] = [K' : K]`. -/
theorem finrank_fractionRing_ringOfIntegers :
    finrank (FractionRing (𝓞 K)) (FractionRing (𝓞 K')) = finrank K K' := by
  rw [Algebra.IsAlgebraic.finrank_of_isFractionRing (𝓞 K) (FractionRing (𝓞 K)) (𝓞 K') (FractionRing (𝓞 K')),
    Algebra.IsAlgebraic.finrank_of_isFractionRing (𝓞 K) K (𝓞 K') K']

end ArithCoh.Deligne.FRR
