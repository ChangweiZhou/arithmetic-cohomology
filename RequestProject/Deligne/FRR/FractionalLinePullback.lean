import RequestProject.Deligne.FRR.ArakelovDivisorPullback
import Mathlib.RingTheory.FractionalIdeal.Extended
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Norm.RelNorm

/-! # Base change of metrized fractional lines (FRR rows A05, X03, Z17)

FRR's restriction of a line bundle to a horizontal divisor is a `MetrizedFractionalLine`
(FC/ArakelovFractionalLineDegree.lean, FRR branch): a nonzero fractional ideal `I` of `O_F` with log
scales `h`, of degree `−log N(I) − Σ_v mult v · h v`. Its pullback to `O_{F'}` is
`(I O_{F'}, h ∘ comap)`.

* `absNorm_map_ringOfIntegers`, **`absNorm_extendedHomₐ`**: `N(I O_{K'}) = N(I)^{[K' : K]}`, for
  integral and fractional ideals.
* **`fractionalLine_pullback_degree`**: the pulled-back line has `[K' : K]` times the degree.
* **`cover_hProjection_fractional`**: FRR's Theorem 9(b) premise `hProjection`, with `hbase`,
  `hcover` given by FRR's `arakelovDegree` formula verbatim (they close by `rfl`).
-/

open NumberField Module
open scoped nonZeroDivisors

namespace ArithCoh.Deligne.FRR

variable {K K' : Type*} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']

attribute [local instance] FractionRing.liftAlgebra in
/-- `N(J O_{K'}) = N(J)^{[K' : K]}` for an integral ideal. -/
theorem absNorm_map_ringOfIntegers (J : Ideal (𝓞 K)) :
    Ideal.absNorm (J.map (algebraMap (𝓞 K) (𝓞 K'))) = Ideal.absNorm J ^ finrank K K' := by
  rw [Ideal.absNorm_algebraMap, finrank_fractionRing_ringOfIntegers]

/-- `N(I O_{K'}) = N(I)^{[K' : K]}` for a fractional ideal. -/
theorem absNorm_extendedHomₐ (I : FractionalIdeal (𝓞 K)⁰ K) :
    FractionalIdeal.absNorm (FractionalIdeal.extendedHomₐ K' (𝓞 K') I) =
      FractionalIdeal.absNorm I ^ finrank K K' := by
  set d : 𝓞 K := (I.den : 𝓞 K) with hd
  have hd0 : d ≠ 0 := nonZeroDivisors.coe_ne_zero I.den
  have hrel : ((Ideal.span {d} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) * I = I.num := by
    rw [FractionalIdeal.coeIdeal_span_singleton]
    exact FractionalIdeal.den_mul_self_eq_num' (𝓞 K)⁰ K I
  have hrel' := congrArg (FractionalIdeal.extendedHomₐ K' (𝓞 K')) hrel
  rw [map_mul, FractionalIdeal.extendedHomₐ_coeIdeal_eq_map,
    FractionalIdeal.extendedHomₐ_coeIdeal_eq_map] at hrel'
  have hN := congrArg FractionalIdeal.absNorm hrel'
  have hN0 := congrArg FractionalIdeal.absNorm hrel
  rw [map_mul, FractionalIdeal.coeIdeal_absNorm, FractionalIdeal.coeIdeal_absNorm,
    absNorm_map_ringOfIntegers, absNorm_map_ringOfIntegers] at hN
  rw [map_mul, FractionalIdeal.coeIdeal_absNorm, FractionalIdeal.coeIdeal_absNorm] at hN0
  have hspan : (Ideal.absNorm (Ideal.span {d}) : ℚ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact hd0
  have hpow : ((Ideal.absNorm (Ideal.span {d}) ^ finrank K K' : ℕ) : ℚ) ≠ 0 := by
    rw [Nat.cast_pow]; exact pow_ne_zero _ hspan
  have h1 : FractionalIdeal.absNorm I = (Ideal.absNorm I.num : ℚ) / Ideal.absNorm (Ideal.span {d}) :=
    by rw [← hN0]; field_simp
  have h2 : FractionalIdeal.absNorm (FractionalIdeal.extendedHomₐ K' (𝓞 K') I) =
      ((Ideal.absNorm I.num ^ finrank K K' : ℕ) : ℚ) /
        ((Ideal.absNorm (Ideal.span {d}) ^ finrank K K' : ℕ) : ℚ) := by
    rw [← hN]; field_simp
  rw [h2, h1, div_pow]
  push_cast
  rfl


/-- `Σ_{w'} mult w' · h(w'|_K) = [K' : K] · Σ_v mult v · h v`. -/
theorem sum_mult_comap_mul (h : InfinitePlace K → ℝ) :
    ∑ w : InfinitePlace K', (w.mult : ℝ) * h (w.comap (algebraMap K K')) =
      (finrank K K' : ℝ) * ∑ v : InfinitePlace K, (v.mult : ℝ) * h v :=
  arakelovInfiniteDegree_pullback K K' h

/-- **Base change of a metrized fractional line.** For a lattice `I` with log scales `h`, the
pullback `(I O_{K'}, h ∘ comap)` has degree `[K' : K]` times the degree of `(I, h)`. Degrees use
FRR's `MetrizedFractionalLine.arakelovDegree` formula `−log N(I) − Σ_v mult v · h v`. -/
theorem fractionalLine_pullback_degree (I : FractionalIdeal (𝓞 K)⁰ K) (hI : I ≠ 0)
    (h : InfinitePlace K → ℝ) :
    -Real.log ((FractionalIdeal.absNorm (FractionalIdeal.extendedHomₐ K' (𝓞 K') I) : ℚ) : ℝ) -
        ∑ w : InfinitePlace K', (w.mult : ℝ) * h (w.comap (algebraMap K K')) =
      (finrank K K' : ℝ) * (-Real.log ((FractionalIdeal.absNorm I : ℚ) : ℝ) -
        ∑ v : InfinitePlace K, (v.mult : ℝ) * h v) := by
  have hN : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≠ 0 := by
    exact_mod_cast (FractionalIdeal.absNorm_eq_zero_iff).not.mpr hI
  rw [absNorm_extendedHomₐ, Rat.cast_pow, Real.log_pow, sum_mult_comap_mul]
  ring

/-- **Z17 `hProjection`, for FRR's metrized fractional lines.** Restrictions are given by
lattices `latt E` and log scales `scale E`; heights are their degrees, and each chosen lift
carries the pulled-back line. Then `coverHeight (lift E) = μ · baseHeight E`. -/
theorem cover_hProjection_fractional {BaseDiv CoverDiv : Type*} (exceptional : BaseDiv → Prop)
    (baseHeight : BaseDiv → ℝ) (coverHeight : CoverDiv → ℝ)
    (lift : {E : BaseDiv // exceptional E} → CoverDiv) (μ : ℕ)
    (kE : BaseDiv → Type*) [∀ E, Field (kE E)] [∀ E, NumberField (kE E)]
    (kE' : CoverDiv → Type*) [∀ E', Field (kE' E')] [∀ E', NumberField (kE' E')]
    [∀ E : {E : BaseDiv // exceptional E}, Algebra (kE E.1) (kE' (lift E))]
    (latt : ∀ E, FractionalIdeal (𝓞 (kE E))⁰ (kE E)) (hlatt : ∀ E, latt E ≠ 0)
    (scale : ∀ E, InfinitePlace (kE E) → ℝ)
    (latt' : ∀ E', FractionalIdeal (𝓞 (kE' E'))⁰ (kE' E')) (scale' : ∀ E', InfinitePlace (kE' E') → ℝ)
    (hbase : ∀ E, baseHeight E = -Real.log ((FractionalIdeal.absNorm (latt E) : ℚ) : ℝ) -
      ∑ v : InfinitePlace (kE E), (v.mult : ℝ) * scale E v)
    (hcover : ∀ E', coverHeight E' = -Real.log ((FractionalIdeal.absNorm (latt' E') : ℚ) : ℝ) -
      ∑ v : InfinitePlace (kE' E'), (v.mult : ℝ) * scale' E' v)
    (hpullL : ∀ E : {E : BaseDiv // exceptional E},
      latt' (lift E) = FractionalIdeal.extendedHomₐ (kE' (lift E)) (𝓞 (kE' (lift E))) (latt E.1))
    (hpullS : ∀ E : {E : BaseDiv // exceptional E}, ∀ w : InfinitePlace (kE' (lift E)),
      scale' (lift E) w = scale E.1 (w.comap (algebraMap (kE E.1) (kE' (lift E)))))
    (hμ : ∀ E : {E : BaseDiv // exceptional E}, finrank (kE E.1) (kE' (lift E)) = μ) :
    ∀ E : {E : BaseDiv // exceptional E}, coverHeight (lift E) = (μ : ℝ) * baseHeight E.val := by
  intro E
  rw [hcover, hbase, hpullL E, Finset.sum_congr rfl (fun w _ => by rw [hpullS E w]),
    fractionalLine_pullback_degree (latt E.1) (hlatt E.1) (scale E.1), hμ E]

end ArithCoh.Deligne.FRR
