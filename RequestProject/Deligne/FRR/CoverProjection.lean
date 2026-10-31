import RequestProject.Deligne.FRR.ArakelovDivisorPushforward

/-! # Z17: the projection formula for a covering, on horizontal divisors

Faltings p. 423 (Theorem 9). Let `φ : X' → X` be a covering, `L' = φ^* L`, `E'` an irreducible
horizontal divisor of `X'` with image `E = φ(E')`, and `μ = [E' : E] = [k(E') : k(E)]`. On the
normalizations `Spec O_{k(E')} → Spec O_{k(E)}`:
* the restriction of `L'` to `E'` is the pullback of the restriction of `L` to `E`;
* `(L, E)` is the Arakelov degree of `L|_E` (A05, p. 389).

The projection formula then reads `(L', E') = μ · (L, E)`, and on the curve
`φ_*(L'|_{E'}) = μ · (L|_E)`. Theorem 9(b) consumes this as `hProjection` in
`theorem9b_fixedResidueDegree_of_divisor_lifts` and `arithmeticDivisorExceptionalSeries_le_cover`
(FC/DivisorZetaCoverPushforward.lean, FRR branch).

* `cover_restriction_degree`: one horizontal divisor.
* `cover_restriction_pushforward`: `π_*(π^* R) = μ • R`.
* **`cover_hProjection`**: FRR's `hProjection` premise, for a family of lifts.
-/

open NumberField Module

namespace ArithCoh.Deligne.FRR

/-- `(φ^*L, E') = [k(E') : k(E)] · (L, E)` for one horizontal divisor. Here `R` is `L|_E` and
`R'` is `L'|_{E'}`, as Arakelov divisors on the normalizations. -/
theorem cover_restriction_degree (kE kE' : Type*) [Field kE] [NumberField kE] [Field kE']
    [NumberField kE'] [Algebra kE kE'] (R : ArakelovDivisor kE) (R' : ArakelovDivisor kE')
    (hR' : R' = arakelovPullback kE kE' R) :
    arakelovDegree kE' R' = (finrank kE kE' : ℝ) * arakelovDegree kE R := by
  rw [hR', arakelovDegree_pullback]

/-- `φ_*(L'|_{E'}) = [k(E') : k(E)] · L|_E`, at the level of Arakelov divisors on `E`. -/
theorem cover_restriction_pushforward (kE kE' : Type*) [Field kE] [NumberField kE] [Field kE']
    [NumberField kE'] [Algebra kE kE'] (R : ArakelovDivisor kE) (R' : ArakelovDivisor kE')
    (hR' : R' = arakelovPullback kE kE' R) :
    arakelovPushforward kE kE' R' = (finrank kE kE' : ℤ) • R := by
  rw [hR', arakelovPushforward_pullback]

/-- **Z17, the projection formula in FRR's `hProjection` shape.**
Suppose:
* every base divisor `E` has a residue number field `kE E` and a restriction
  `restr E = L|_E`, with `baseHeight E = (L, E) = deg (restr E)`;
* every cover divisor `E'` has `kE' E'` and `restr' E' = L'|_{E'}`, with
  `coverHeight E' = deg (restr' E')`;
* the chosen lift of each exceptional `E` restricts `L'` to the pullback of `L|_E`, with
  residue degree `μ`.

Then `coverHeight (lift E) = μ · baseHeight E` for every exceptional `E`. -/
theorem cover_hProjection {BaseDiv CoverDiv : Type*} (exceptional : BaseDiv → Prop)
    (baseHeight : BaseDiv → ℝ) (coverHeight : CoverDiv → ℝ)
    (lift : {E : BaseDiv // exceptional E} → CoverDiv) (μ : ℕ)
    (kE : BaseDiv → Type*) [∀ E, Field (kE E)] [∀ E, NumberField (kE E)]
    (kE' : CoverDiv → Type*) [∀ E', Field (kE' E')] [∀ E', NumberField (kE' E')]
    [∀ E : {E : BaseDiv // exceptional E}, Algebra (kE E.1) (kE' (lift E))]
    (restr : ∀ E, ArakelovDivisor (kE E)) (restr' : ∀ E', ArakelovDivisor (kE' E'))
    (hbase : ∀ E, baseHeight E = arakelovDegree (kE E) (restr E))
    (hcover : ∀ E', coverHeight E' = arakelovDegree (kE' E') (restr' E'))
    (hpull : ∀ E : {E : BaseDiv // exceptional E},
      restr' (lift E) = arakelovPullback (kE E.1) (kE' (lift E)) (restr E.1))
    (hμ : ∀ E : {E : BaseDiv // exceptional E}, finrank (kE E.1) (kE' (lift E)) = μ) :
    ∀ E : {E : BaseDiv // exceptional E}, coverHeight (lift E) = (μ : ℝ) * baseHeight E.val := by
  intro E
  rw [hcover, hbase, cover_restriction_degree (kE E.1) (kE' (lift E)) (restr E.1)
    (restr' (lift E)) (hpull E), hμ E]

end ArithCoh.Deligne.FRR
