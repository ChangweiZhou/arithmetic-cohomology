import FaltingsZetaFixedClassSubvariety
import FaltingsMetrizedLinePullback
import RequestProject.Deligne.FRR.ZetaFiniteProjection
import RequestProject.Deligne.FRR.FractionalLinePullback
import RequestProject.Deligne.FRR.CoverProjection
import RequestProject.Deligne.FRR.LocalLengthStalk
import RequestProject.Deligne.FRR.LocalLengthBaseChange
import RequestProject.Deligne.FRR.E09Minimal
import RequestProject.Faltings.Calculus.DivisorZetaCoverPushforward

/-! # Closures from the Deligne FRR3 / Z08 / E09T imports (`codex/mumford-branch`)

Producers (copied byte-identically):
* 98e14382e (Z08): `RequestProject/Deligne/FRR/{AffineRootIntegral,LinearNoether,IntegralKrullDim,
  CharacterCount,ZetaFiniteProjection}.lean`.
* 9c742b086 (FRR3B): `RequestProject/Deligne/FRR/{LocalLengthCard,LocalLengthStalk,
  LocalLengthBaseChange,FractionalLinePullback}.lean`; adapter `rr/FaltingsMetrizedLinePullback.lean`.
* 5e9a5b337 (FRR3A): `RequestProject/Deligne/FRR/CoverProjection.lean` (already in tree).
* ac3394e51 (E09T): `RequestProject/Deligne/FRR/{E09Tate,E09Minimal}.lean` (no FRR Prop closes yet).

Closed here:
* Z08 `FaltingsZetaSubvarietyFiniteProjection K` for every field `K`, by `exact`.
* Z17 `hProjection` of `arithmeticDivisorExceptionalSeries_le_cover` /
  `theorem9b_fixedResidueDegree_of_divisor_lifts`, from `cover_hProjection_fractional`, when the
  restrictions are given as `MetrizedFractionalLine`s with `restr' (lift E) = (restr E).pullback`.

Still open (inputs of the two wired theorems below): producing `restr E = L|_E` and
`restr' E' = L'|_{E'}` from the surface, `(φ^*L)|_{E'} = (L|_E).pullback` for a covering `φ`, the
residue degree `μ = [k(E') : k(E)]` constant on lifts, the lift/recovery maps (`hImage`), and the
analytic premises (Theorem 8 base pole, cover summability).
-/

open NumberField Module
open scoped nonZeroDivisors

namespace ArithCoh.Faltings.Zeta

/-- **Z08 closed.** -/
theorem faltingsZetaSubvarietyFiniteProjection_holds (K : Type*) [Field K] :
    FaltingsZetaSubvarietyFiniteProjection K :=
  ArithCoh.Deligne.FRR.faltingsZetaSubvarietyFiniteProjection_proof K

end ArithCoh.Faltings.Zeta

namespace ArithCoh.Faltings.Calculus

/-- Z17 `hProjection` from metrized fractional restrictions, via
`ArithCoh.Deligne.FRR.cover_hProjection_fractional`. -/
theorem cover_hProjection_of_metrizedRestrictions {BaseDiv CoverDiv : Type*}
    (exceptional : BaseDiv → Prop)
    (baseHeight : BaseDiv → ℝ) (coverHeight : CoverDiv → ℝ)
    (lift : {E : BaseDiv // exceptional E} → CoverDiv) (μ : ℕ)
    (kE : BaseDiv → Type*) [∀ E, Field (kE E)] [∀ E, NumberField (kE E)]
    (kE' : CoverDiv → Type*) [∀ E', Field (kE' E')] [∀ E', NumberField (kE' E')]
    [∀ E : {E : BaseDiv // exceptional E}, Algebra (kE E.1) (kE' (lift E))]
    (restr : ∀ E, MetrizedFractionalLine (kE E))
    (restr' : ∀ E', MetrizedFractionalLine (kE' E'))
    (hbase : ∀ E, baseHeight E = (restr E).arakelovDegree)
    (hcover : ∀ E', coverHeight E' = (restr' E').arakelovDegree)
    (hpull : ∀ E : {E : BaseDiv // exceptional E},
      restr' (lift E) = (restr E.1).pullback (K' := kE' (lift E)))
    (hμ : ∀ E : {E : BaseDiv // exceptional E}, finrank (kE E.1) (kE' (lift E)) = μ) :
    ∀ E : {E : BaseDiv // exceptional E}, coverHeight (lift E) = (μ : ℝ) * baseHeight E.val :=
  ArithCoh.Deligne.FRR.cover_hProjection_fractional exceptional baseHeight coverHeight lift μ
    kE kE' (fun E => (restr E).lattice) (fun E => (restr E).lattice_ne_zero)
    (fun E => (restr E).logScale) (fun E' => (restr' E').lattice) (fun E' => (restr' E').logScale)
    (fun E => hbase E) (fun E' => hcover E')
    (fun E => congrArg MetrizedFractionalLine.lattice (hpull E))
    (fun E w => congrFun (congrArg MetrizedFractionalLine.logScale (hpull E)) w) hμ

/-- `arithmeticDivisorExceptionalSeries_le_cover` with `hProjection` discharged by
`cover_hProjection_of_metrizedRestrictions`. -/
theorem arithmeticDivisorExceptionalSeries_le_cover_of_metrizedRestrictions
    {BaseDiv CoverDiv : Type*}
    (exceptional : BaseDiv → Prop)
    (baseHeight : BaseDiv → ℝ) (coverHeight : CoverDiv → ℝ)
    (recover : CoverDiv → Option BaseDiv)
    (lift : {E : BaseDiv // exceptional E} → CoverDiv)
    (μ : ℕ) (s : ℝ) (hμ0 : 0 < μ)
    (kE : BaseDiv → Type*) [∀ E, Field (kE E)] [∀ E, NumberField (kE E)]
    (kE' : CoverDiv → Type*) [∀ E', Field (kE' E')] [∀ E', NumberField (kE' E')]
    [∀ E : {E : BaseDiv // exceptional E}, Algebra (kE E.1) (kE' (lift E))]
    (restr : ∀ E, MetrizedFractionalLine (kE E))
    (restr' : ∀ E', MetrizedFractionalLine (kE' E'))
    (hbase : ∀ E, baseHeight E = (restr E).arakelovDegree)
    (hcover : ∀ E', coverHeight E' = (restr' E').arakelovDegree)
    (hpull : ∀ E : {E : BaseDiv // exceptional E},
      restr' (lift E) = (restr E.1).pullback (K' := kE' (lift E)))
    (hμ : ∀ E : {E : BaseDiv // exceptional E}, finrank (kE E.1) (kE' (lift E)) = μ)
    (hImage : ∀ E, recover (lift E) = some E.val)
    (hCoverSummable : Summable (fun E' : CoverDiv =>
      Real.exp (-(s / μ) * coverHeight E'))) :
    Summable (fun E : {D : BaseDiv // exceptional D} =>
      Real.exp (-s * baseHeight E.val)) ∧
    arithmeticDivisorExceptionalSeries exceptional baseHeight s ≤
      arithmeticDivisorWeightedSeries coverHeight (s / μ) :=
  arithmeticDivisorExceptionalSeries_le_cover exceptional baseHeight coverHeight recover lift
    (μ : ℝ) s (Nat.cast_pos.mpr hμ0) hImage
    (cover_hProjection_of_metrizedRestrictions exceptional baseHeight coverHeight lift μ kE kE'
      restr restr' hbase hcover hpull hμ)
    hCoverSummable

/-- `theorem9b_fixedResidueDegree_of_divisor_lifts` with `hProjection` discharged by
`cover_hProjection_of_metrizedRestrictions`. -/
theorem theorem9b_fixedResidueDegree_of_metrizedRestrictions
    {BaseDiv CoverDiv : Type*}
    (exceptional : BaseDiv → Prop)
    (baseHeight : BaseDiv → ℝ) (coverHeight : CoverDiv → ℝ)
    (recover : CoverDiv → Option BaseDiv)
    (lift : {E : BaseDiv // exceptional E} → CoverDiv)
    (μ : ℕ) (m d g gp r ρ δ : ℝ)
    (kE : BaseDiv → Type*) [∀ E, Field (kE E)] [∀ E, NumberField (kE E)]
    (kE' : CoverDiv → Type*) [∀ E', Field (kE' E')] [∀ E', NumberField (kE' E')]
    [∀ E : {E : BaseDiv // exceptional E}, Algebra (kE E.1) (kE' (lift E))]
    (restr : ∀ E, MetrizedFractionalLine (kE E))
    (restr' : ∀ E', MetrizedFractionalLine (kE' E'))
    (hbase : ∀ E, baseHeight E = (restr E).arakelovDegree)
    (hcover : ∀ E', coverHeight E' = (restr' E').arakelovDegree)
    (hpull : ∀ E : {E : BaseDiv // exceptional E},
      restr' (lift E) = (restr E.1).pullback (K' := kE' (lift E)))
    (hμdeg : ∀ E : {E : BaseDiv // exceptional E}, finrank (kE E.1) (kE' (lift E)) = μ)
    (hm : 0 < m) (hμ : 1 ≤ (μ : ℝ)) (hμsq : (μ : ℝ) * μ < m)
    (hd : 0 < d) (hg : 1 ≤ g)
    (hHurwitz : m * (g - 1) ≤ gp - 1) (hr : 0 < r)
    (hρ : 0 < ρ) (hδ : 0 < δ)
    (hCoverWeights : ∀ E', 0 ≤ coverHeight E')
    (hImage : ∀ E, recover (lift E) = some E.val)
    (hCoverSummable : Summable (fun E' : CoverDiv =>
      Real.exp (-(arithmeticDivisorBasePole d g r / μ) * coverHeight E')))
    (hBasePole : ∀ s, arithmeticDivisorBasePole d g r < s →
      s < arithmeticDivisorBasePole d g r + δ →
      ρ ≤ (s - arithmeticDivisorBasePole d g r) *
        arithmeticDivisorWeightedSeries baseHeight s) :
    ∀ ε : ℝ, 0 < ε →
      ∃ η : ℝ, 0 < η ∧ ∀ s : ℝ,
        arithmeticDivisorBasePole d g r < s →
        s < arithmeticDivisorBasePole d g r + η →
        0 ≤ arithmeticDivisorExceptionalSeries exceptional baseHeight s /
          arithmeticDivisorWeightedSeries baseHeight s ∧
        arithmeticDivisorExceptionalSeries exceptional baseHeight s /
          arithmeticDivisorWeightedSeries baseHeight s < ε :=
  theorem9b_fixedResidueDegree_of_divisor_lifts exceptional baseHeight coverHeight recover lift
    m (μ : ℝ) d g gp r ρ δ hm hμ hμsq hd hg hHurwitz hr hρ hδ hCoverWeights hImage
    (cover_hProjection_of_metrizedRestrictions exceptional baseHeight coverHeight lift μ kE kE'
      restr restr' hbase hcover hpull hμdeg)
    hCoverSummable hBasePole

end ArithCoh.Faltings.Calculus

#print axioms ArithCoh.Faltings.Zeta.faltingsZetaSubvarietyFiniteProjection_holds
#print axioms ArithCoh.Faltings.Calculus.MetrizedFractionalLine.pullback_arakelovDegree
#print axioms ArithCoh.Faltings.Calculus.cover_hProjection_of_metrizedRestrictions
#print axioms ArithCoh.Faltings.Calculus.arithmeticDivisorExceptionalSeries_le_cover_of_metrizedRestrictions
#print axioms ArithCoh.Faltings.Calculus.theorem9b_fixedResidueDegree_of_metrizedRestrictions
#print axioms ArithCoh.Deligne.FRR.log_card_eq_sum_localLength
#print axioms ArithCoh.Deligne.FRR.length_quotient_map_eq_localLength
#print axioms ArithCoh.Deligne.FRR.sum_localLength_baseChange
#print axioms ArithCoh.Deligne.FRR.absNorm_extendedHomₐ
#print axioms ArithCoh.Deligne.FRR.cover_hProjection
#print axioms ArithCoh.Deligne.FRR.frrTate_Δ_eq
#print axioms ArithCoh.Deligne.FRR.frrTate_not_isGoodReduction
