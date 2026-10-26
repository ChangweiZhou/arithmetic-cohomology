module

public import RequestProject.Faltings.Calculus.DivisorZetaMonotonic
public import Mathlib.Topology.Algebra.InfiniteSum.Group
public import Mathlib.Topology.Algebra.InfiniteSum.Order

@[expose] public section

/-!
# Faltings 1984, §8 Theorem 9(b): cover-to-base divisor counting

Source: *Calculus on arithmetic surfaces*, printed pp. 423–424.

The original proof says that the exceptional BASE divisor subseries is
bounded by the COVER divisor series evaluated at s/μ. This is not an
arbitrary numerical premise: choose one covering divisor above each
exceptional base divisor and use the projection/degree identity

  (L',E') = μ (L,E).

This file formalizes the infinite-sum comparison. The chosen-lift map is
proved injective using the pushforward image; the comparison does not
assume an injection, a zeta inequality or a density-zero conclusion.

The original geometric inputs STILL TO BE PRODUCED are visible:
  * types realizing the degree-d irreducible base divisors and degree-μd
    effective cover divisors (modulo perpendicular (-2)-curves);
  * the image/recovery map of cover divisors, defined only when the image
    is an admissible irreducible base divisor;
  * a selected lift of each exceptional E and its actual image;
  * the intersection projection formula at those lifted divisors;
  * Theorem 8 convergence and positive leading-pole assertion.

A recover map with Option codomain is necessary: the image of an
arbitrary *reducible* cover divisor need not be an irreducible base
divisor. Therefore a total CoverDiv -> BasePrime map would be an
artificial and generally non-geometric extra hypothesis.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

/-- The sum over a *geometrically defined subtype* of exceptional base
irreducible divisors; one still has to construct the predicate from
the original finite morphism of curves. -/
def arithmeticDivisorExceptionalSeries
    {BaseDiv : Type*} (exceptional : BaseDiv → Prop)
    (baseHeight : BaseDiv → ℝ) (s : ℝ) : ℝ :=
  ∑' E : {D : BaseDiv // exceptional D}, Real.exp (-s * baseHeight E.val)

/-- Source-faithful §8 covering-series comparison. The only comparison
premise is the projection formula ON CHOSEN GEOMETRIC DIVISORS; the
series inequality and summability of the exceptional subseries are proved.

The cover index may contain reducible divisors, hence recovery is
Option-valued. A selected lift is injective, since two equal lifts have
the same (uniquely determined) image. -/
theorem arithmeticDivisorExceptionalSeries_le_cover
    {BaseDiv CoverDiv : Type*}
    (exceptional : BaseDiv → Prop)
    (baseHeight : BaseDiv → ℝ) (coverHeight : CoverDiv → ℝ)
    (recover : CoverDiv → Option BaseDiv)
    (lift : {E : BaseDiv // exceptional E} → CoverDiv)
    (μ s : ℝ) (hμ : 0 < μ)
    (hImage : ∀ E, recover (lift E) = some E.val)
    (hProjection : ∀ E, coverHeight (lift E) = μ * baseHeight E.val)
    (hCoverSummable : Summable (fun E' : CoverDiv =>
      Real.exp (-(s / μ) * coverHeight E'))) :
    Summable (fun E : {D : BaseDiv // exceptional D} =>
      Real.exp (-s * baseHeight E.val)) ∧
    arithmeticDivisorExceptionalSeries exceptional baseHeight s ≤
      arithmeticDivisorWeightedSeries coverHeight (s / μ) := by
  have hinj : Function.Injective lift := by
    intro E F hEF
    apply Subtype.ext
    have heq : some E.val = some F.val := by
      calc
        some E.val = recover (lift E) := (hImage E).symm
        _ = recover (lift F) := congrArg recover hEF
        _ = some F.val := hImage F
    exact Option.some.inj heq
  have hterm (E : {D : BaseDiv // exceptional D}) :
      Real.exp (-s * baseHeight E.val) =
        Real.exp (-(s / μ) * coverHeight (lift E)) := by
    rw [hProjection E]
    congr 1
    field_simp [ne_of_gt hμ]
    ring
  have hsum : Summable (fun E : {D : BaseDiv // exceptional D} =>
      Real.exp (-s * baseHeight E.val)) := by
    have hcomp : Summable (fun E : {D : BaseDiv // exceptional D} =>
        Real.exp (-(s / μ) * coverHeight (lift E))) := by
      simpa only [Function.comp_def] using
        hCoverSummable.comp_injective hinj
    have heq : (fun E : {D : BaseDiv // exceptional D} =>
        Real.exp (-s * baseHeight E.val)) =
      (fun E => Real.exp (-(s / μ) * coverHeight (lift E))) :=
      funext hterm
    rw [heq]
    exact hcomp
  refine ⟨hsum, ?_⟩
  unfold arithmeticDivisorExceptionalSeries arithmeticDivisorWeightedSeries
  exact Summable.tsum_le_tsum_of_inj lift hinj
    (fun E' _ => (Real.exp_pos (-(s / μ) * coverHeight E')).le)
    (fun E => le_of_eq (hterm E))
    hsum hCoverSummable

/-- Conditional ORIGINAL-SERIES version of §8 Theorem 9(b), with the
exceptional zeta majorization PROVED by chosen covering divisors.

Compared with the previous version, neither a numerical C nor
an arbitrary hMajorize is assumed. The only earlier-section inputs are
(1) positivity of the leading base pole as in Theorem 8,
(2) summability of cover zeta at the separated abscissa,
(3) a genuine lift/recovery map and the projection formula.

Theorem 8, real divisor geometry and these morphism identifications
must still be instantiated; no geometric theorem is claimed completed. -/
theorem theorem9b_fixedResidueDegree_of_divisor_lifts
    {BaseDiv CoverDiv : Type*}
    (exceptional : BaseDiv → Prop)
    (baseHeight : BaseDiv → ℝ) (coverHeight : CoverDiv → ℝ)
    (recover : CoverDiv → Option BaseDiv)
    (lift : {E : BaseDiv // exceptional E} → CoverDiv)
    (m μ d g gp r ρ δ : ℝ)
    (hm : 0 < m) (hμ : 1 ≤ μ) (hμsq : μ * μ < m)
    (hd : 0 < d) (hg : 1 ≤ g)
    (hHurwitz : m * (g - 1) ≤ gp - 1) (hr : 0 < r)
    (hρ : 0 < ρ) (hδ : 0 < δ)
    (hCoverWeights : ∀ E', 0 ≤ coverHeight E')
    (hImage : ∀ E, recover (lift E) = some E.val)
    (hProjection : ∀ E, coverHeight (lift E) = μ * baseHeight E.val)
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
          arithmeticDivisorWeightedSeries baseHeight s < ε := by
  have hμpos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ
  apply theorem9b_fixedResidueDegree_from_cover_convergence
    m μ d g gp r ρ δ
    (arithmeticDivisorWeightedSeries baseHeight)
    (arithmeticDivisorExceptionalSeries exceptional baseHeight)
    coverHeight hm hμ hμsq hd hg hHurwitz hr hρ hδ
    hCoverWeights hCoverSummable hBasePole
  intro s hs hsδ
  have horder :
      arithmeticDivisorBasePole d g r / μ ≤ s / μ := by
    simpa only [div_eq_mul_inv] using
      (mul_le_mul_of_nonneg_right hs.le (inv_nonneg.mpr hμpos.le))
  have hsumCover : Summable (fun E' : CoverDiv =>
      Real.exp (-(s / μ) * coverHeight E')) :=
    arithmeticDivisorWeightedSeries_summable_of_ge
      coverHeight hCoverWeights horder hCoverSummable
  obtain ⟨_, hmajor⟩ :=
    arithmeticDivisorExceptionalSeries_le_cover
      exceptional baseHeight coverHeight recover lift μ s hμpos
      hImage hProjection hsumCover
  exact ⟨tsum_nonneg
    (fun E : {D : BaseDiv // exceptional D} =>
      (Real.exp_pos (-s * baseHeight E.val)).le), hmajor⟩

end ArithCoh.Faltings.Calculus
