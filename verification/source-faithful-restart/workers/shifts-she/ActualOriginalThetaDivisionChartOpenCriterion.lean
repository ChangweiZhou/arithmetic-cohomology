import Iut.Tower.IntegralTorsion
import Iut.Torsion.Count

/-!
The model-only part of `ActualOriginalThetaDivisionChartOpen.lean`, split off so that it
depends only on `Iut.Tower.IntegralTorsion` and `Iut.Torsion.Count` (the remaining `muMinus` application in that
draft imports worker modules written against an earlier `Iut` interface that is not part of
this repository).

The original Weierstrass model's odd-level open-point criterion. Completing the
square is an ACTUAL checked variable change; no a1=a3=0 hypothesis is imposed
on the original curve. This supplies the denominator nonvanishing needed by
the multiplication-cover chart, without assuming the chart itself.
-/
noncomputable section
set_option Elab.async false
universe u
namespace Iut.SourceFaithful.ActualOriginalThetaDivisionChartOpenCriterion
open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open Iut.IntegralTorsion Iut.Anabelian
attribute [local instance low] Classical.propDecidable

theorem completeSquare_preΨ {k : Type*} [Field k]
    (E : WeierstrassCurve k) (n : ℤ) :
    (completeSquare E • E).preΨ n = E.preΨ n := by
  simp only [preΨ, completeSquare_Ψ₂Sq, completeSquare_Ψ₃, completeSquare_preΨ₄]

theorem completeSquare_ΨSq {k : Type*} [Field k]
    (E : WeierstrassCurve k) (n : ℤ) :
    (completeSquare E • E).ΨSq n = E.ΨSq n := by
  simp only [ΨSq, completeSquare_preΨ, completeSquare_Ψ₂Sq]

theorem completeSquare_Φ {k : Type*} [Field k]
    (E : WeierstrassCurve k) (n : ℤ) :
    (completeSquare E • E).Φ n = E.Φ n := by
  simp only [WeierstrassCurve.Φ, completeSquare_ΨSq, completeSquare_preΨ,
    completeSquare_Ψ₂Sq]

theorem nsmul_eq_zero_iff_ΨSq {k : Type*} [Field k] [CharZero k]
    {E : WeierstrassCurve k} (n : ℕ) {x y : k}
    (h : E.toAffine.Nonsingular x y) :
    n • Point.some x y h = 0 ↔ (E.ΨSq n).eval x = 0 := by
  let e := vcEquiv (completeSquare E) E
  have hh : n • Point.some x y h = 0 ↔ n • e (Point.some x y h) = 0 := by
    constructor
    · intro h0
      rw [← map_nsmul, h0, map_zero]
    · intro h0
      apply e.injective
      rw [map_nsmul, map_zero]
      exact h0
  rw [hh]
  dsimp [e]
  rw [vcPoint_some,
    Iut.Torsion.smul_eq_zero_iff_ΨSq (completeSquare_a₁ E) (completeSquare_a₃ E),
    vcX_completeSquare, completeSquare_ΨSq]

theorem odd_nsmul_eq_zero_iff_preΨ {k : Type*} [Field k] [CharZero k]
    {E : WeierstrassCurve k} {n : ℕ} (hn : Odd n) {x y : k}
    (h : E.toAffine.Nonsingular x y) :
    n • Point.some x y h = 0 ↔ (E.preΨ' n).eval x = 0 := by
  rw [nsmul_eq_zero_iff_ΨSq n h, ΨSq_ofNat,
    if_neg (Nat.not_even_iff_odd.mpr hn), mul_one, eval_pow,
    pow_eq_zero_iff two_ne_zero]

theorem odd_nsmul_eq_zero_iff_ΨSq {k : Type*} [Field k] [CharZero k]
    {E : WeierstrassCurve k} {n : ℕ} (hn : Odd n) {x y : k}
    (h : E.toAffine.Nonsingular x y) :
    n • Point.some x y h = 0 ↔ (E.ΨSq n).eval x = 0 := by
  rw [odd_nsmul_eq_zero_iff_preΨ hn h, ΨSq_ofNat,
    if_neg (Nat.not_even_iff_odd.mpr hn), mul_one, eval_pow,
    pow_eq_zero_iff two_ne_zero]

end Iut.SourceFaithful.ActualOriginalThetaDivisionChartOpenCriterion
