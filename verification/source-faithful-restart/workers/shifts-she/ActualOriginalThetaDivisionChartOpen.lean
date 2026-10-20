import SourceThetaDataCarrier
import Iut.Tower.IntegralTorsion
import ActualOriginalThetaQEvaluationPoints

/-!
The original Weierstrass model's odd-level open-point criterion. Completing the
square is an ACTUAL checked variable change; no a1=a3=0 hypothesis is imposed
on the original curve. This supplies the denominator nonvanishing needed by
the multiplication-cover chart, without assuming the chart itself.
-/
noncomputable section
set_option Elab.async false
universe u
namespace Iut.SourceFaithful.ActualOriginalThetaDivisionChartOpen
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
  rw [vcEquiv_apply, vcPoint_some,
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

open NumberField Iut.Anabelian AffOrbicurve
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalThetaQEvaluationPoints
variable (h27 : CanLift27.{u})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)
variable (w : Index h27 D) (hw : w ∈ D.VBad)

theorem ell_muMinus : D.ℓ • muMinus h27 D w hw = muMinus h27 D w hw := by
  rw [muMinus, (localTate h27 D w hw).nsmul_ofUnit,
    (ell_odd h27 D).neg_pow, one_pow]

theorem muMinus_avoids_division_zero :
    ((localCurve h27 D w).E.ΨSq D.ℓ).eval (ptX (muMinus h27 D w hw)) ≠ 0 := by
  obtain ⟨x, y, h, hP⟩ := muMinus_some h27 D w hw
  rw [hP]
  change ((localCurve h27 D w).E.ΨSq D.ℓ).eval x ≠ 0
  rw [← odd_nsmul_eq_zero_iff_ΨSq (ell_odd h27 D) h]
  rw [← hP, ell_muMinus]
  exact muMinus_ne_zero h27 D w hw

end Iut.SourceFaithful.ActualOriginalThetaDivisionChartOpen
