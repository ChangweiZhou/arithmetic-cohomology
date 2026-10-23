import ActualOriginalThetaDivisionChartIntegral
import EllipticCurves.Torsion.NsmulYPeriodic

/-!
# Evaluating the generic `x` at a rational residue of the division normalization (Gate A)

Let `R_N` be the ORIGINAL division normalization `CoordRing k (xG E) (QFieldX E n)` (the integral
closure of `k[x]` in the field of the division point `Q`, `N • Q = G` the generic point,
`N = effLevel n`). A rational residue is a ring map `S : R_N → k` that is the identity on
constants; suppose it sends the division coordinate `x(Q)` to `x` for an actual point
`P = (x, y)` with `N • P ≠ 0`.

* `xGd`, `dX`: the generic `x = x(G)` and `x(Q)` as elements of `R_N`;
* `xGd_mul`: `x(G) · ΨSq_N(x(Q)) = Φ_N(x(Q))` in `R_N` (the multiplication formula, from the
  existing `xG_eq_Φ_div_ΨSq`);
* `eval_xGd`: **`S(x(G)) = x(N • P)`**, using the division-polynomial formula for `N • P` at
  EVERY index with only `ΨSq_N(x) ≠ 0` (`nsmul_eq_some_omegaY_of_ΨSq_ne_zero`; this covers
  `2`-torsion points such as `μ₋`, where the intermediate multiples vanish).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u

namespace Iut.SourceFaithful.GateAPointEval

open WeierstrassCurve WeierstrassCurve.Affine Polynomial Iut.Anabelian Iut.Anabelian.Genuine
open AffOrbicurve Pi1.Orbifold
open ActualOriginalThetaDivisionChartField ActualOriginalThetaDivisionChartXFormula
open ActualOriginalThetaDivisionChartIntegral
open IntermediateField.algebraAdjoinAdjoin
attribute [local instance low] Classical.propDecidable

variable {k : Type u} [Field k] [CharZero k]
variable (E : WeierstrassCurve k) [E.IsElliptic] (n : ℕ)

/-- The original division normalization. -/
abbrev DivR := CoordRing k (xG E) (QFieldX E n)

omit [CharZero k] in
theorem xG_mem : xG E ∈ QFieldX E n :=
  (QFieldX E n).algebraMap_mem ⟨xG E, IntermediateField.mem_adjoin_simple_self k (xG E)⟩

omit [CharZero k] in
theorem ptX_mem : ptX (Qpt E n) ∈ QFieldX E n := (divisionX E n).2

/-- The generic `x` in the division normalization. -/
def xGd : DivR E n :=
  CoordRing.mk (xG E) (xG_mem E n) (by
    have : xG E = algebraMap (A₀ k (xG E)) (Ω E) (xA E) := rfl
    rw [this]
    exact isIntegral_algebraMap)

/-- The division coordinate `x(Q)` in the division normalization. -/
def dX : DivR E n := CoordRing.mk (ptX (Qpt E n)) (ptX_mem E n) (ptX_integral E n)

omit [CharZero k] in
/-- The value map of the division normalization is `k`-linear. -/
theorem val_algebraMap (c : k) :
    algebraMap (DivR E n) (Ω E) (algebraMap k (DivR E n) c) = algebraMap k (Ω E) c := rfl

omit [CharZero k] in
theorem val_eval₂ (p : k[X]) (a : DivR E n) :
    algebraMap (DivR E n) (Ω E) (p.eval₂ (algebraMap k (DivR E n)) a) =
      p.eval₂ (algebraMap k (Ω E)) (algebraMap (DivR E n) (Ω E) a) := by
  rw [Polynomial.hom_eval₂]
  rfl

/-- **The multiplication formula in the division normalization.** -/
theorem xGd_mul :
    xGd E n * (E.ΨSq (effLevel n : ℤ)).eval₂ (algebraMap k (DivR E n)) (dX E n) =
      (E.Φ (effLevel n : ℤ)).eval₂ (algebraMap k (DivR E n)) (dX E n) := by
  apply CoordRing.algebraMap_injective
  rw [map_mul, val_eval₂, val_eval₂]
  change xG E * (E.ΨSq (effLevel n : ℤ)).eval₂ (algebraMap k (Ω E)) (ptX (Qpt E n)) =
    (E.Φ (effLevel n : ℤ)).eval₂ (algebraMap k (Ω E)) (ptX (Qpt E n))
  rw [← aeval_def, ← aeval_def, xG_eq_Φ_div_ΨSq E n, div_mul_cancel₀ _
    (ΨSq_eval_divisionX_ne_zero E n)]

omit [CharZero k] in
/-- A ring map that is the identity on constants commutes with polynomial evaluation. -/
theorem eval_eval₂ (S : DivR E n →+* k) (hS : ∀ c : k, S (algebraMap k (DivR E n) c) = c)
    (p : k[X]) (a : DivR E n) :
    S (p.eval₂ (algebraMap k (DivR E n)) a) = p.eval (S a) := by
  rw [Polynomial.hom_eval₂]
  have : S.comp (algebraMap k (DivR E n)) = RingHom.id k := RingHom.ext hS
  rw [this]
  rfl

/-- **`S(x(G)) = x(N • P)`** at a rational residue sending `x(Q)` to `x(P)`. -/
theorem eval_xGd (S : DivR E n →+* k) (hS : ∀ c : k, S (algebraMap k (DivR E n) c) = c)
    {x y : k} (h : E.toAffine.Nonsingular x y) (hX : S (dX E n) = x)
    (hN : effLevel n • (Point.some x y h : E.toAffine.Point) ≠ 0) :
    S (xGd E n) = ptX (effLevel n • (Point.some x y h : E.toAffine.Point)) := by
  have hΨ : (E.ΨSq (effLevel n : ℤ)).eval x ≠ 0 := ΨSq_eval_ne_zero_of_charZero h hN
  have hrel := congrArg S (xGd_mul E n)
  rw [map_mul, eval_eval₂ E n S hS, eval_eval₂ E n S hS, hX] at hrel
  obtain ⟨h', hsm⟩ := nsmul_eq_some_omegaY_of_ΨSq_ne_zero (W := E.toAffine) two_ne_zero h
    (n := effLevel n) hΨ
  rw [hsm]
  change S (xGd E n) = (E.Φ (effLevel n : ℤ)).eval x / (E.ΨSq (effLevel n : ℤ)).eval x
  rw [eq_div_iff hΨ, hrel]

end Iut.SourceFaithful.GateAPointEval

#print axioms Iut.SourceFaithful.GateAPointEval.eval_xGd
