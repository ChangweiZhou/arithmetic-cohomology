import ActualOriginalThetaDivisionChartIso

/-! **Rational residues of the actual division normalization at an actual point.**

For the ORIGINAL elliptic curve `E/k` (characteristic `0`, arbitrary Weierstrass coefficients),
`N = effLevel n`, and an actual affine point `P = (x, y)` of `E` over `k` with `N • P ≠ 0`, the
marked normalization chart `chartEquiv` (`ActualOriginalThetaDivisionChartIso`) turns the
evaluation `k[E_aff][1/ΨSq_N] → k` at `P` into a `k`-algebra map

  `pointEval : coordRing k (xG E) (QFieldX E n) →ₐ[k] k`

sending the LITERAL division coordinates `x(Qpt E n)`, `y(Qpt E n)` to `x`, `y`.  Its kernel is a
rational closed point of the actual normalization with constants pinned, and both generic
coordinates are regular there with the actual values of `P` (sign of `y` retained).

The data `ChartPointResidue E n x y` has, field for field, the same shape as
`ActualOriginalThetaResidueLocal.OriginalPointResidue` (whose ring is the same
`Pi1.Orbifold.CoordRing k (xG E) (QFieldX E n)`); the construction `chartPointResidue` is a
proof, not an assumption.  The nonvanishing `ΨSq_N(x) ≠ 0` is DERIVED from `N • P ≠ 0` through
the original-model criterion `nsmul_eq_zero_iff_ΨSq`. -/
noncomputable section
set_option Elab.async false
universe u
namespace Iut.SourceFaithful.ActualOriginalThetaDivisionChartResidue
open WeierstrassCurve WeierstrassCurve.Affine Polynomial Iut.Anabelian Iut.Anabelian.Genuine
open AffOrbicurve
open ActualOriginalThetaDivisionChartField ActualOriginalThetaDivisionChartIntegral
open ActualOriginalThetaDivisionChartIso ActualOriginalThetaDivisionChartOpenCriterion
attribute [local instance low] Classical.propDecidable

theorem eval₂_aeval_eq {k : Type u} [Field k] (p : k[X][X]) {x y : k} :
    eval₂ (↑(aeval (R := k) x) : k[X] →+* k) y p = p.evalEval x y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, hp, hq, Polynomial.evalEval_add]
  | monomial n a => simp [Polynomial.evalEval]

variable {k : Type u} [Field k] [CharZero k]
variable (E : WeierstrassCurve k) [E.IsElliptic] (n : ℕ)

section Eval
variable {x y : k}

/-- Evaluation of the ORIGINAL affine coordinate ring at an actual point `(x, y)`. -/
def coordEval (h : E.toAffine.Equation x y) : E.toAffine.CoordinateRing →ₐ[k] k :=
  AdjoinRoot.liftAlgHom E.toAffine.polynomial (Polynomial.aeval x) y
    ((eval₂_aeval_eq _).trans h)

omit [CharZero k] [E.IsElliptic] in
theorem coordEval_X (h : E.toAffine.Equation x y) :
    coordEval E h (CoordinateRing.mk E.toAffine (C X)) = x := by
  simp [coordEval, CoordinateRing.mk]

omit [CharZero k] [E.IsElliptic] in
theorem coordEval_Y (h : E.toAffine.Equation x y) :
    coordEval E h (CoordinateRing.mk E.toAffine X) = y := by
  simp [coordEval, CoordinateRing.mk]

omit [CharZero k] [E.IsElliptic] in
theorem coordEval_base (h : E.toAffine.Equation x y) (p : k[X]) :
    coordEval E h (algebraMap k[X] E.toAffine.CoordinateRing p) = p.eval x := by
  simp [coordEval]

variable (hP : E.toAffine.Nonsingular x y)

omit [E.IsElliptic] in
/-- The actual non-torsion condition gives `ΨSq_N(x) ≠ 0`, via the original-model criterion. -/
theorem ΨSq_eval_ne_zero (hN : effLevel n • Point.some x y hP ≠ 0) :
    (E.ΨSq (effLevel n : ℤ)).eval x ≠ 0 :=
  fun h0 => hN ((nsmul_eq_zero_iff_ΨSq (effLevel n) hP).mpr h0)

/-- Evaluation at `P` extends to `k[E_aff][1/ΨSq_N]` since `ΨSq_N(x) ≠ 0`. -/
def locEval (hN : effLevel n • Point.some x y hP ≠ 0) : Loc E n →ₐ[k] k :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (sElem E n)) (S := Loc E n)
    (f := coordEval E hP.1) (by
      rintro ⟨_, m, rfl⟩
      simp only [map_pow]
      refine IsUnit.pow _ (isUnit_iff_ne_zero.mpr ?_)
      rw [sElem, coordEval_base]
      exact ΨSq_eval_ne_zero E n hP hN)

omit [E.IsElliptic] in
theorem locEval_algebraMap (hN : effLevel n • Point.some x y hP ≠ 0)
    (f : E.toAffine.CoordinateRing) :
    locEval E n hP hN (algebraMap _ (Loc E n) f) = coordEval E hP.1 f := by
  rw [locEval, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

/-- **Evaluation of the actual normalization at `P`**, through the marked chart. -/
def pointEval (hN : effLevel n • Point.some x y hP ≠ 0) : normRing E n →ₐ[k] k :=
  (locEval E n hP hN).comp (chartEquiv E n).symm.toAlgHom

theorem chartEquiv_symm_x :
    (chartEquiv E n).symm ⟨divisionX E n, divisionX_mem E n⟩ =
      algebraMap _ (Loc E n) (CoordinateRing.mk E.toAffine (C X)) := by
  rw [AlgEquiv.symm_apply_eq]
  exact Subtype.ext (chartEquiv_x E n).symm

theorem chartEquiv_symm_y :
    (chartEquiv E n).symm ⟨divisionY E n, divisionY_mem E n⟩ =
      algebraMap _ (Loc E n) (CoordinateRing.mk E.toAffine X) := by
  rw [AlgEquiv.symm_apply_eq]
  exact Subtype.ext (chartEquiv_y E n).symm

/-- The literal division `x`-coordinate evaluates to the actual `x(P)`. -/
theorem pointEval_x (hN : effLevel n • Point.some x y hP ≠ 0) :
    pointEval E n hP hN ⟨divisionX E n, divisionX_mem E n⟩ = x := by
  change locEval E n hP hN ((chartEquiv E n).symm ⟨divisionX E n, divisionX_mem E n⟩) = x
  rw [chartEquiv_symm_x, locEval_algebraMap, coordEval_X]

/-- The literal division `y`-coordinate evaluates to the actual `y(P)`, with its sign. -/
theorem pointEval_y (hN : effLevel n • Point.some x y hP ≠ 0) :
    pointEval E n hP hN ⟨divisionY E n, divisionY_mem E n⟩ = y := by
  change locEval E n hP hN ((chartEquiv E n).symm ⟨divisionY E n, divisionY_mem E n⟩) = y
  rw [chartEquiv_symm_y, locEval_algebraMap, coordEval_Y]

theorem pointEval_surjective (hN : effLevel n • Point.some x y hP ≠ 0) :
    Function.Surjective (pointEval E n hP hN) :=
  fun a => ⟨algebraMap k (normRing E n) a, (pointEval E n hP hN).commutes a⟩

end Eval

/-! ### Residue data on the actual division normalization -/

/-- The actual normalization ring, with the literal type used by the source residue interface. -/
abbrev DivRing := Pi1.Orbifold.CoordRing k (xG E) (QFieldX E n)

/-- Literal inclusion into the marked division field. -/
def divVal : DivRing E n →+* QFieldX E n where
  toFun a := (show coordRing k (xG E) (QFieldX E n) from a).val
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `DivRing` and `normRing` are the same subring (`coordRing` restricted to `k`). -/
def toNorm : DivRing E n ≃+* normRing E n := RingEquiv.refl _

omit [CharZero k] in
theorem toNorm_algebraMap (a : k) :
    toNorm E n (algebraMap k (DivRing E n) a) = algebraMap k (normRing E n) a := rfl

omit [CharZero k] in
theorem val_toNorm (f : DivRing E n) : ((toNorm E n f : normRing E n) : QFieldX E n) =
    divVal E n f := rfl

/-- Rational residue with pinned constants: same shape as `OriginalRationalResidue`. -/
def ChartRationalResidue :=
  Σ ideal : Ideal (DivRing E n),
    {e : ((DivRing E n) ⧸ ideal) ≃+* k //
      ∀ a : k, e (Ideal.Quotient.mk ideal (algebraMap k (DivRing E n) a)) = a}

/-- Regular `x`-fraction with value `x0`: same shape as `OriginalXResidue`. -/
def ChartXResidue (x0 : k) (S : ChartRationalResidue E n) :=
  {f : DivRing E n × DivRing E n //
    S.2.1 (Ideal.Quotient.mk S.1 f.2) ≠ 0 ∧
    divisionX E n * divVal E n f.2 = divVal E n f.1 ∧
    S.2.1 (Ideal.Quotient.mk S.1 f.1) = x0 * S.2.1 (Ideal.Quotient.mk S.1 f.2)}

/-- Regular `y`-fraction with value `y0`: same shape as `OriginalYResidue`. -/
def ChartYResidue (y0 : k) (S : ChartRationalResidue E n) :=
  {f : DivRing E n × DivRing E n //
    S.2.1 (Ideal.Quotient.mk S.1 f.2) ≠ 0 ∧
    divisionY E n * divVal E n f.2 = divVal E n f.1 ∧
    S.2.1 (Ideal.Quotient.mk S.1 f.1) = y0 * S.2.1 (Ideal.Quotient.mk S.1 f.2)}

/-- Point residue: same shape as `OriginalPointResidue`. -/
def ChartPointResidue (x0 y0 : k) :=
  Σ S : ChartRationalResidue E n, ChartXResidue E n x0 S × ChartYResidue E n y0 S

variable {x y : k} (hP : E.toAffine.Nonsingular x y)
  (hN : effLevel n • Point.some x y hP ≠ 0)

/-- The evaluation at `P` on the literal `DivRing`. -/
def divEval : DivRing E n →+* k :=
  (pointEval E n hP hN).toRingHom.comp (toNorm E n).toRingHom

theorem divEval_surjective : Function.Surjective (divEval E n hP hN) :=
  fun a => ⟨(toNorm E n).symm (algebraMap k (normRing E n) a),
    (pointEval E n hP hN).commutes a⟩

/-- **The constructed rational residue** at `P`: the kernel of evaluation. -/
def chartRationalResidue : ChartRationalResidue E n :=
  ⟨RingHom.ker (divEval E n hP hN),
    RingHom.quotientKerEquivOfSurjective (divEval_surjective E n hP hN), fun a => by
      rw [RingHom.quotientKerEquivOfSurjective_apply_mk]
      exact (pointEval E n hP hN).commutes a⟩

theorem chartRationalResidue_apply (f : DivRing E n) :
    (chartRationalResidue E n hP hN).2.1
      (Ideal.Quotient.mk (chartRationalResidue E n hP hN).1 f) = divEval E n hP hN f :=
  RingHom.quotientKerEquivOfSurjective_apply_mk (divEval_surjective E n hP hN) f

/-- The literal `x`-coordinate as an element of `DivRing`. -/
def xElem : DivRing E n := (toNorm E n).symm ⟨divisionX E n, divisionX_mem E n⟩
/-- The literal `y`-coordinate as an element of `DivRing`. -/
def yElem : DivRing E n := (toNorm E n).symm ⟨divisionY E n, divisionY_mem E n⟩

/-- **The constructed point residue**: the generic division coordinates are regular at the
constructed closed point (denominator `1`), with the actual values `x`, `y` of `P`. -/
def chartPointResidue : ChartPointResidue E n x y :=
  ⟨chartRationalResidue E n hP hN,
    ⟨(xElem E n, 1), by
      refine ⟨?_, ?_, ?_⟩
      · rw [chartRationalResidue_apply, map_one]; exact one_ne_zero
      · rw [map_one, mul_one]; rfl
      · rw [chartRationalResidue_apply, chartRationalResidue_apply, map_one, mul_one]
        exact pointEval_x E n hP hN⟩,
    ⟨(yElem E n, 1), by
      refine ⟨?_, ?_, ?_⟩
      · rw [chartRationalResidue_apply, map_one]; exact one_ne_zero
      · rw [map_one, mul_one]; rfl
      · rw [chartRationalResidue_apply, chartRationalResidue_apply, map_one, mul_one]
        exact pointEval_y E n hP hN⟩⟩

/-- Version for an arbitrary actual point `P` with `N • P ≠ 0` (so `P ≠ 0`), stated with the
literal `ptX`/`ptY` coordinates used by the source interface. -/
def pointResidueOfPoint (P : E.toAffine.Point) (hN : effLevel n • P ≠ 0) :
    ChartPointResidue E n (ptX P) (ptY P) :=
  match P, hN with
  | .zero, hN => absurd (nsmul_zero _) hN
  | .some _ _ hP, hN => chartPointResidue E n hP hN

end Iut.SourceFaithful.ActualOriginalThetaDivisionChartResidue
