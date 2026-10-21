import LocalTemperedNativeCoverDoubleFormula

/-!+# Evaluation of the actual doubling cover

The original compatible division points give polynomial doubling relations
inside the same normalization. Evaluating those relations at the actual
branch fixes the lower x and signed y coordinates. No evaluation-square
compatibility is an input.

Draft pending scoped verification.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance low] Classical.propDecidable
universe u
open WeierstrassCurve WeierstrassCurve.Affine Polynomial Iut.Anabelian
open Iut.Anabelian.Genuine AffOrbicurve

namespace Iut.SourceFaithful.LocalTemperedNativeCoverDoubleResidue

open ActualOriginalThetaDivisionChartField ActualOriginalThetaDivisionChartIntegral
open ActualOriginalThetaDivisionChartIso ActualOriginalThetaDivisionChartResidue
open LocalTemperedNativeCoverDivisionMap LocalTemperedNativeCoverDoubleFormula

variable {k : Type u} [Field k] [CharZero k]
  (E : WeierstrassCurve k) [E.IsElliptic]

/-- Evaluation on the literal division normalization, before restricting to
any original quotient curve. -/
def evaluation (ell : ℕ) (P : E.toAffine.Point) (hP : effLevel ell • P ≠ 0) :
    DivRing E ell →ₐ[k] k := by
  let S := pointResidueOfPoint E ell P hP
  refine { toRingHom := S.1.2.1.toRingHom.comp (Ideal.Quotient.mk S.1.1)
           commutes' := S.1.2.2 }

theorem evaluation_x (ell : ℕ) (P : E.toAffine.Point) (hP : effLevel ell • P ≠ 0) :
    evaluation E ell P hP (xElem E ell) = ptX P := by
  cases P with
  | zero => exact (hP (nsmul_zero _)).elim
  | some x y h =>
    change (chartRationalResidue E ell h hP).2.1
      (Ideal.Quotient.mk _ (xElem E ell)) = x
    rw [chartRationalResidue_apply]
    exact pointEval_x E ell h hP

theorem evaluation_y (ell : ℕ) (P : E.toAffine.Point) (hP : effLevel ell • P ≠ 0) :
    evaluation E ell P hP (yElem E ell) = ptY P := by
  cases P with
  | zero => exact (hP (nsmul_zero _)).elim
  | some x y h =>
    change (chartRationalResidue E ell h hP).2.1
      (Ideal.Quotient.mk _ (yElem E ell)) = y
    rw [chartRationalResidue_apply]
    exact pointEval_y E ell h hP

/-- The marked localization chart makes both coordinates determine the whole
normalization evaluation, including its inverted division denominator. -/
theorem evaluation_ext (ell : ℕ) (f g : DivRing E ell →ₐ[k] k)
    (hx : f (xElem E ell) = g (xElem E ell))
    (hy : f (yElem E ell) = g (yElem E ell)) : f = g := by
  let e : Loc E ell ≃ₐ[k] DivRing E ell :=
    (chartEquiv E ell).trans
      (AlgEquiv.ofRingEquiv (f := toNorm E ell) (toNorm_algebraMap E ell)).symm
  have ex : e (algebraMap _ (Loc E ell) (CoordinateRing.mk E.toAffine (C X))) =
      xElem E ell := by
    apply (toNorm E ell).injective
    apply Subtype.ext
    exact chartEquiv_x E ell
  have ey : e (algebraMap _ (Loc E ell) (CoordinateRing.mk E.toAffine X)) =
      yElem E ell := by
    apply (toNorm E ell).injective
    apply Subtype.ext
    exact chartEquiv_y E ell
  have he : f.comp e.toAlgHom = g.comp e.toAlgHom := by
    apply IsLocalization.algHom_ext (Submonoid.powers (sElem E ell))
    apply AdjoinRoot.algHom_ext'
    · apply Polynomial.algHom_ext
      change f (e (algebraMap _ (Loc E ell) (CoordinateRing.mk E.toAffine (C X)))) =
        g (e (algebraMap _ (Loc E ell) (CoordinateRing.mk E.toAffine (C X))))
      rw [ex]
      exact hx
    · change f (e (algebraMap _ (Loc E ell) (CoordinateRing.mk E.toAffine X))) =
        g (e (algebraMap _ (Loc E ell) (CoordinateRing.mk E.toAffine X)))
      rw [ey]
      exact hy
  ext a
  have ha := congrArg (fun h : Loc E ell →ₐ[k] k => h (e.symm a)) he
  change f (e (e.symm a)) = g (e (e.symm a)) at ha
  simpa only [e.apply_symm_apply] using ha

def denElem (ell : ℕ) : DivRing E ell :=
  2 * yElem E ell + algebraMap k _ E.a₁ * xElem E ell + algebraMap k _ E.a₃

def numElem (ell : ℕ) : DivRing E ell :=
  3 * xElem E ell ^ 2 + 2 * algebraMap k _ E.a₂ * xElem E ell +
    algebraMap k _ E.a₄ - algebraMap k _ E.a₁ * yElem E ell

theorem evaluation_den (ell : ℕ) (P : E.toAffine.Point) (hP : effLevel ell • P ≠ 0) :
    evaluation E ell P hP (denElem E ell) = tangentDen E (ptX P) (ptY P) := by
  simp only [denElem, map_add, map_mul, map_ofNat, AlgHom.commutes,
    evaluation_x, evaluation_y, Algebra.algebraMap_self_apply, tangentDen, Affine.negY]
  ring

theorem evaluation_num (ell : ℕ) (P : E.toAffine.Point) (hP : effLevel ell • P ≠ 0) :
    evaluation E ell P hP (numElem E ell) = tangentNum E (ptX P) (ptY P) := by
  simp only [numElem, map_add, map_sub, map_mul, map_pow, map_ofNat,
    AlgHom.commutes, evaluation_x, evaluation_y, Algebra.algebraMap_self_apply, tangentNum]

variable {ell ell' : ℕ} (hell : 2 * ell' = ell) (hell' : 0 < ell')

/-- Clear the actual tangent denominator before entering the normalization. -/
theorem normalization_x :
    denElem E ell ^ 2 * divisionRingMap E (by decide : 0 < 2) hell hell' (xElem E ell') =
      numElem E ell ^ 2 + algebraMap k _ E.a₁ * numElem E ell * denElem E ell -
        (algebraMap k _ E.a₂ + 2 * xElem E ell) * denElem E ell ^ 2 := by
  have hc := Qpt_of_compatible E (compatible_divSys_of_charZero E)
    (by decide : 0 < 2) hell hell'
  have h2 : 2 • Qpt E ell ≠ 0 := by
    rw [← hc]
    exact divisionPoint_ne_zero E ell'
  have h := double_x (E⁄(Ω E)) (Qpt E ell) h2
  let x : Ω E := ptX (Qpt E ell)
  let y : Ω E := ptY (Qpt E ell)
  let d : Ω E := 2 * y + algebraMap k (Ω E) E.a₁ * x + algebraMap k (Ω E) E.a₃
  let b : Ω E := 3 * x ^ 2 + 2 * algebraMap k (Ω E) E.a₂ * x +
    algebraMap k (Ω E) E.a₄ - algebraMap k (Ω E) E.a₁ * y
  apply Subtype.val_injective
  apply Subtype.val_injective
  change d ^ 2 * ptX (Qpt E ell') = b ^ 2 +
    algebraMap k (Ω E) E.a₁ * b * d -
      (algebraMap k (Ω E) E.a₂ + 2 * x) * d ^ 2
  rw [hc]
  convert h using 1 <;>
    dsimp [d, b, x, y, tangentDen, tangentNum, Affine.negY,
      WeierstrassCurve.toAffine, Affine.baseChange, WeierstrassCurve.baseChange,
      WeierstrassCurve.map] <;>
    ring

theorem normalization_y :
    denElem E ell * divisionRingMap E (by decide : 0 < 2) hell hell' (yElem E ell') =
      -numElem E ell *
          (divisionRingMap E (by decide : 0 < 2) hell hell' (xElem E ell') - xElem E ell) -
        denElem E ell * yElem E ell -
        algebraMap k _ E.a₁ * denElem E ell *
          divisionRingMap E (by decide : 0 < 2) hell hell' (xElem E ell') -
        algebraMap k _ E.a₃ * denElem E ell := by
  have hc := Qpt_of_compatible E (compatible_divSys_of_charZero E)
    (by decide : 0 < 2) hell hell'
  have h2 : 2 • Qpt E ell ≠ 0 := by
    rw [← hc]
    exact divisionPoint_ne_zero E ell'
  have h := double_y (E⁄(Ω E)) (Qpt E ell) h2
  let x : Ω E := ptX (Qpt E ell)
  let y : Ω E := ptY (Qpt E ell)
  let d : Ω E := 2 * y + algebraMap k (Ω E) E.a₁ * x + algebraMap k (Ω E) E.a₃
  let b : Ω E := 3 * x ^ 2 + 2 * algebraMap k (Ω E) E.a₂ * x +
    algebraMap k (Ω E) E.a₄ - algebraMap k (Ω E) E.a₁ * y
  apply Subtype.val_injective
  apply Subtype.val_injective
  change d * ptY (Qpt E ell') = -b * (ptX (Qpt E ell') - x) - d * y -
    algebraMap k (Ω E) E.a₁ * d * ptX (Qpt E ell') - algebraMap k (Ω E) E.a₃ * d
  rw [hc]
  convert h using 1 <;>
    dsimp [d, b, x, y, tangentDen, tangentNum, Affine.negY,
      WeierstrassCurve.toAffine, Affine.baseChange, WeierstrassCurve.baseChange,
      WeierstrassCurve.map] <;>
    ring

/-- The lower actual division x-coordinate evaluates at the actual double. -/
theorem evaluation_double_x (P : E.toAffine.Point) (hP : effLevel ell • P ≠ 0)
    (h2 : 2 • P ≠ 0) :
    evaluation E ell P hP
      (divisionRingMap E (by decide : 0 < 2) hell hell' (xElem E ell')) = ptX (2 • P) := by
  have he := congrArg (evaluation E ell P hP) (normalization_x E hell hell')
  simp only [map_mul, map_pow, map_add, map_sub, map_ofNat, AlgHom.commutes,
    evaluation_den, evaluation_num, evaluation_x] at he
  exact mul_left_cancel₀ (pow_ne_zero 2 (tangentDen_ne_zero E P h2))
    (he.trans (double_x E P h2).symm)

/-- The signed lower y-coordinate is fixed by the same doubling relation. -/
theorem evaluation_double_y (P : E.toAffine.Point) (hP : effLevel ell • P ≠ 0)
    (h2 : 2 • P ≠ 0) :
    evaluation E ell P hP
      (divisionRingMap E (by decide : 0 < 2) hell hell' (yElem E ell')) = ptY (2 • P) := by
  have he := congrArg (evaluation E ell P hP) (normalization_y E hell hell')
  simp only [map_mul, map_pow, map_add, map_sub, map_neg, map_ofNat, AlgHom.commutes,
    evaluation_den, evaluation_num, evaluation_x, evaluation_y,
    evaluation_double_x E hell hell' P hP h2] at he
  exact mul_left_cancel₀ (tangentDen_ne_zero E P h2)
    (he.trans (double_y E P h2).symm)

/-- The same literal inclusion with its original k-algebra structure exposed. -/
def divisionInclusion : DivRing E ell' →ₐ[k] DivRing E ell where
  toRingHom := divisionRingMap E (by decide : 0 < 2) hell hell'
  commutes' := divisionRingMap_base E (by decide : 0 < 2) hell hell'

/-- The whole original lower-normalization evaluation, rather than only its
coordinates, agrees with evaluation at the actual doubled point. -/
theorem evaluation_double (P : E.toAffine.Point) (hP : effLevel ell • P ≠ 0)
    (h2 : 2 • P ≠ 0) (hP' : effLevel ell' • (2 • P) ≠ 0) :
    (evaluation E ell P hP).comp
        (divisionInclusion E hell hell') =
      evaluation E ell' (2 • P) hP' := by
  apply evaluation_ext
  · exact (evaluation_double_x E hell hell' P hP h2).trans
      (evaluation_x E ell' (2 • P) hP').symm
  · exact (evaluation_double_y E hell hell' P hP h2).trans
      (evaluation_y E ell' (2 • P) hP').symm

end Iut.SourceFaithful.LocalTemperedNativeCoverDoubleResidue

#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverDoubleResidue.evaluation_x
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverDoubleResidue.evaluation_y
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverDoubleResidue.evaluation_ext
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverDoubleResidue.normalization_x
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverDoubleResidue.normalization_y
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverDoubleResidue.evaluation_double_x
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverDoubleResidue.evaluation_double_y
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverDoubleResidue.evaluation_double
