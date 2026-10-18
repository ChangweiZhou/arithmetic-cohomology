import ActualWeierstrassCover

/-!
Actual admissible Weierstrass coordinate change at a rational two-torsion
point (e,d). The hypotheses are the curve equation and 2d+a₁e+a₃=0,
the usual coordinate expression for P=-P. Ellipticity supplies a₄ ≠ 0
after normalization; it is not an extra comparison assumption.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Iut.SourceFaithful.WeierstrassTwoTorsionNormalization

universe u
variable {K : Type u} [Field K] (W : WeierstrassCurve.Affine K) (e d : K)

def change : WeierstrassCurve.VariableChange K := ⟨1, e, -(W.a₁ / 2), d⟩

def normalized : WeierstrassCurve.Affine K := change W e d • W

instance [W.IsElliptic] : (normalized W e d).IsElliptic :=
  inferInstanceAs ((change W e d • W).IsElliptic)

lemma a1 (h2 : (2 : K) ≠ 0) : (normalized W e d).a₁ = 0 := by
  simp only [normalized, WeierstrassCurve.variableChange_a₁, change,
    inv_one, Units.val_one, one_mul]
  field_simp [h2]
  ring

lemma a3 (hT : 2 * d + W.a₁ * e + W.a₃ = 0) : (normalized W e d).a₃ = 0 := by
  simp only [normalized, WeierstrassCurve.variableChange_a₃, change,
    inv_one, Units.val_one, one_pow, one_mul]
  linear_combination hT

lemma a6 (hP : W.Equation e d) : (normalized W e d).a₆ = 0 := by
  rw [WeierstrassCurve.Affine.equation_iff] at hP
  simp only [normalized, WeierstrassCurve.variableChange_a₆, change,
    inv_one, Units.val_one, one_pow, one_mul]
  linear_combination -hP

lemma a4_ne_zero [W.IsElliptic] (hP : W.Equation e d)
    (hT : 2 * d + W.a₁ * e + W.a₃ = 0) : (normalized W e d).a₄ ≠ 0 := by
  have heq : (normalized W e d).Equation 0 0 :=
    WeierstrassCurve.Affine.equation_zero.mpr (a6 W e d hP)
  have hn := WeierstrassCurve.Affine.equation_iff_nonsingular.mp heq
  have h := (WeierstrassCurve.Affine.nonsingular_zero.mp hn).2
  simpa only [a3 W e d hT, ne_eq, not_true_eq_false, false_or] using h

lemma point_neg (hP : W.Nonsingular e d) (hT : 2 * d + W.a₁ * e + W.a₃ = 0) :
    -(WeierstrassCurve.Affine.Point.some e d hP) =
      WeierstrassCurve.Affine.Point.some e d hP := by
  rw [WeierstrassCurve.Affine.Point.neg_some]
  have h : W.negY e d = d := by
    dsimp [WeierstrassCurve.Affine.negY]
    linear_combination -hT
  congr 1

/-- A nonzero rational two-torsion point of an elliptic curve can be put
in the form required by the genuine finite étale cover construction. -/
lemma normalized_cover_etale [W.IsElliptic] (h2 : (2 : K) ≠ 0)
    (hP : W.Equation e d) (hT : 2 * d + W.a₁ * e + W.a₃ = 0) :
    Algebra.Etale (ActualWeierstrassCover.Base (normalized W e d))
      (ActualWeierstrassCover.Cover (normalized W e d)) :=
  ActualWeierstrassCover.etale _ h2 (a1 W e d h2) (a3 W e d hT)
    (a6 W e d hP) (a4_ne_zero W e d hP hT)

end Iut.SourceFaithful.WeierstrassTwoTorsionNormalization
