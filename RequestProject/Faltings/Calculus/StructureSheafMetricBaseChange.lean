module

public import RequestProject.Faltings.Calculus.StructureSheafUnitMetric

/-!
# Faltings 1984 §2–3: naturality of the actual canonical metric on O_X

For the genuine global regular functions on a scheme X and an actual
complex-valued scheme point p : Spec ℂ ⟶ X, the canonical squared norm
is |ev_p(s)|². The original structure-sheaf morphism f.appTop computes
pullback of a function under f : X ⟶ Y.

This file proves the metric's multiplicativity, vanishing criterion and
geometric base-change compatibility from the original scheme morphisms,
with no free metric, arbitrary bundle isometry or analytic hypotheses.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace ArithCoh.Faltings.Calculus

/-- Evaluation of a genuine pulled-back regular function is evaluation at
the image complex point. This is the original scheme-level pullback. -/
theorem structureSheafComplexPointEvaluation_comp
    {X Y : Scheme.{0}} (f : X ⟶ Y)
    (p : Spec (CommRingCat.of ℂ) ⟶ X)
    (s : Y.ringCatSheaf.val.obj (Opposite.op (⊤ : Y.Opens))) :
    structureSheafComplexPointEvaluation (p ≫ f) s =
      structureSheafComplexPointEvaluation p (f.appTop.hom s) := by
  rfl

/-- Canonical fibre squared norm respects products of genuine global
regular functions on the arithmetic/complex scheme. -/
theorem structureSheafComplexPointNormSq_mul
    {X : Scheme.{0}} (p : Spec (CommRingCat.of ℂ) ⟶ X)
    (s t : X.ringCatSheaf.val.obj (Opposite.op (⊤ : X.Opens))) :
    Complex.normSq (structureSheafComplexPointEvaluation p (s * t)) =
      Complex.normSq (structureSheafComplexPointEvaluation p s) *
      Complex.normSq (structureSheafComplexPointEvaluation p t) := by
  rw [map_mul, Complex.normSq_mul]

/-- Vanishing of the squared canonical metric is precisely vanishing
of the original regular function at that actual complex point. -/
theorem structureSheafComplexPointNormSq_eq_zero_iff
    {X : Scheme.{0}} (p : Spec (CommRingCat.of ℂ) ⟶ X)
    (s : X.ringCatSheaf.val.obj (Opposite.op (⊤ : X.Opens))) :
    Complex.normSq (structureSheafComplexPointEvaluation p s) = 0 ↔
      structureSheafComplexPointEvaluation p s = 0 := by
  exact Complex.normSq_eq_zero

/-- Faltings §2: the canonical metric on the structure sheaf is
preserved under genuine pullback along a scheme morphism. The point
on the target is p ≫ f; the section is pulled back by f.appTop. -/
theorem structureSheafComplexPointNormSq_pullback
    {X Y : Scheme.{0}} (f : X ⟶ Y)
    (p : Spec (CommRingCat.of ℂ) ⟶ X)
    (s : Y.ringCatSheaf.val.obj (Opposite.op (⊤ : Y.Opens))) :
    Complex.normSq (structureSheafComplexPointEvaluation p (f.appTop.hom s)) =
      Complex.normSq (structureSheafComplexPointEvaluation (p ≫ f) s) := by
  exact congrArg Complex.normSq
    (structureSheafComplexPointEvaluation_comp f p s).symm

end ArithCoh.Faltings.Calculus
