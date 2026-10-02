module

public import RequestProject.Round4E.ProjectiveCurve
public import RequestProject.Projective.P1Structure

/-!
# Canonical projective geometry comparison

The general projective-space definitions remain those of Round4E. The older P1
notations and Aristotle's P1 structure morphism agree definitionally with them.
These lemmas introduce no second projective-space construction. The independent
proper-curve adapter lives in `ProjectiveCurveAdapter`.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField

namespace ArithCoh.Projective
variable (R : Type) [CommRing R]

lemma grading_one_eq_p1 : grading R 1 = P1Geom.P1Grading R := rfl
lemma space_one_eq_p1 : space R 1 = P1Geom.P1Proj R := rfl
lemma standardOpen_zero_eq_p1 : standardOpen R 1 0 = P1Geom.U₀ R := rfl
lemma standardOpen_one_eq_p1 : standardOpen R 1 1 = P1Geom.U₁ R := rfl
lemma constants_one_eq_p1 : constants R 1 = P1Geom.constZero (R := R) := rfl
lemma structureMap_one_eq_p1 : structureMap R 1 = P1Geom.p1Struct R := rfl

end ArithCoh.Projective
