module

public import RequestProject.SerreLambda.ArithmeticOriginalTopExtCohomologyNaturality
public import RequestProject.SerreLambda.CommonCechH1Naturality

/-!
# Native derived H1 naturality of the original Yoneda top-Ext Serre target

Earlier work proved a commuting square on the ACTUAL two-term Cech
H1 quotient. This file closes the missing transport to the ORIGINAL
derived-functor sheaf cohomology HR, with its exact geometric map.

We use:
  * the old S4 `commonCechTruncationH1` map, constructed from the
    original projective ambient sheaf and closed immersion;
  * the new `commonCechTruncationH1_naturality` theorem, established
    from original Yoneda `cechClass_map`;
  * the actual top-Ext versus omegaAdj chain-map naturality.
Thus the H1 comparison is not only a bijection of quotient
modules: it is NATURAL for every original sheaf morphism
L -> L', with the genuine derived-cohomology action on both
the omegaAdj and original top-Ext coefficient sheaves.

Crucially no quotient by torsion or separately chosen H1 map occurs.
This is a fixed-embedding algebraic result; it is NOT GAGA or
a comparison of the Grothendieck residue with analytic integration.
No compilation or axiom audit was executed.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh

namespace ArithCoh.SerreLambda

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  {L L' : C.X.Modules}
  (hL : LocallyRankOne L) (hL' : LocallyRankOne L')
  (f : L ⟶ L')

/-- An actual NATURALITY SQUARE IN DERIVED SHEAF H1 for the
original top-Ext/omegaAdj comparison. Every arrow is the
native sheaf-cohomology action of an original O_X-module map,
not a supplied abstract vector-space isomorphism. -/
theorem arithmeticOriginalTopExtSerreSheafH1Equiv_naturality
    (x : HR (baseHom C.f) (arithmeticSerreTarget C L' hL') 1) :
    arithmeticOriginalTopExtSerreSheafH1Equiv C L hL
      (ArithCoh.TwistGeneration.cohomologyLinearMap (baseHom C.f)
        (arithmeticSerreTargetMap C hL hL' f) 1 x) =
    ArithCoh.TwistGeneration.cohomologyLinearMap (baseHom C.f)
      (arithmeticOriginalTopExtSerreTargetMap C hL hL' f) 1
      (arithmeticOriginalTopExtSerreSheafH1Equiv C L' hL' x) := by
  let S' := arithmeticSerreTarget C L' hL'
  let S := arithmeticSerreTarget C L hL
  let T' := arithmeticOriginalTopExtSerreTarget C hL'
  let T := arithmeticOriginalTopExtSerreTarget C hL
  let hS' := arithmeticSerreTarget_locallyRankOne C L' hL'
  let hS := arithmeticSerreTarget_locallyRankOne C L hL
  let hT' := arithmeticOriginalTopExtSerreTarget_locallyRankOne C hL'
  let hT := arithmeticOriginalTopExtSerreTarget_locallyRankOne C hL
  let y := (commonCechTruncationH1 C.toProjectiveFlatRelativeCurve
    S' hS').symm x
  have hx : commonCechTruncationH1 C.toProjectiveFlatRelativeCurve S' hS' y = x :=
    LinearEquiv.apply_symm_apply x
  have hSource := commonCechTruncationH1_naturality
    C.toProjectiveFlatRelativeCurve
    (arithmeticSerreTargetMap C hL hL' f)
    hS' hS y
  have hTarget := commonCechTruncationH1_naturality
    C.toProjectiveFlatRelativeCurve
    (arithmeticOriginalTopExtSerreTargetMap C hL hL' f)
    hT' hT
    (arithmeticOriginalTopExtSerreCechH1Equiv C L' hL' y)
  have hCech := arithmeticOriginalTopExtSerreCechH1Equiv_naturality
    C L hL hL' f y
  calc
    _ = commonCechTruncationH1 C.toProjectiveFlatRelativeCurve T hT
          (arithmeticOriginalTopExtSerreCechH1Equiv C L hL
            ((commonCechTruncationMap C.toProjectiveFlatRelativeCurve
              (arithmeticSerreTargetMap C hL hL' f)).H1map y)) := by
      change commonCechTruncationH1 C.toProjectiveFlatRelativeCurve T hT
        (arithmeticOriginalTopExtSerreCechH1Equiv C L hL
          ((commonCechTruncationH1 C.toProjectiveFlatRelativeCurve S hS).symm
            (ArithCoh.TwistGeneration.cohomologyLinearMap (baseHom C.f)
              (arithmeticSerreTargetMap C hL hL' f) 1 x))) = _
      rw [← hx, ← hSource, LinearEquiv.symm_apply_apply]
    _ = commonCechTruncationH1 C.toProjectiveFlatRelativeCurve T hT
          ((commonCechTruncationMap C.toProjectiveFlatRelativeCurve
            (arithmeticOriginalTopExtSerreTargetMap C hL hL' f)).H1map
              (arithmeticOriginalTopExtSerreCechH1Equiv C L' hL' y)) :=
      congrArg _ hCech
    _ = _ := by
      rw [hTarget]
      change ArithCoh.TwistGeneration.cohomologyLinearMap (baseHom C.f)
        (arithmeticOriginalTopExtSerreTargetMap C hL hL' f) 1
        (commonCechTruncationH1 C.toProjectiveFlatRelativeCurve T' hT'
          (arithmeticOriginalTopExtSerreCechH1Equiv C L' hL' y)) = _
      rw [show y = (commonCechTruncationH1 C.toProjectiveFlatRelativeCurve
        S' hS').symm x from rfl]
      rfl

end ArithCoh.SerreLambda
