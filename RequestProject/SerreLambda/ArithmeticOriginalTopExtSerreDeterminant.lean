module

public import RequestProject.SerreLambda.ArithmeticOriginalTopExtSerreTarget
public import RequestProject.SerreLambda.ArithmeticSerreCanonical

/-!
# Actual S4/S6 geometric residue trace on the original top-Ext coefficient target

The original S6 `SERRE_lambda C L hL` is an integral O_K-linear
equivalence on the ORIGINAL two-term Čech determinant lines, with
the chosen-embedding geometric trace and checked model-comparison
machinery. The previous module constructs for EVERY original
invertible coefficient sheaf `L` an actual coefficient-sheaf
isomorphism:
  (omegaAdj C) ⊗ L^{-1}
       ≅
  (originalTopExtDescent C ⊗ pullback O(-N-1)) ⊗ L^{-1}.

We now APPLY the existing genuine determinant/cohomology map
`arithmeticLambdaIsoMap` to this very sheaf isomorphism, on the
project's original finite Čech model. Compose with the original
geometric trace map. The result is an actual INTEGRAL equivalence
`det Rf_*L ≃ det Rf_*(Ext-adjunction⊗L^{-1})`, for all L.

This is stronger than the previous unit-only specialization:
there are no free comparison scalars, no additional duality/trace
hypothesis, no generic basis replacement and no Picard class
substitution. The exact same S6 map is used, simply transported
through the genuine original Yoneda Ext coefficient sheaf.

Still open: the absolute intrinsic Grothendieck trace/embedding
independence, the canonical general-genus Mumford section and orders,
and actual metric comparison. Source candidate, not Lean-verified.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.SerreLambda

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (L : C.X.Modules) (hL : LocallyRankOne L)

/-- The actual S4/S6 arithmetic determinant line of cohomology of
the ORIGINAL Ext-adjunction Serre coefficient sheaf (for arbitrary L). -/
abbrev arithmeticOriginalTopExtSerreLambdaLine :=
  arithmeticLambdaLine C
    (arithmeticOriginalTopExtSerreTarget C hL)
    (arithmeticOriginalTopExtSerreTarget_locallyRankOne C hL)

/-- The concrete original S4 finite-Čech comparison of the
actual old Serre coefficient sheaf and the original Yoneda top-Ext
coefficient sheaf. This is a map of the genuine retained two-term
cochain complexes, with their ACTUAL DIFFERENTIALS, induced by
the already constructed O_X-module SHEAF isomorphism. -/
def arithmeticOriginalTopExtSerreCechComparison :=
  commonCechTruncationMap C.toProjectiveFlatRelativeCurve
    (arithmeticOriginalTopExtSerreTargetIso C hL).hom

/-- The actual original cochain map is a QUASI-ISOMORPHISM, because
the original sheaf map is an actual isomorphism and the S4
comparison was constructed on the full retained Čech complexes.
It is not merely an abstract rank equality or a supplied H0/H1
identification. -/
theorem arithmeticOriginalTopExtSerreCechComparison_isQuasiIso :
    IsQuasiIso (arithmeticOriginalTopExtSerreCechComparison C L hL) :=
  commonCechTruncationMap_isQuasiIso C.toProjectiveFlatRelativeCurve
    (arithmeticOriginalTopExtSerreTargetIso C hL)

/-- The actual inverse map on the SAME retained S4 two-term
Čech complex, induced by the inverse of the original sheaf-level
Yoneda Ext comparison; it is not chosen independently on H0/H1. -/
def arithmeticOriginalTopExtSerreCechComparisonInverse :=
  commonCechTruncationMap C.toProjectiveFlatRelativeCurve
    (arithmeticOriginalTopExtSerreTargetIso C hL).inv

/-- Strict LEFT INVERSE on the original coefficient Čech complex,
including all actual degree-zero and degree-one terms and their
differential. No homology/trace assumption. -/
theorem arithmeticOriginalTopExtSerreCechComparison_leftInverse :
    (arithmeticOriginalTopExtSerreCechComparisonInverse C L hL).comp
      (arithmeticOriginalTopExtSerreCechComparison C L hL) =
      TwoTermHom.id (commonCechTruncation C.toProjectiveFlatRelativeCurve
        (arithmeticSerreTarget C L hL)) := by
  change (commonCechTruncationMap C.toProjectiveFlatRelativeCurve
      (arithmeticOriginalTopExtSerreTargetIso C hL).inv).comp
    (commonCechTruncationMap C.toProjectiveFlatRelativeCurve
      (arithmeticOriginalTopExtSerreTargetIso C hL).hom) = _
  rw [← commonCechTruncationMap_comp,
    (arithmeticOriginalTopExtSerreTargetIso C hL).hom_inv_id,
    commonCechTruncationMap_id]

/-- Strict RIGHT INVERSE on the original top-Ext coefficient Čech
complex. The pair of inverses gives a genuine chain-level
isomorphism BEFORE passing to H0, H1 or integral determinants. -/
theorem arithmeticOriginalTopExtSerreCechComparison_rightInverse :
    (arithmeticOriginalTopExtSerreCechComparison C L hL).comp
      (arithmeticOriginalTopExtSerreCechComparisonInverse C L hL) =
      TwoTermHom.id (commonCechTruncation C.toProjectiveFlatRelativeCurve
        (arithmeticOriginalTopExtSerreTarget C hL)) := by
  change (commonCechTruncationMap C.toProjectiveFlatRelativeCurve
      (arithmeticOriginalTopExtSerreTargetIso C hL).hom).comp
    (commonCechTruncationMap C.toProjectiveFlatRelativeCurve
      (arithmeticOriginalTopExtSerreTargetIso C hL).inv) = _
  rw [← commonCechTruncationMap_comp,
    (arithmeticOriginalTopExtSerreTargetIso C hL).inv_hom_id,
    commonCechTruncationMap_id]

/-- Naturality on the ACTUAL retained degree-zero/degree-one
Čech chain maps. This is a commuting square of literal
`TwoTermHom` objects, not only a generic determinant equality:
the original Yoneda-Ext target comparison intertwines the two
contravariant maps of coefficient SHEAVES before cohomology.

Consequently the SAME original H0 and H1 classes, including the
full cycle/boundary quotient, are transported coherently.
The proof composes the existing functorial original Čech maps
and uses the exact sheaf-level naturality established in the
previous module; no new comparison-square premise is supplied. -/
theorem arithmeticOriginalTopExtSerreCechComparison_naturality
    {L' : C.X.Modules} (hL' : LocallyRankOne L')
    (f : L ⟶ L') :
    (commonCechTruncationMap C.toProjectiveFlatRelativeCurve
      (arithmeticOriginalTopExtSerreTargetMap C hL hL' f)).comp
      (arithmeticOriginalTopExtSerreCechComparison C L' hL') =
    (arithmeticOriginalTopExtSerreCechComparison C L hL).comp
      (commonCechTruncationMap C.toProjectiveFlatRelativeCurve
        (arithmeticSerreTargetMap C hL hL' f)) := by
  calc
    _ = commonCechTruncationMap C.toProjectiveFlatRelativeCurve
          ((arithmeticOriginalTopExtSerreTargetIso C hL').hom ≫
            arithmeticOriginalTopExtSerreTargetMap C hL hL' f) :=
      (commonCechTruncationMap_comp C.toProjectiveFlatRelativeCurve
        (arithmeticOriginalTopExtSerreTargetIso C hL').hom
        (arithmeticOriginalTopExtSerreTargetMap C hL hL' f)).symm
    _ = commonCechTruncationMap C.toProjectiveFlatRelativeCurve
          (arithmeticSerreTargetMap C hL hL' f ≫
            (arithmeticOriginalTopExtSerreTargetIso C hL).hom) := by
      rw [arithmeticOriginalTopExtSerreTargetIso_naturality C hL hL' f]
    _ = _ :=
      commonCechTruncationMap_comp C.toProjectiveFlatRelativeCurve
        (arithmeticSerreTargetMap C hL hL' f)
        (arithmeticOriginalTopExtSerreTargetIso C hL).hom

/-- Actual integral determinant transport of the original geometric
S6 Serre coefficient line to the original top-Ext coefficient line.
The map is induced by the original sheaf isomorphism, not by a chosen
generic-fibre determinant or a class equality. -/
def arithmeticOriginalTopExtSerreLambdaTransport :
    arithmeticLambdaLine C (arithmeticSerreTarget C L hL)
      (arithmeticSerreTarget_locallyRankOne C L hL) ≃ₗ[𝓞 K]
        arithmeticOriginalTopExtSerreLambdaLine C L hL :=
  arithmeticLambdaIsoMap C
    (arithmeticSerreTarget_locallyRankOne C L hL)
    (arithmeticOriginalTopExtSerreTarget_locallyRankOne C hL)
    (arithmeticOriginalTopExtSerreTargetIso C hL)

/-- The integral target transport is literally the determinant
of the explicit ORIGINAL Čech map between the two coefficient sheaves,
not a second freely normalized equivalence of line lattices.

All four determinant lattices and the map of their original two-term
complexes are those of the actual S4 finite-projective models. -/
theorem arithmeticOriginalTopExtSerreLambdaTransport_eq_CechDeterminant :
    let M := commonCechFiniteModel C.toProjectiveFlatRelativeCurve
      (arithmeticSerreTarget C L hL)
      (arithmeticSerreTarget_locallyRankOne C L hL)
    let N := commonCechFiniteModel C.toProjectiveFlatRelativeCurve
      (arithmeticOriginalTopExtSerreTarget C hL)
      (arithmeticOriginalTopExtSerreTarget_locallyRankOne C hL)
    arithmeticOriginalTopExtSerreLambdaTransport C L hL =
      modelDeterminantAlong M N
        (integralDeterminantData (𝓞 K) K M.P0)
        (integralDeterminantData (𝓞 K) K M.P1)
        (integralDeterminantData (𝓞 K) K N.P0)
        (integralDeterminantData (𝓞 K) K N.P1)
        (arithmeticOriginalTopExtSerreCechComparison C L hL)
        (arithmeticOriginalTopExtSerreCechComparison_isQuasiIso C L hL) := by
  rfl

/-- The real original geometric residue-trace Serre equivalence,
followed by the actual original top-Ext SHEAF determinant map:
  det Rf_* L  ≃ det Rf_* (ExtAdj ⊗ L^{-1}).

The underlying source/target are exactly those of the original
S4/S6 construction. Neither a unit scalar nor an abstract trace
map is introduced. -/
def SERRE_lambda_originalTopExt :
    arithmeticLambdaLine C L hL ≃ₗ[𝓞 K]
      arithmeticOriginalTopExtSerreLambdaLine C L hL :=
  (SERRE_lambda C L hL).trans
    (arithmeticOriginalTopExtSerreLambdaTransport C L hL)

/-- The normalized original top-Ext Serre equivalence is LITERALLY
the old S6 trace followed by its genuine geometric SHEAF transport. -/
@[simp] theorem SERRE_lambda_originalTopExt_eq :
    SERRE_lambda_originalTopExt C L hL =
      (SERRE_lambda C L hL).trans
        (arithmeticOriginalTopExtSerreLambdaTransport C L hL) := rfl

/-- This map is a genuine BIJECTION OF INTEGRAL determinant modules
over O_K; it does not require a further `hIntegral` hypothesis. -/
theorem SERRE_lambda_originalTopExt_bijective :
    Function.Bijective (SERRE_lambda_originalTopExt C L hL) :=
  (SERRE_lambda_originalTopExt C L hL).bijective

/-- The exact inverse on the original integral Hodge determinant:
the new top-Ext carrier introduces no second normalization. -/
@[simp] theorem SERRE_lambda_originalTopExt_symm_apply
    (x : arithmeticLambdaLine C L hL) :
    (SERRE_lambda_originalTopExt C L hL).symm
      (SERRE_lambda_originalTopExt C L hL x) = x :=
  (SERRE_lambda_originalTopExt C L hL).symm_apply_apply x

/-- The same ORIGINAL S6 map is recovered by its independently
recomputed geometric trace at the genuine original finite models.
This is an equality of actual integral determinant equivalences,
not an assertion about a new chosen abstract Serre pairing. -/
theorem SERRE_lambda_originalTopExt_eq_recomputed_geometric :
    SERRE_lambda_originalTopExt C L hL =
      (arithmeticSerreLambdaGeometricOnModels C L hL
        (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL)
        (arithmeticSerreTargetFiniteModel C L hL)
        (integralDeterminantData (𝓞 K) K
          (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P0)
        (integralDeterminantData (𝓞 K) K
          (commonCechFiniteModel C.toProjectiveFlatRelativeCurve L hL).P1)
        (integralDeterminantData (𝓞 K) K
          (arithmeticSerreTargetFiniteModel C L hL).P0)
        (integralDeterminantData (𝓞 K) K
          (arithmeticSerreTargetFiniteModel C L hL).P1)).trans
        (arithmeticOriginalTopExtSerreLambdaTransport C L hL) := by
  rw [SERRE_lambda_originalTopExt_eq,
    SERRE_lambda_eq_recomputed_geometric]


/-- Cover-independence endpoint for the SAME original Yoneda Ext
coefficient target. The old canonical S6 trace is reconstructed
from the original arbitrary-cover finite-model family; transporting
by the original Ext sheaf equivalence changes no residue normalization.
The anchor models here are genuine Čech models of C.X. -/
theorem SERRE_lambda_originalTopExt_eq_cover_family :
    SERRE_lambda_originalTopExt C L hL =
      (arithmeticSerreLambdaOnCovers C L hL
        (arithmeticSerreSourceAnchorModel C L hL)
        (arithmeticSerreTargetAnchorModel C L hL)
        (integralDeterminantData (𝓞 K) K
          (arithmeticSerreSourceAnchorModel C L hL).P0)
        (integralDeterminantData (𝓞 K) K
          (arithmeticSerreSourceAnchorModel C L hL).P1)
        (integralDeterminantData (𝓞 K) K
          (arithmeticSerreTargetAnchorModel C L hL).P0)
        (integralDeterminantData (𝓞 K) K
          (arithmeticSerreTargetAnchorModel C L hL).P1)).trans
        (arithmeticOriginalTopExtSerreLambdaTransport C L hL) := by
  rw [SERRE_lambda_originalTopExt_eq, SERRE_lambda_eq_cover_family]


end ArithCoh.SerreLambda
