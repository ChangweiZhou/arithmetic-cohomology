module

public import RequestProject.RelativeCanonical.ArithmeticExtAdjunctionBridge
public import RequestProject.RelativeCanonical.ArithmeticAdjunctionActualTopDifferentials

/-!
# Original Yoneda fundamental class, intrinsic conormal wedge and ambient top forms

Three independently constructed geometric objects now meet without a
postulated isomorphism:

  (1) The original rank-c conormal SHEAF I/I², and the sheafification of
      its actual top exterior presheaf (not a new determinant model).
  (2) The original, signed top Yoneda-Ext descent of the regular
      immersion, with its equation-change determinant and actual
      affine restriction law.
  (3) The original projective ambient top relative Kähler
      DIFFERENTIALS, identified with O(-N-1) by the actual signed
      coordinate-wedge comparison.

The existing project-native producers give a canonical evaluation of
(1) against (2) to the true O_X sheaf, and an actual sheaf iso from
(2) tensored with the original pullback of (3) to the ORIGINAL global
omegaAdj. This is a sheaf-level extension of the normalized local
Koszul/Yoneda fundamental class; both normal/exterior conventions
are determined by the original equation wedge, not an arbitrary unit.

IMPORTANT: this is still the embedded lci adjunction line for the
FIXED arithmetic curve and FIXED embedding. We do NOT infer
Grothendieck dualizing/trace independence across embeddings.
No general Mumford isomorphism, single canonical section, local
orders, GAGA trace or metric comparison is claimed.

SOURCE CANDIDATE ONLY: no Lean/Lake, Actions or axiom audit run.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField

namespace ArithCoh.RelativeCanonical

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)

/-- The original top Yoneda-Ext line is the EVALUATION DUAL of the
INTRINSIC top exterior SHEAF of the original conormal.
The first comparison is the original equation-wedge-normalized
exterior realization; the second is the actual global Yoneda
Ext-vs-normal-determinant map followed by determinant evaluation.

No chosen fractional ideal, abstract rank-one module or scalar is
introduced. This is an isomorphism of true module sheaves. -/
def arithmeticIntrinsicConormalYonedaEvaluation :
    sheafTensor
      ((PresheafOfModules.sheafification (𝟙 C.X.ringCatSheaf.val)).obj
        ((Scheme.Modules.presheafExteriorPower C.X C.codimension).obj
          (immersionConormalSheaf C.embedding).val))
      (arithmeticOriginalTopExtDescent C) ≅
        SheafOfModules.unit C.X.ringCatSheaf :=
  sheafTensorIso (arithmeticConormalIntrinsicExteriorIso C)
      (Iso.refl (arithmeticOriginalTopExtDescent C)) ≪≫
    arithmeticOriginalTopExtConormalEvaluation C

/-- The opposite order uses the ORIGINAL reverse exterior/normal
determinant convention from the same equation frames; it is not
a newly chosen independent duality or a second trace constant. -/
def arithmeticYonedaIntrinsicConormalEvaluation :
    sheafTensor (arithmeticOriginalTopExtDescent C)
      ((PresheafOfModules.sheafification (𝟙 C.X.ringCatSheaf.val)).obj
        ((Scheme.Modules.presheafExteriorPower C.X C.codimension).obj
          (immersionConormalSheaf C.embedding).val)) ≅
        SheafOfModules.unit C.X.ringCatSheaf :=
  sheafTensorIso (Iso.refl (arithmeticOriginalTopExtDescent C))
      (arithmeticConormalIntrinsicExteriorIso C) ≪≫
    arithmeticOriginalTopExtConormalEvaluationReverse C

/-- Pull back the actual TOP KÄHLER DIFFERENTIAL SHEAF of the original
ambient projective space, and tensor it with the original global
Yoneda-Ext fundamental-class line. Its canonical comparison with
the top-Ext adjunction uses the project's already proved signed
projective top differential/omegaPN isomorphism. -/
def arithmeticOriginalTopExtActualTopDifferentialsIso :
    sheafTensor (arithmeticOriginalTopExtDescent C)
      ((Scheme.Modules.pullback C.embedding).obj
        ((ArithCoh.Projective.structureMap (𝓞 K) C.dimension).topDifferentials
          C.dimension)) ≅
      arithmeticOriginalTopExtAdjunction C :=
  sheafTensorIso (Iso.refl (arithmeticOriginalTopExtDescent C))
    ((Scheme.Modules.pullback C.embedding).mapIso
      (projectiveAmbientTopDifferentialsCanonicalIso (𝓞 K) C.dimension))

/-- Global ORIGINAL geometric lci adjunction through two genuinely
distinct constructors:
  top Yoneda-Ext of the defining equations ⊗ original top
  Kähler forms of the ACTUAL ambient projective space
         ≅ omegaAdj C.

The arrow is constructed, not supplied as a new `hAdjunction`.
It does NOT yet identify the target with intrinsic relative
Grothendieck duality nor prove embedding independence. -/
def arithmeticOriginalYonedaProjectiveAdjunctionIso :
    sheafTensor (arithmeticOriginalTopExtDescent C)
      ((Scheme.Modules.pullback C.embedding).obj
        ((ArithCoh.Projective.structureMap (𝓞 K) C.dimension).topDifferentials
          C.dimension)) ≅
      omegaAdj C :=
  arithmeticOriginalTopExtActualTopDifferentialsIso C ≪≫
    arithmeticOriginalTopExtAdjunctionIso C

end ArithCoh.RelativeCanonical
