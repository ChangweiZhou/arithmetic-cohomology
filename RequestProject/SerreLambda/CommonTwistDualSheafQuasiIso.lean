module

public import RequestProject.SerreLambda.CommonTwistDualAffineComparison
public import RequestProject.SerreLambda.CommonTwistDualTotalMaps
public import RequestProject.SerreLambda.SerreDualEvaluationExtension
public import RequestProject.SerreLambda.S3BSerreHomology

/-! The actual common left omega-dual sheaf map is a quasi-isomorphism,
proved on the genuine adapted affine basis. Its top homology therefore has
an actual isomorphism to the original independently defined Serre target,
through the original left map and original signed geometric homology map. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory HomologicalComplex Opposite NumberField
open ArithCoh.Projective ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.PNSerre
namespace ArithCoh.SerreLambda
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (L L' : C.X.Modules) (hL : LocallyRankOne L) (hL' : LocallyRankOne L') (f : L ⟶ L')
section Presented
variable [((Scheme.Modules.pushforward C.embedding).obj L).IsFinitePresentation]
include hL
variable [((Scheme.Modules.pushforward C.embedding).obj L').IsFinitePresentation]
include hL'
local instance (V : (space (𝓞 K) C.dimension).Opens) :
    Functor.Additive (C := (space (𝓞 K) C.dimension).Modules)
      (SheafOfModules.evaluation.{0} (space (𝓞 K) C.dimension).ringCatSheaf (op V)) where
  map_add := rfl
local instance (V : (space (𝓞 K) C.dimension).Opens) :
    (SheafOfModules.evaluation.{0} (space (𝓞 K) C.dimension).ringCatSheaf (op V)).Additive where
  map_add := rfl

/-- Extension and actual affine Hom comparison give the evaluated left
quasi-isomorphism on every member of the original adapted basis. -/
theorem arithmeticCommonTwistDualSheafLeftZ_evaluation_quasiIso
    (V : (space (𝓞 K) C.dimension).Opens) (hV : s3bSerreAdmissibleAffine C L hL V) :
    QuasiIso (((SheafOfModules.evaluation.{0} (space (𝓞 K) C.dimension).ringCatSheaf
      (op V)).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (commonTwistDualSheafLeftZ (𝓞 K) C.dimension
          ((Scheme.Modules.pushforward C.embedding).obj L)
          ((Scheme.Modules.pushforward C.embedding).obj L')
          ((Scheme.Modules.pushforward C.embedding).map f))) := by
  obtain ⟨a, ha⟩ := hV.2.1
  exact serreDualMapExtended_quasiIso
    (SheafOfModules.evaluation.{0} (space (𝓞 K) C.dimension).ringCatSheaf (op V))
    (commonTwistDualSheafLeft (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L)
      ((Scheme.Modules.pushforward C.embedding).obj L')
      ((Scheme.Modules.pushforward C.embedding).map f))
    (commonTwistDualSheafLeft_evaluation_quasiIso (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L)
      ((Scheme.Modules.pushforward C.embedding).obj L')
      ((Scheme.Modules.pushforward C.embedding).map f) V hV.1 a ha)

/-- The actual integer sheaf left map is a quasi-isomorphism, including
codimension zero and every untruncated dual degree. -/
theorem arithmeticCommonTwistDualSheafLeftZ_quasiIso :
    QuasiIso (commonTwistDualSheafLeftZ (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L)
      ((Scheme.Modules.pushforward C.embedding).obj L')
      ((Scheme.Modules.pushforward C.embedding).map f)) :=
  serreSheafMap_quasiIso_of_evaluation_on_basis
    (s3bSerreAdmissibleAffine_isBasis C L hL) _
    (arithmeticCommonTwistDualSheafLeftZ_evaluation_quasiIso C L L' hL hL' f)

/-- The original natural-degree dual sheaf comparison is consequently a
quasi-isomorphism, by faithfulness of the literal zero extension on homology. -/
theorem arithmeticCommonTwistDualSheafLeft_quasiIso :
    QuasiIso (commonTwistDualSheafLeft (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L)
      ((Scheme.Modules.pushforward C.embedding).obj L')
      ((Scheme.Modules.pushforward C.embedding).map f)) :=
  (HomologicalComplex.quasiIso_extendMap_iff _ _ _ ComplexShape.embeddingUpNat).1
    (arithmeticCommonTwistDualSheafLeftZ_quasiIso C L L' hL hL' f)

/-- The common top homology is identified through the actual left comparison
with the original independent target. This does not define the target map
of f; that map was constructed separately from inverse-line evaluation. -/
def arithmeticCommonTwistDualHomologyIso :
    (commonTwistDualSheafComplex (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L)
      ((Scheme.Modules.pushforward C.embedding).obj L')
      ((Scheme.Modules.pushforward C.embedding).map f)).homology C.codimension ≅
    (Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C L hL) := by
  letI := arithmeticCommonTwistDualSheafLeft_quasiIso C L L' hL hL' f
  exact (asIso (HomologicalComplex.homologyMap
    (commonTwistDualSheafLeft (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L)
      ((Scheme.Modules.pushforward C.embedding).obj L')
      ((Scheme.Modules.pushforward C.embedding).map f)) C.codimension)).symm ≪≫
        s3bSerreHomologyIso C L hL

/-- The original left homology square commutes as an actual sheaf equality. -/
theorem arithmeticCommonTwistDualHomologyIso_left :
    HomologicalComplex.homologyMap
      (commonTwistDualSheafLeft (𝓞 K) C.dimension
        ((Scheme.Modules.pushforward C.embedding).obj L)
        ((Scheme.Modules.pushforward C.embedding).obj L')
        ((Scheme.Modules.pushforward C.embedding).map f)) C.codimension ≫
      (arithmeticCommonTwistDualHomologyIso C L L' hL hL' f).hom =
        (s3bSerreHomologyIso C L hL).hom := by
  letI := arithmeticCommonTwistDualSheafLeft_quasiIso C L L' hL hL' f
  simp only [arithmeticCommonTwistDualHomologyIso, Iso.trans_hom, Iso.symm_hom,
    asIso_inv, IsIso.hom_inv_id_assoc]

end Presented
end ArithCoh.SerreLambda
