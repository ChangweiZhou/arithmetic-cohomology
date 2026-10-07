module

public import RequestProject.SerreLambda.CommonTwistDualAffineComparison
public import RequestProject.SerreLambda.S3BSerreAffineExtNormalization

/-! On actual affine section homology, the common dual right map is exactly
the independently constructed target map. The common target identification
is through the actual left comparison, whose affine quasi-isomorphism was
proved from the original projective resolutions. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory HomologicalComplex Opposite NumberField
open ArithCoh.Projective ArithCoh.PNSerre ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.SerreLambda
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (L L' : C.X.Modules) (hL : LocallyRankOne L) (hL' : LocallyRankOne L') (f : L ⟶ L')
section Presented
variable [((Scheme.Modules.pushforward C.embedding).obj L).IsFinitePresentation]
include hL
variable [((Scheme.Modules.pushforward C.embedding).obj L').IsFinitePresentation]
include hL'

/-- The actual common affine homology is identified with original target
sections by the genuine left map and the original affine homology iso. -/
def arithmeticCommonTwistDualAffineHomologyIso (hL' : LocallyRankOne L') (f : L ⟶ L')
    {V : (space (𝓞 K) C.dimension).Opens} (d : SerreAffineFrameData C L hL V) :
    ((((SheafOfModules.evaluation (space (𝓞 K) C.dimension).ringCatSheaf (op V)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (commonTwistDualSheafComplex (𝓞 K) C.dimension
        ((Scheme.Modules.pushforward C.embedding).obj L)
        ((Scheme.Modules.pushforward C.embedding).obj L')
        ((Scheme.Modules.pushforward C.embedding).map f))).homology C.codimension) ≅
      ModuleCat.of Γ(space (𝓞 K) C.dimension, V)
        Γ((Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C L hL), V) := by
  letI := commonTwistDualSheafLeft_evaluation_quasiIso (𝓞 K) C.dimension
    ((Scheme.Modules.pushforward C.embedding).obj L)
    ((Scheme.Modules.pushforward C.embedding).obj L')
    ((Scheme.Modules.pushforward C.embedding).map f) V d.affine d.index.2.1 d.omega
  exact (asIso (HomologicalComplex.homologyMap
    (((SheafOfModules.evaluation (space (𝓞 K) C.dimension).ringCatSheaf (op V)).mapHomologicalComplex
      (ComplexShape.up ℕ)).map (commonTwistDualSheafLeft (𝓞 K) C.dimension
        ((Scheme.Modules.pushforward C.embedding).obj L)
        ((Scheme.Modules.pushforward C.embedding).obj L')
        ((Scheme.Modules.pushforward C.embedding).map f))) C.codimension)).symm ≪≫
          s3bSerreAffineHomologyIso C L hL V d.affine

/-- The actual affine common dual roof has the prescribed geometric target
morphism, with its original frame scalar and full Ext class. -/
theorem arithmeticCommonTwistDualAffineHomologyIso_right
    {V : (space (𝓞 K) C.dimension).Opens}
    (d : SerreAffineFrameData C L hL V) (d' : SerreAffineFrameData C L' hL' V)
    (hj : d.index.1 = d'.index.1) (ha : d.index.2.1 = d'.index.2.1)
    (z : (s3bDualSheafSectionComplex (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L') V).homology C.codimension) :
    (arithmeticCommonTwistDualAffineHomologyIso C L L' hL hL' f d).hom
      (HomologicalComplex.homologyMap
        (((SheafOfModules.evaluation (space (𝓞 K) C.dimension).ringCatSheaf (op V)).mapHomologicalComplex
          (ComplexShape.up ℕ)).map (commonTwistDualSheafRight (𝓞 K) C.dimension
            ((Scheme.Modules.pushforward C.embedding).obj L)
            ((Scheme.Modules.pushforward C.embedding).obj L')
            ((Scheme.Modules.pushforward C.embedding).map f))) C.codimension z) =
      ((Scheme.Modules.pushforward C.embedding).map (arithmeticSerreTargetMap C hL hL' f)).app V
        ((s3bSerreAffineHomologyIso C L' hL' V d'.affine).hom z) := by
  let F := (Scheme.Modules.pushforward C.embedding).obj L
  let G := (Scheme.Modules.pushforward C.embedding).obj L'
  let u := (Scheme.Modules.pushforward C.embedding).map f
  let E := SheafOfModules.evaluation (space (𝓞 K) C.dimension).ringCatSheaf (op V)
  let l := (E.mapHomologicalComplex (ComplexShape.up ℕ)).map
    (commonTwistDualSheafLeft (𝓞 K) C.dimension F G u)
  let r := (E.mapHomologicalComplex (ComplexShape.up ℕ)).map
    (commonTwistDualSheafRight (𝓞 K) C.dimension F G u)
  letI := commonTwistDualSheafLeft_evaluation_quasiIso (𝓞 K) C.dimension F G u
    V d.affine d.index.2.1 d.omega
  let e := asIso (HomologicalComplex.homologyMap l C.codimension)
  let y := e.inv (HomologicalComplex.homologyMap r C.codimension z)
  have hy : HomologicalComplex.homologyMap l C.codimension y =
      HomologicalComplex.homologyMap r C.codimension z := by
    exact congrArg (fun u => u (HomologicalComplex.homologyMap r C.codimension z)) e.inv_hom_id
  have hext : s3bDualSheafSectionExtEquiv (𝓞 K) C.dimension F V d.affine
      d.index.2.1 d.omega C.codimension y =
      (CategoryTheory.Abelian.Ext.mk₀ (s3bAffineSectionMap V u)).comp
        (s3bDualSheafSectionExtEquiv (𝓞 K) C.dimension G V d.affine
          d.index.2.1 d.omega C.codimension z) (zero_add C.codimension) := by
    rw [← commonTwistDualSheafLeft_homology_ext (𝓞 K) C.dimension F G u
      V d.affine d.index.2.1 d.omega C.codimension y, hy]
    exact commonTwistDualSheafRight_homology_ext (𝓞 K) C.dimension F G u
      V d.affine d.index.2.1 d.omega C.codimension z
  change (s3bSerreAffineHomologyIso C L hL V d.affine).hom y = _
  rw [s3bSerreAffineHomologyIso_ext_normalization C L hL d y, hext]
  have hn := serreExtTargetSection_source_naturality C hL hL' f d d' hj ha
    (s3bDualSheafSectionExtEquiv (𝓞 K) C.dimension G V d.affine
      d.index.2.1 d.omega C.codimension z)
  exact hn.trans (congrArg
    (((Scheme.Modules.pushforward C.embedding).map (arithmeticSerreTargetMap C hL hL' f)).app V)
    (by
      simpa only [← ha] using
        (s3bSerreAffineHomologyIso_ext_normalization C L' hL' d' z).symm))

end Presented
end ArithCoh.SerreLambda
