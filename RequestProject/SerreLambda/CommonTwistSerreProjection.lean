module

public import RequestProject.SerreLambda.CommonTwistSerreTruncation
public import RequestProject.SerreLambda.SerreNatTruncationNaturality

/-! The actual common geometric projection is the canonical top-homology
projection followed by the proved original-target identification. Its left
and right squares are the already proved genuine homology sheaf squares. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory HomologicalComplex NumberField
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

omit hL' in
/-- The existing original geometric projection is its canonical homology
projection with the original, already normalized, homology isomorphism. -/
theorem s3bSerreTruncationToSingle_homology :
    serreNatTruncationToHomology
      (s3bDualSheafComplex (𝓞 K) C.dimension ((Scheme.Modules.pushforward C.embedding).obj L))
      C.codimension ≫
      (single (space (𝓞 K) C.dimension).Modules (ComplexShape.up ℤ) (C.codimension : ℤ)).map
        (s3bSerreHomologyIso C L hL).hom = s3bSerreTruncationToSingle C L hL := by
  exact serreNatTruncationToHomology_comp_single
    (s3bDualSheafComplex (𝓞 K) C.dimension ((Scheme.Modules.pushforward C.embedding).obj L))
    C.codimension
    (s3bDualSheafDifferential (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension)
    (s3bDualSheafComplex_d (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension)
    (s3bDualIncomingBoundary_comp (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension)
    (s3bSerreCycleMap C L hL) (s3bSerreBoundary_comp C L hL)
    (s3bSerreHomologyIso C L hL).hom (s3bSerreHomologyIso_cycle_projection C L hL)

/-- The genuine common smart-truncation projection to the original source's
independently defined target, concentrated in its actual codimension. -/
def arithmeticCommonTwistSerreToSingle :
    arithmeticCommonTwistSerreTruncation C L L' hL hL' f ⟶ s3bSerreSingleComplex C L hL :=
  serreNatTruncationToHomology (arithmeticCommonTwistDualComplex C L L' hL hL' f) C.codimension ≫
    (single (space (𝓞 K) C.dimension).Modules (ComplexShape.up ℤ) (C.codimension : ℤ)).map
      (arithmeticCommonTwistDualHomologyIso C L L' hL hL' f).hom

/-- The actual left smart-truncation square retains the original projection. -/
theorem arithmeticCommonTwistSerreToSingle_left :
    arithmeticCommonTwistSerreTruncationLeft C L L' hL hL' f ≫
      arithmeticCommonTwistSerreToSingle C L L' hL hL' f =
        s3bSerreTruncationToSingle C L hL := by
  change serreNatTruncationMap (commonTwistDualSheafLeft (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L)
      ((Scheme.Modules.pushforward C.embedding).obj L')
      ((Scheme.Modules.pushforward C.embedding).map f)) C.codimension ≫
    (serreNatTruncationToHomology _ C.codimension ≫ _) = _
  rw [← Category.assoc, serreNatTruncationToHomology_naturality, Category.assoc,
    ← Functor.map_comp, arithmeticCommonTwistDualHomologyIso_left]
  exact s3bSerreTruncationToSingle_homology C L hL

/-- The actual right square is exactly the independently defined target
morphism, now at the genuine smart-truncation chain-map level. -/
theorem arithmeticCommonTwistSerreToSingle_right :
    arithmeticCommonTwistSerreTruncationRight C L L' hL hL' f ≫
      arithmeticCommonTwistSerreToSingle C L L' hL hL' f =
        s3bSerreTruncationToSingle C L' hL' ≫
          (single (space (𝓞 K) C.dimension).Modules (ComplexShape.up ℤ) (C.codimension : ℤ)).map
            ((Scheme.Modules.pushforward C.embedding).map (arithmeticSerreTargetMap C hL hL' f)) := by
  change serreNatTruncationMap (commonTwistDualSheafRight (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L)
      ((Scheme.Modules.pushforward C.embedding).obj L')
      ((Scheme.Modules.pushforward C.embedding).map f)) C.codimension ≫
    (serreNatTruncationToHomology _ C.codimension ≫ _) = _
  rw [← Category.assoc, serreNatTruncationToHomology_naturality, Category.assoc,
    ← Functor.map_comp, arithmeticCommonTwistDualHomologyIso_right, Functor.map_comp,
    ← Category.assoc, s3bSerreTruncationToSingle_homology]

end Presented
end ArithCoh.SerreLambda
