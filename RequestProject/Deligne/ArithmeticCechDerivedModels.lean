import RequestProject.Deligne.ArithmeticCechDerivedObject

/-! Canonical model comparison over the SAME actual full ambient Cech complex.
Every leg is its actual model-to-full chain map. Thus the derived comparison
is characterized over this fixed target, not reconstructed from H0/H1.
Changing the underlying cover/embedding or passing to a normalized determinant
functor remains a separate obligation. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
namespace ArithCoh.Deligne
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)
local instance : HasDerivedCategory (ModuleCat.{0} (𝓞 K)) :=
  HasDerivedCategory.standard _

/-- An arbitrary actual finite projective model of this SAME smart truncation. -/
def arithmeticModelToCechDerivedIso
    (M : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L)) :
    DerivedCategory.Q.obj ((twoTermCochain M.d).extend ComplexShape.embeddingUpNat) ≅
      arithmeticCechDerivedObject C L := by
  letI := commonCechModelToFullZ_quasiIso C L hL M
  exact asIso (DerivedCategory.Q.map (commonCechModelToFullZ C L M))

/-- Compare models through their actual maps to the SAME full complex. -/
def arithmeticCechDerivedModelComparison
    (M N : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L)) :=
  arithmeticModelToCechDerivedIso C L hL M ≪≫
    (arithmeticModelToCechDerivedIso C L hL N).symm

/-- The triangle commutes with the specified model-to-full maps. -/
theorem arithmeticCechDerivedModelComparison_triangle
    (M N : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L)) :
    (arithmeticCechDerivedModelComparison C L hL M N).hom ≫
      (arithmeticModelToCechDerivedIso C L hL N).hom =
        (arithmeticModelToCechDerivedIso C L hL M).hom := by
  simp [arithmeticCechDerivedModelComparison]

/-- This derived comparison is uniquely determined by that actual triangle. -/
theorem arithmeticCechDerivedModelComparison_unique
    (M N : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L))
    (f : DerivedCategory.Q.obj ((twoTermCochain M.d).extend ComplexShape.embeddingUpNat) ⟶
      DerivedCategory.Q.obj ((twoTermCochain N.d).extend ComplexShape.embeddingUpNat))
    (hf : f ≫ (arithmeticModelToCechDerivedIso C L hL N).hom =
      (arithmeticModelToCechDerivedIso C L hL M).hom) :
    f = (arithmeticCechDerivedModelComparison C L hL M N).hom := by
  apply (cancel_mono (arithmeticModelToCechDerivedIso C L hL N).hom).1
  exact hf.trans (arithmeticCechDerivedModelComparison_triangle C L hL M N).symm

theorem arithmeticCechDerivedModelComparison_refl
    (M : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L)) :
    arithmeticCechDerivedModelComparison C L hL M M = Iso.refl _ := by
  simp [arithmeticCechDerivedModelComparison]

theorem arithmeticCechDerivedModelComparison_trans
    (M N P : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L)) :
    arithmeticCechDerivedModelComparison C L hL M N ≪≫
      arithmeticCechDerivedModelComparison C L hL N P =
        arithmeticCechDerivedModelComparison C L hL M P := by
  simp [arithmeticCechDerivedModelComparison, Iso.trans_assoc]

end ArithCoh.Deligne
