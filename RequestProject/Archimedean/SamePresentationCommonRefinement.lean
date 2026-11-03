import RequestProject.Archimedean.CommonAdjunctionAnalyticRefinement

/-!
Two actual refinements of the same polynomial chart induce the same scalar
map into any common affine open. This is forced by the spectrum factorizations
and the monomorphism of the original chart, with no ring-map compatibility
premise. The resulting scalar-extension comparison is natural for every
original module map, hence for both arrows of the original cotangent sequence.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.CommonAdjunctionAnalyticRefinement

namespace ArithCoh.Archimedean.SamePresentationCommonRefinement

variable {K : Type} [Field K] [NumberField K]
variable (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1)) {T T' : CommRingCat}
variable (f : chartRing C σ i ⟶ T) (f' : chartRing C σ i ⟶ T')
variable [IsOpenImmersion (Spec.map f)] [IsOpenImmersion (Spec.map f')]
variable (W : (complexFibre C σ).Opens) (hW : IsAffineOpen W)
variable (hRange : W ≤ (refinedChartMap C σ i f).opensRange)
variable (hRange' : W ≤ (refinedChartMap C σ i f').opensRange)

/-- The actual two ring maps agree after composition with the same original
chart map. Their common affine-open factorization proves this equality. -/
theorem actual_common_scalar_map :
    f ≫ commonRefinementRingMap (refinedChartMap C σ i f) W hW hRange =
    f' ≫ commonRefinementRingMap (refinedChartMap C σ i f') W hW hRange' := by
  apply Spec.map_injective
  apply (cancel_mono (complexFibreCurveChart_isAffineOpen C σ i).fromSpec).1
  rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc]
  change Spec.map (commonRefinementRingMap (refinedChartMap C σ i f) W hW hRange) ≫
      refinedChartMap C σ i f =
    Spec.map (commonRefinementRingMap (refinedChartMap C σ i f') W hW hRange') ≫
      refinedChartMap C σ i f'
  rw [commonRefinementRingMap_spec_comp, commonRefinementRingMap_spec_comp]

private def equalCompositeExtension
    {A B : CommRingCat} {f g : A ⟶ B} (h : f = g) :
    ModuleCat.extendScalars f.hom ≅ ModuleCat.extendScalars g.hom := by
  subst g
  exact Iso.refl _

/-- Canonical comparison of the two actual scalar-extension routes to the
common affine open. Its components retain the original module object. -/
def actualCommonExtensionComparison :
    (ModuleCat.extendScalars f.hom ⋙ ModuleCat.extendScalars
      (commonRefinementRingMap (refinedChartMap C σ i f) W hW hRange).hom) ≅
    (ModuleCat.extendScalars f'.hom ⋙ ModuleCat.extendScalars
      (commonRefinementRingMap (refinedChartMap C σ i f') W hW hRange').hom) :=
  (ModuleCat.extendScalarsComp f.hom
    (commonRefinementRingMap (refinedChartMap C σ i f) W hW hRange).hom).symm ≪≫
  equalCompositeExtension (actual_common_scalar_map C σ i f f' W hW hRange hRange') ≪≫
  ModuleCat.extendScalarsComp f'.hom
    (commonRefinementRingMap (refinedChartMap C σ i f') W hW hRange').hom

/-- The common-refinement comparison commutes with every original module map.
No comparison of determinant or adjunction maps is supplied. -/
theorem actualCommonExtensionComparison_naturality
    {M N : ModuleCat (chartRing C σ i)} (u : M ⟶ N) :
    (ModuleCat.extendScalars
        (commonRefinementRingMap (refinedChartMap C σ i f) W hW hRange).hom).map
      ((ModuleCat.extendScalars f.hom).map u) ≫
        (actualCommonExtensionComparison C σ i f f' W hW hRange hRange').hom.app N =
    (actualCommonExtensionComparison C σ i f f' W hW hRange hRange').hom.app M ≫
      (ModuleCat.extendScalars
        (commonRefinementRingMap (refinedChartMap C σ i f') W hW hRange').hom).map
        ((ModuleCat.extendScalars f'.hom).map u) :=
  (actualCommonExtensionComparison C σ i f f' W hW hRange hRange').hom.naturality u

section Nested

variable {S S' : CommRingCat}
variable (a : chartRing C σ i ⟶ S) (b : S ⟶ T)
variable (a' : chartRing C σ i ⟶ S') (b' : S' ⟶ T')
variable [IsOpenImmersion (Spec.map (a ≫ b))]
variable [IsOpenImmersion (Spec.map (a' ≫ b'))]
variable (hNested : W ≤ (refinedChartMap C σ i (a ≫ b)).opensRange)
variable (hNested' : W ≤ (refinedChartMap C σ i (a' ≫ b')).opensRange)

/-- The same comparison retains both original extension stages. The only
additional maps are the canonical extension-associativity isomorphisms. -/
def actualCommonNestedExtensionComparison :
    ((ModuleCat.extendScalars a.hom ⋙ ModuleCat.extendScalars b.hom) ⋙
      ModuleCat.extendScalars
        (commonRefinementRingMap (refinedChartMap C σ i (a ≫ b)) W hW hNested).hom) ≅
    ((ModuleCat.extendScalars a'.hom ⋙ ModuleCat.extendScalars b'.hom) ⋙
      ModuleCat.extendScalars
        (commonRefinementRingMap (refinedChartMap C σ i (a' ≫ b')) W hW hNested').hom) :=
  Functor.isoWhiskerRight (ModuleCat.extendScalarsComp a.hom b.hom).symm _ ≪≫
    actualCommonExtensionComparison C σ i (a ≫ b) (a' ≫ b') W hW hNested hNested' ≪≫
      Functor.isoWhiskerRight (ModuleCat.extendScalarsComp a'.hom b'.hom) _

/-- Both original cotangent arrows are instances of this literal naturality
square, with their three successive scalar extensions retained. -/
theorem actualCommonNestedExtensionComparison_naturality
    {M N : ModuleCat (chartRing C σ i)} (u : M ⟶ N) :
    (ModuleCat.extendScalars
        (commonRefinementRingMap (refinedChartMap C σ i (a ≫ b)) W hW hNested).hom).map
      ((ModuleCat.extendScalars b.hom).map ((ModuleCat.extendScalars a.hom).map u)) ≫
        (actualCommonNestedExtensionComparison C σ i W hW a b a' b' hNested hNested').hom.app N =
    (actualCommonNestedExtensionComparison C σ i W hW a b a' b' hNested hNested').hom.app M ≫
      (ModuleCat.extendScalars
        (commonRefinementRingMap (refinedChartMap C σ i (a' ≫ b')) W hW hNested').hom).map
        ((ModuleCat.extendScalars b'.hom).map ((ModuleCat.extendScalars a'.hom).map u)) :=
  (actualCommonNestedExtensionComparison C σ i W hW a b a' b' hNested hNested').hom.naturality u

end Nested

end ArithCoh.Archimedean.SamePresentationCommonRefinement
