import RequestProject.Archimedean.ComplexFibreConormalBasisCoordinates
import RequestProject.Archimedean.RefinedOriginalFrameTopCoordinates

/-! The actual extracted polynomial-conormal bases have exactly the scalar
pullback of the original arithmetic frame-transition matrix. No module or
matrix compatibility is an input. -/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.RelativeCanonical ArithCoh.Archimedean.ComplexFibreExtendedConormal

namespace ArithCoh.Archimedean.ComplexFibreNormalDeterminantFrame

variable {K : Type} [Field K] [NumberField K]
variable (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1)) {T : CommRingCat}
variable (f : chartRing C.toProjectiveFlatRelativeCurve σ i ⟶ T)
variable [IsOpenImmersion (Spec.map f)]

/-- One common actual polynomial-conormal element attached to an original
section. It is independent of either original equation frame. -/
def originalConormalSectionElement (W : C.X.Opens)
    (hTop : ⊤ ≤ (refinedChartMap C.toProjectiveFlatRelativeCurve σ i f ≫
      complexFibreι C.toProjectiveFlatRelativeCurve σ) ⁻¹ᵁ W)
    (s : Γ(immersionConormalSheaf C.embedding, W)) :
    extendedConormalModule C.toProjectiveFlatRelativeCurve σ i f :=
  conormalSectionElement C σ i f
    (refinedOriginalSectionTop C σ T
      (refinedChartMap C.toProjectiveFlatRelativeCurve σ i f)
      (immersionConormalSheaf C.embedding) W hTop s)

/-- Coordinates of the common receiver element are exactly the original
coordinates under the actual scalar section map. -/
theorem originalConormalSectionElement_coordinate
    (k : C.regularImmersion.ι) (a : Spec T ⟶ (conormalCover C k).toScheme)
    (h : refinedChartMap C.toProjectiveFlatRelativeCurve σ i f ≫
      complexFibreι C.toProjectiveFlatRelativeCurve σ = a ≫ (conormalCover C k).ι)
    (W : C.X.Opens) (hW : W ≤ conormalCover C k)
    (hTop : ⊤ ≤ (refinedChartMap C.toProjectiveFlatRelativeCurve σ i f ≫
      complexFibreι C.toProjectiveFlatRelativeCurve σ) ⁻¹ᵁ W)
    (s : Γ(immersionConormalSheaf C.embedding, W)) (r : Fin C.codimension) :
    (conormalBasis C σ i f k a h).repr
      (originalConormalSectionElement C σ i f W hTop s) r =
    refinedOriginalScalarMap C σ T
      (refinedChartMap C.toProjectiveFlatRelativeCurve σ i f) W hTop
      ((conormalCoordinates C k).e W hW s r) := by
  rw [originalConormalSectionElement, conormalSectionElement_coordinate,
    refinedConormalFrame_coordinate_sectionTop]
  rfl

/-- The original coordinate generator maps to the actual extracted basis
vector, as a consequence of the constructed coordinate identities. -/
theorem originalConormalSectionElement_generator
    (k : C.regularImmersion.ι) (a : Spec T ⟶ (conormalCover C k).toScheme)
    (h : refinedChartMap C.toProjectiveFlatRelativeCurve σ i f ≫
      complexFibreι C.toProjectiveFlatRelativeCurve σ = a ≫ (conormalCover C k).ι)
    (W : C.X.Opens) (hW : W ≤ conormalCover C k)
    (hTop : ⊤ ≤ (refinedChartMap C.toProjectiveFlatRelativeCurve σ i f ≫
      complexFibreι C.toProjectiveFlatRelativeCurve σ) ⁻¹ᵁ W)
    (v : Fin C.codimension) :
    originalConormalSectionElement C σ i f W hTop
      (((conormalCoordinates C k).e W hW).symm (Pi.single v 1)) =
        conormalBasis C σ i f k a h v := by
  apply (conormalBasis C σ i f k a h).repr.injective
  ext r
  rw [originalConormalSectionElement_coordinate C σ i f k a h W hW hTop]
  simp only [LinearEquiv.apply_symm_apply, Module.Basis.repr_self]
  by_cases hv : v = r <;> simp [Pi.single_apply, Finsupp.single_apply, hv]

/-- The actual basis transition on one refined affine receiver is precisely
the actual original arithmetic transition matrix with scalars pulled back. -/
theorem conormalBasis_toMatrix
    (k l : C.regularImmersion.ι)
    (a : Spec T ⟶ (conormalCover C k).toScheme)
    (b : Spec T ⟶ (conormalCover C l).toScheme)
    (ha : refinedChartMap C.toProjectiveFlatRelativeCurve σ i f ≫
      complexFibreι C.toProjectiveFlatRelativeCurve σ = a ≫ (conormalCover C k).ι)
    (hb : refinedChartMap C.toProjectiveFlatRelativeCurve σ i f ≫
      complexFibreι C.toProjectiveFlatRelativeCurve σ = b ≫ (conormalCover C l).ι)
    (W : C.X.Opens) (hk : W ≤ conormalCover C k) (hl : W ≤ conormalCover C l)
    (hTop : ⊤ ≤ (refinedChartMap C.toProjectiveFlatRelativeCurve σ i f ≫
      complexFibreι C.toProjectiveFlatRelativeCurve σ) ⁻¹ᵁ W) :
    (conormalBasis C σ i f l b hb).toMatrix (conormalBasis C σ i f k a ha) =
      (frameTransitionMatrix (conormalCover C) (conormalCoordinates C) l k W hl hk).map
        (refinedOriginalScalarMap C σ T
          (refinedChartMap C.toProjectiveFlatRelativeCurve σ i f) W hTop).hom := by
  ext r v
  change (conormalBasis C σ i f l b hb).repr (conormalBasis C σ i f k a ha v) r = _
  rw [← originalConormalSectionElement_generator C σ i f k a ha W hk hTop v,
    originalConormalSectionElement_coordinate C σ i f l b hb W hl hTop]
  simp only [Matrix.map_apply, frameTransitionMatrix_apply]

/-- On a geometric common factor through the actual original chart
intersection, the coefficient map is the literal global-section map of
that factor, including the two canonical affine/open section isomorphisms. -/
theorem conormalBasis_toMatrix_of_overlapFactor
    (k l : C.regularImmersion.ι)
    (a : Spec T ⟶ (conormalCover C k).toScheme)
    (b : Spec T ⟶ (conormalCover C l).toScheme)
    (ha : refinedChartMap C.toProjectiveFlatRelativeCurve σ i f ≫
      complexFibreι C.toProjectiveFlatRelativeCurve σ = a ≫ (conormalCover C k).ι)
    (hb : refinedChartMap C.toProjectiveFlatRelativeCurve σ i f ≫
      complexFibreι C.toProjectiveFlatRelativeCurve σ = b ≫ (conormalCover C l).ι)
    (c : Spec T ⟶ (conormalCover C k ⊓ conormalCover C l).toScheme)
    (hc : refinedChartMap C.toProjectiveFlatRelativeCurve σ i f ≫
      complexFibreι C.toProjectiveFlatRelativeCurve σ =
        c ≫ (conormalCover C k ⊓ conormalCover C l).ι) :
    (conormalBasis C σ i f l b hb).toMatrix (conormalBasis C σ i f k a ha) =
      (frameTransitionMatrix (conormalCover C) (conormalCoordinates C) l k
        (conormalCover C k ⊓ conormalCover C l) inf_le_right inf_le_left).map
        (((conormalCover C k ⊓ conormalCover C l).topIso.inv ≫ c.appTop ≫
          (Scheme.ΓSpecIso T).hom).hom) := by
  let W := conormalCover C k ⊓ conormalCover C l
  have hTop : ⊤ ≤ (refinedChartMap C.toProjectiveFlatRelativeCurve σ i f ≫
      complexFibreι C.toProjectiveFlatRelativeCurve σ) ⁻¹ᵁ W := by
    rw [hc]
    simp [W]
  have hs : refinedOriginalScalarMap C σ T
      (refinedChartMap C.toProjectiveFlatRelativeCurve σ i f) W hTop =
      W.topIso.inv ≫ c.appTop ≫ (Scheme.ΓSpecIso T).hom := by
    dsimp only [refinedOriginalScalarMap]
    have hs' : (refinedChartMap C.toProjectiveFlatRelativeCurve σ i f ≫
        complexFibreι C.toProjectiveFlatRelativeCurve σ).appLE W ⊤ hTop =
        W.topIso.inv ≫ c.appTop := by
      simpa only [hc] using factoredPullback_appLE_top W c (by simp [W])
    simpa only [Category.assoc] using
      congrArg (fun q => q ≫ (Scheme.ΓSpecIso T).hom) hs'
  simpa only [hs] using
    conormalBasis_toMatrix C σ i f k l a b ha hb W inf_le_left inf_le_right hTop

end ArithCoh.Archimedean.ComplexFibreNormalDeterminantFrame
