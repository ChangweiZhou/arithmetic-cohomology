module

public import RequestProject.SerreLambda.S3BSerreSourceNaturality

/-! The scalar appearing in source naturality is the value of the original
sheaf morphism on the original line generator. Its actual restriction law is
proved before using it in any geometric target or trace square. -/

/- The remaining global endpoint is precise. For an isomorphism of the
original line sheaves, the inverse-line-induced map between the two geometric
Serre targets must intertwine the two actual S3B residue-trace roofs with
`dualCxMap` of the finite-model lift of the original Čech map. The affine Ext
square and its restriction homotopies below are inputs to that comparison;
they do not by themselves prove this global trace square. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.PNSerre ArithCoh.Geom

namespace ArithCoh.SerreLambda

attribute [local irreducible] lineCoordinatesOfRestrictionIso
  sourceLineCoefficientFrame s3bAffineSectionMap

variable {R : Type} [CommRing R] {N : ℕ} [IsNoetherianRing R]
  {X : Scheme.{0}} (i : X ⟶ space R N) [IsClosedImmersion i]
  (L L' : X.Modules)
  [((Scheme.Modules.pushforward i).obj L).IsFinitePresentation]
  [((Scheme.Modules.pushforward i).obj L').IsFinitePresentation]
  (f : L ⟶ L') {T T' : X.Opens}
  (t : L.restrict T.ι ≅ SheafOfModules.unit T.toScheme.ringCatSheaf)
  (t' : L'.restrict T'.ι ≅ SheafOfModules.unit T'.toScheme.ringCatSheaf)

/-- The quotient scalar is the actual source-section coordinate of the
original morphism applied to the original generator. -/
theorem atlasLineSourceMorphismScalar_coordinate
    {V : (space R N).Opens} (hV : IsAffineOpen V)
    (hL : i ⁻¹ᵁ V ≤ T) (hL' : i ⁻¹ᵁ V ≤ T') :
    affineQuotientEquiv (i.app V) (i.app_surjective V hV)
        (atlasLineSourceMorphismScalar i L L' f t t' hV hL hL') =
      (lineCoordinatesOfRestrictionIso t').e (i ⁻¹ᵁ V) hL'
        (f.app (i ⁻¹ᵁ V) (((lineCoordinatesOfRestrictionIso t).e
          (i ⁻¹ᵁ V) hL).symm 1)) := by
  let z := (sourceLineCoefficientFrame i L t V hV hL).inv 1
  have hz : ArithCoh.ClosedImmersion.sectionsEquiv i L V z =
      ((lineCoordinatesOfRestrictionIso t).e (i ⁻¹ᵁ V) hL).symm 1 := by
    change ArithCoh.ClosedImmersion.sectionsEquiv i L V
      ((sourceLineCoefficientFrame i L t V hV hL).inv 1) = _
    rw [sourceLineCoefficientFrame_inv_apply i L t V hV hL 1,
      AddEquiv.apply_symm_apply, map_one]
  unfold atlasLineSourceMorphismScalar framedSourceScalar
  change affineQuotientEquiv (i.app V) (i.app_surjective V hV)
    ((sourceLineCoefficientFrame i L' t' V hV hL').hom
      (s3bAffineSectionMap V ((Scheme.Modules.pushforward i).map f) z)) = _
  rw [sourceLineCoefficientFrame_apply i L' t' V hV hL'
      (s3bAffineSectionMap V ((Scheme.Modules.pushforward i).map f) z),
    RingEquiv.apply_symm_apply,
    s3bAffineSectionMap_apply V ((Scheme.Modules.pushforward i).map f) z,
    ArithCoh.ClosedImmersion.sectionsEquiv_naturality i L f V z, hz]

/-- The computed source scalar restricts by the original quotient ring map,
with no compatibility premise and no comparison of abstract Picard classes. -/
theorem atlasLineSourceMorphismScalar_restrict
    {U V : (space R N).Opens} (h : V ≤ U)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hL : i ⁻¹ᵁ U ≤ T) (hL' : i ⁻¹ᵁ U ≤ T') :
    immersionQuotientRestriction i h
      (atlasLineSourceMorphismScalar i L L' f t t' hU hL hL') =
        atlasLineSourceMorphismScalar i L L' f t t' hV
          ((i.preimage_mono h).trans hL) ((i.preimage_mono h).trans hL') := by
  apply (affineQuotientEquiv (i.app V) (i.app_surjective V hV)).injective
  rw [affineQuotientEquiv_restriction i h hU hV,
    atlasLineSourceMorphismScalar_coordinate, atlasLineSourceMorphismScalar_coordinate]
  change resO (i.preimage_mono h)
    ((lineCoordinatesOfRestrictionIso t').e (i ⁻¹ᵁ U) hL'
      (f.app (i ⁻¹ᵁ U) (((lineCoordinatesOfRestrictionIso t).e
        (i ⁻¹ᵁ U) hL).symm 1))) = _
  rw [← (lineCoordinatesOfRestrictionIso t').res (i ⁻¹ᵁ U) (i ⁻¹ᵁ V)
    hL' (i.preimage_mono h)]
  have hn := ConcreteCategory.congr_hom
    (f.mapPresheaf.naturality (homOfLE (i.preimage_mono h)).op)
    (((lineCoordinatesOfRestrictionIso t).e (i ⁻¹ᵁ U) hL).symm 1)
  change f.app (i ⁻¹ᵁ V)
      (L.presheaf.map (homOfLE (i.preimage_mono h)).op
        (((lineCoordinatesOfRestrictionIso t).e (i ⁻¹ᵁ U) hL).symm 1)) =
    L'.presheaf.map (homOfLE (i.preimage_mono h)).op
      (f.app (i ⁻¹ᵁ U) (((lineCoordinatesOfRestrictionIso t).e (i ⁻¹ᵁ U) hL).symm 1)) at hn
  rw [← hn, ModuleTrivialOn.symm_res, map_one]

end ArithCoh.SerreLambda
