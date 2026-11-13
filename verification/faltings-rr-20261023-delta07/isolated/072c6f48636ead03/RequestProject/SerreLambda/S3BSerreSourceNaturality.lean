module

public import RequestProject.SerreLambda.FramedExtSourceNaturality
public import RequestProject.SerreLambda.S3BFramedExtCoordinates
public import RequestProject.PNSerreDuality.S3BAffineExtRestriction

/-! Actual affine resolution comparison for a morphism of the source sheaf,
and its action on the original signed geometric Ext coordinate. Every map
comes from the original sheaf morphism, its section map, and a projective
resolution lift. No trace or determinant commutation is an input. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian HomologicalComplex Opposite
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.PNSerre

namespace ArithCoh.SerreLambda

attribute [local irreducible] ProjectiveResolution.extMk

section AffineComparison
variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  {F G : (space R N).Modules} [F.IsFinitePresentation] [G.IsFinitePresentation]
  (f : F ⟶ G) (V : (space R N).Opens) (hV : IsAffineOpen V)
  (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a)

/-- The actual all-column projective-resolution comparison lifting the
original section morphism. -/
def s3bAffineSourceComparisonHom :
    ProjectiveResolution.Hom
      (s3bAffineSectionResolution R N F V hV a ha)
      (s3bAffineSectionResolution R N G V hV a ha)
      (s3bAffineSectionMap V f) where
  hom := ProjectiveResolution.lift (s3bAffineSectionMap V f)
    (s3bAffineSectionResolution R N F V hV a ha)
    (s3bAffineSectionResolution R N G V hV a ha)
  hom_f_zero_comp_π_f_zero := ProjectiveResolution.lift_commutes_zero _ _ _

/-- Pullback of an actual closed omega-valued Hom representative is closed
in the independently chosen source resolution. -/
theorem s3bAffineSourceComparison_closed {q : ℕ}
    (y : (s3bAffineSectionComplex R N G V).X q ⟶
      ModuleCat.of Γ(space R N, V) Γ(omegaPN R N, V))
    (hy : (s3bAffineSectionComplex R N G V).d (q + 1) q ≫ y = 0) :
    (s3bAffineSectionComplex R N F V).d (q + 1) q ≫
      ((s3bAffineSourceComparisonHom R N f V hV a ha).hom.f q ≫ y) = 0 := by
  have hc := (s3bAffineSourceComparisonHom R N f V hV a ha).hom.comm (q + 1) q
  change (s3bAffineSourceComparisonHom R N f V hV a ha).hom.f (q + 1) ≫
      (s3bAffineSectionComplex R N G V).d (q + 1) q =
    (s3bAffineSectionComplex R N F V).d (q + 1) q ≫
      (s3bAffineSourceComparisonHom R N f V hV a ha).hom.f q at hc
  rw [← Category.assoc, ← hc, Category.assoc, hy, CategoryTheory.Limits.comp_zero]

attribute [local irreducible] s3bAffineSourceComparisonHom

set_option maxHeartbeats 800000 in
/-- The class of this explicit pulled-back representative is precomposition
by the original source section map on modern Ext. -/
theorem s3bAffineSourceComparison_extMk {q : ℕ}
    (y : (s3bAffineSectionComplex R N G V).X q ⟶
      ModuleCat.of Γ(space R N, V) Γ(omegaPN R N, V))
    (hy : (s3bAffineSectionComplex R N G V).d (q + 1) q ≫ y = 0) :
    (s3bAffineSectionResolution R N F V hV a ha).extMk
      ((s3bAffineSourceComparisonHom R N f V hV a ha).hom.f q ≫ y)
      (q + 1) rfl (s3bAffineSourceComparison_closed R N f V hV a ha y hy) =
        (Ext.mk₀ (s3bAffineSectionMap V f)).comp
          ((s3bAffineSectionResolution R N G V hV a ha).extMk y (q + 1) rfl hy)
          (zero_add q) :=
  (ProjectiveResolution.mk₀_comp_extMk
    (R := s3bAffineSectionResolution R N G V hV a ha)
    (R' := s3bAffineSectionResolution R N F V hV a ha)
    (g := s3bAffineSectionMap V f) (n := q)
    y (q + 1) rfl hy (s3bAffineSourceComparisonHom R N f V hV a ha)).symm

/-- Compatible choices of affine projective lift give genuine homotopies,
not merely the same abstract Ext group. -/
def s3bAffineSourceComparison_independent
    (u : ProjectiveResolution.Hom
      (s3bAffineSectionResolution R N F V hV a ha)
      (s3bAffineSectionResolution R N G V hV a ha) (s3bAffineSectionMap V f)) :
    Homotopy u.hom (s3bAffineSourceComparisonHom R N f V hV a ha).hom :=
  ProjectiveResolution.liftHomotopy (s3bAffineSectionMap V f) _ _
    u.hom_comp_π (s3bAffineSourceComparisonHom R N f V hV a ha).hom_comp_π

end AffineComparison

section SignedGeometricCoordinate
variable {R : Type} [CommRing R] {N : ℕ} [IsNoetherianRing R]
  {X : Scheme.{0}} (i : X ⟶ space R N) [IsClosedImmersion i]
  (L L' : X.Modules)
  [((Scheme.Modules.pushforward i).obj L).IsFinitePresentation]
  [((Scheme.Modules.pushforward i).obj L').IsFinitePresentation]
  (f : L ⟶ L') {c : ℕ} (A : RegularImmersionAtlas i c)
  (j : A.ι) {U U' : X.Opens}
  (t : L.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
  (t' : L'.restrict U'.ι ≅ SheafOfModules.unit U'.toScheme.ringCatSheaf)
  {V : (space R N).Opens} (hV : IsAffineOpen V) (hj : V ≤ A.U j)
  (hL : i ⁻¹ᵁ V ≤ U) (hL' : i ⁻¹ᵁ V ≤ U')
  (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a)

/-- The scalar is the original sheaf morphism evaluated on the original
source-frame generator and expressed in the target source frame. -/
def atlasLineSourceMorphismScalar : Γ(space R N, V) ⧸ RingHom.ker (i.app V).hom :=
  framedSourceScalar (RingHom.ker (i.app V).hom)
    (sourceLineCoefficientFrame i L' t' V hV hL')
    (sourceLineCoefficientFrame i L t V hV hL)
    (s3bAffineSectionMap V ((Scheme.Modules.pushforward i).map f))

/-- The signed original top-Ext coordinate is natural for the actual source
sheaf morphism. Its scalar is computed, not assumed as a compatibility input. -/
theorem atlasLineTopExtCoordinate_source_morphism
    (x : Ext
      (ModuleCat.of Γ(space R N, V) Γ((Scheme.Modules.pushforward i).obj L', V))
      (ModuleCat.of Γ(space R N, V) Γ(omegaPN R N, V)) c) :
    atlasLineTopExtCoordinate i L A j t hV hj hL a ha
      ((Ext.mk₀ (s3bAffineSectionMap V ((Scheme.Modules.pushforward i).map f))).comp
        x (zero_add c)) =
      atlasLineSourceMorphismScalar i L L' f t t' hV hL hL' *
        atlasLineTopExtCoordinate i L' A j t' hV hj hL' a ha x := by
  exact framedEquationExtCoordinate_precomp (RingHom.ker (i.app V).hom)
    (atlasEquationFamilyOn A j hj) (atlasEquationFamilyOn_regular A j hV hj)
    (atlasEquationFamilyOn_ideal A j hV hj)
    (sourceLineCoefficientFrame i L' t' V hV hL')
    (sourceLineCoefficientFrame i L t V hV hL)
    (omegaCoefficientFrame R N V a ha)
    (s3bAffineSectionMap V ((Scheme.Modules.pushforward i).map f)) x

set_option maxHeartbeats 800000 in
/-- The same signed scalar law holds on the explicit representative produced
by lifting the actual source morphism between the actual S3B resolutions. -/
theorem s3bAffineSourceComparison_signed_coordinate
    (y : (s3bAffineSectionComplex R N ((Scheme.Modules.pushforward i).obj L') V).X c ⟶
      ModuleCat.of Γ(space R N, V) Γ(omegaPN R N, V))
    (hy : (s3bAffineSectionComplex R N ((Scheme.Modules.pushforward i).obj L') V).d
      (c + 1) c ≫ y = 0) :
    atlasLineTopExtCoordinate i L A j t hV hj hL a ha
      ((s3bAffineSectionResolution R N ((Scheme.Modules.pushforward i).obj L) V hV a ha).extMk
        ((s3bAffineSourceComparisonHom R N ((Scheme.Modules.pushforward i).map f)
          V hV a ha).hom.f c ≫ y) (c + 1) rfl
          (s3bAffineSourceComparison_closed R N ((Scheme.Modules.pushforward i).map f)
            V hV a ha y hy)) =
      atlasLineSourceMorphismScalar i L L' f t t' hV hL hL' *
        atlasLineTopExtCoordinate i L' A j t' hV hj hL' a ha
          ((s3bAffineSectionResolution R N ((Scheme.Modules.pushforward i).obj L')
            V hV a ha).extMk y (c + 1) rfl hy) := by
  rw [s3bAffineSourceComparison_extMk R N ((Scheme.Modules.pushforward i).map f)
    V hV a ha y hy]
  exact atlasLineTopExtCoordinate_source_morphism i L L' f A j t t' hV hj hL hL' a ha _

end SignedGeometricCoordinate
end ArithCoh.SerreLambda
