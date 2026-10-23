module

public import RequestProject.SerreLambda.AtlasLineExtBaseChange

/-! The actual S3B Hom-row top coordinates respect genuine affine restriction,
including the original source-line and omega coefficient maps and the verified
exterior sign. Every map in the final square is fixed by the original geometry. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Opposite TopologicalSpace
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.PNSerre
namespace ArithCoh.SerreLambda

variable {R : Type} [CommRing R] {N : ℕ} [IsNoetherianRing R] {X : Scheme.{0}}
    (i : X ⟶ space R N) [IsClosedImmersion i] (L : X.Modules)
    [((Scheme.Modules.pushforward i).obj L).IsFinitePresentation]
    {c : ℕ} (A : RegularImmersionAtlas i c)
    (j : A.ι) {T : X.Opens}
    (t : L.restrict T.ι ≅ SheafOfModules.unit T.toScheme.ringCatSheaf)
    {U V : (space R N).Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hj : U ≤ A.U j) (hL : i ⁻¹ᵁ U ≤ T) (h : V ≤ U)
    (a : Fin (N + 1)) (ha : U ≤ stdOpen R N a)

/-- The exact signed top-coordinate restriction square for every actual closed
S3B representative; the smaller-open representative is its literal sheaf restriction. -/
theorem s3bAtlasLineTopExtCoordinate_restriction
    (y : Γ(s3bAffineDualTerm R N ((Scheme.Modules.pushforward i).obj L) c, U))
    (hy : (s3bAffineSectionComplex R N ((Scheme.Modules.pushforward i).obj L) U).d
        (c + 1) c ≫
      s3bAffineHomRowTermEquiv R N ((Scheme.Modules.pushforward i).obj L) U a ha c y = 0) :
    s3bAtlasLineTopExtCoordinate i L A j t hV (h.trans hj)
        ((i.preimage_mono h).trans hL) a (h.trans ha) a (h.trans ha)
        ((s3bAffineSectionResolution R N ((Scheme.Modules.pushforward i).obj L)
          V hV a (h.trans ha)).linearYonedaHomologyClass
          (s3bAffineHomRowTermEquiv R N ((Scheme.Modules.pushforward i).obj L)
            V a (h.trans ha) c
            ((s3bAffineDualTerm R N ((Scheme.Modules.pushforward i).obj L) c).presheaf.map
              (homOfLE h).op y))
          (s3bAffineHomRowTermEquiv_res_closed R N ((Scheme.Modules.pushforward i).obj L)
            h a ha c y hy)) =
      immersionQuotientRestriction i h
        (s3bAtlasLineTopExtCoordinate i L A j t hU hj hL a ha a ha
          ((s3bAffineSectionResolution R N ((Scheme.Modules.pushforward i).obj L)
            U hU a ha).linearYonedaHomologyClass
            (s3bAffineHomRowTermEquiv R N ((Scheme.Modules.pushforward i).obj L)
              U a ha c y) hy)) := by
  let f := s3bAffineHomRowTermEquiv R N ((Scheme.Modules.pushforward i).obj L) U a ha c y
  let f' := s3bAffineHomRowTermEquiv R N ((Scheme.Modules.pushforward i).obj L)
    V a (h.trans ha) c
    ((s3bAffineDualTerm R N ((Scheme.Modules.pushforward i).obj L) c).presheaf.map
      (homOfLE h).op y)
  have hv := s3bAffineHomRowTermEquiv_res_closed R N ((Scheme.Modules.pushforward i).obj L)
    h a ha c y hy
  have eu := s3bAffineHomRowExtEquiv_class R N ((Scheme.Modules.pushforward i).obj L)
    U hU a ha c f hy
  have ev := s3bAffineHomRowExtEquiv_class R N ((Scheme.Modules.pushforward i).obj L)
    V hV a (h.trans ha) c f' hv
  have er := s3bAffineHomRowExtClass_restriction i L A j t hU hV hj hL h a ha c y hy
  have ec := atlasLineTopExtCoordinate_restriction i L A j t hU hV hj hL h a ha
    ((s3bAffineSectionResolution R N ((Scheme.Modules.pushforward i).obj L)
      U hU a ha).extMk f (c + 1) rfl hy)
  exact (congrArg (atlasLineTopExtCoordinate i L A j t hV (h.trans hj)
      ((i.preimage_mono h).trans hL) a (h.trans ha)) ev).trans
    ((congrArg (atlasLineTopExtCoordinate i L A j t hV (h.trans hj)
      ((i.preimage_mono h).trans hL) a (h.trans ha)) er).trans
      (ec.trans (congrArg (fun z => immersionQuotientRestriction i h
        (atlasLineTopExtCoordinate i L A j t hU hj hL a ha z)) eu).symm))

end ArithCoh.SerreLambda
