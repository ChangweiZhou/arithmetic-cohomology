module

public import RequestProject.SerreLambda.AffineLineBaseChange
public import RequestProject.SerreLambda.FramedEquationExtBaseChange
public import RequestProject.SerreLambda.S3BFramedExtCoordinates
public import RequestProject.PNSerreDuality.S3BAffineExtRestriction

/-! Restriction of the actual omega-valued Ext group of a pushed-forward line
sheaf, in its original equation, line and omega coordinates. The restriction
is the genuine exact-functor map with the independently defined section
basechange isomorphisms. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Opposite TopologicalSpace
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.PNSerre
namespace ArithCoh.SerreLambda

variable {R : Type} [CommRing R] {N : ℕ} {X : Scheme.{0}}
    (i : X ⟶ space R N) [IsClosedImmersion i] (L : X.Modules)
    {c : ℕ} (A : RegularImmersionAtlas i c)
    (j : A.ι) {T : X.Opens}
    (t : L.restrict T.ι ≅ SheafOfModules.unit T.toScheme.ringCatSheaf)
    {U V : (space R N).Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hj : U ≤ A.U j) (hL : i ⁻¹ᵁ U ≤ T) (h : V ≤ U)
    (a : Fin (N + 1)) (ha : U ≤ stdOpen R N a)

/-- Literal repeated restriction of the same ordered equation family. -/
theorem atlasEquationFamilyOn_restrict :
    ((space R N).presheaf.map (homOfLE h).op).hom ∘ atlasEquationFamilyOn A j hj =
      atlasEquationFamilyOn A j (h.trans hj) := by
  funext b
  have he := (space R N).presheaf.map_comp (homOfLE hj).op (homOfLE h).op
  exact (congrArg (fun k : Γ(space R N, A.U j) ⟶ Γ(space R N, V) =>
    k (atlasEquationFamily A j b)) he).symm

/-- The original source section comparison, certified on the actual atlas equations. -/
def atlasLineSourceBaseChangeIso :
    (ModuleCat.extendScalars ((space R N).presheaf.map (homOfLE h).op).hom).obj
      (ModuleCat.of Γ(space R N, U) Γ((Scheme.Modules.pushforward i).obj L, U)) ≅
    ModuleCat.of Γ(space R N, V) Γ((Scheme.Modules.pushforward i).obj L, V) :=
  sourceLineSectionBaseChangeIso i L t hU hV hL h
    (affineOpenRestriction_flat hU hV h) (atlasEquationFamilyOn A j hj)
    (atlasEquationFamilyOn_ideal A j hU hj)
    (affineRestrictedEquations_ideal i hU hV h (atlasEquationFamilyOn A j hj)
      (atlasEquationFamilyOn_ideal A j hU hj))

/-- Restriction is fixed by actual scalar extension and the actual section maps. -/
def atlasLineExtRestriction (q : ℕ)
    (x : Ext
      (ModuleCat.of Γ(space R N, U) Γ((Scheme.Modules.pushforward i).obj L, U))
      (ModuleCat.of Γ(space R N, U) Γ(omegaPN R N, U)) q) :
    Ext (ModuleCat.of Γ(space R N, V) Γ((Scheme.Modules.pushforward i).obj L, V))
      (ModuleCat.of Γ(space R N, V) Γ(omegaPN R N, V)) q :=
  extOfBaseChangeIsos ((space R N).presheaf.map (homOfLE h).op).hom
    (affineOpenRestriction_flat hU hV h)
    (atlasLineSourceBaseChangeIso i L A j t hU hV hj hL h)
    (omegaSectionBaseChangeIso R N a ha h) q x

/-- The actual Ext restriction preserves the original signed coordinate on
every smaller affine open; every tensor compatibility is already proved. -/
theorem atlasLineTopExtCoordinate_restriction
    (x : Ext
      (ModuleCat.of Γ(space R N, U) Γ((Scheme.Modules.pushforward i).obj L, U))
      (ModuleCat.of Γ(space R N, U) Γ(omegaPN R N, U)) c) :
    atlasLineTopExtCoordinate i L A j t hV (h.trans hj)
        ((i.preimage_mono h).trans hL) a (h.trans ha)
        (atlasLineExtRestriction i L A j t hU hV hj hL h a ha c x) =
      immersionQuotientRestriction i h
        (atlasLineTopExtCoordinate i L A j t hU hj hL a ha x) := by
  let ρ := ((space R N).presheaf.map (homOfLE h).op).hom
  let f := atlasEquationFamilyOn A j hj
  have hρ := affineOpenRestriction_flat hU hV h
  have hf := atlasEquationFamilyOn_regular A j hU hj
  have hfU := atlasEquationFamilyOn_ideal A j hU hj
  have hfV := affineRestrictedEquations_ideal i hU hV h f hfU
  have hs := sourceLineCoefficientFrame_tensor_square i L t hU hV hL h hρ f hfU hfV
  have hw := omegaCoefficientFrame_tensor_square R N a ha h
  have actualResult := framedEquationExtCoordinate_basechange ρ hρ f hf
    (RingHom.ker (i.app U).hom) (RingHom.ker (i.app V).hom) hfU hfV
    (immersionKernel_restriction_le i h)
    (atlasLineSourceBaseChangeIso i L A j t hU hV hj hL h)
    (omegaSectionBaseChangeIso R N a ha h)
    (sourceLineCoefficientFrame i L t U hU hL)
    (sourceLineCoefficientFrame i L t V hV ((i.preimage_mono h).trans hL))
    (omegaCoefficientFrame R N U a ha) (omegaCoefficientFrame R N V a (h.trans ha))
    hs hw x
  simpa only [atlasLineTopExtCoordinate, atlasLineExtRestriction, ρ, f,
    atlasEquationFamilyOn_restrict] using actualResult

variable [IsNoetherianRing R] [((Scheme.Modules.pushforward i).obj L).IsFinitePresentation]

/-- The same genuine Ext map is the restriction of the original closed S3B
Hom representative, via the actual all-column resolution comparison. -/
theorem s3bAffineHomRowExtClass_restriction (q : ℕ)
    (y : Γ(s3bAffineDualTerm R N ((Scheme.Modules.pushforward i).obj L) q, U))
    (hy : (s3bAffineSectionComplex R N ((Scheme.Modules.pushforward i).obj L) U).d
        (q + 1) q ≫
      s3bAffineHomRowTermEquiv R N ((Scheme.Modules.pushforward i).obj L) U a ha q y = 0) :
    (s3bAffineSectionResolution R N ((Scheme.Modules.pushforward i).obj L)
      V hV a (h.trans ha)).extMk
        (s3bAffineHomRowTermEquiv R N ((Scheme.Modules.pushforward i).obj L)
          V a (h.trans ha) q
          ((s3bAffineDualTerm R N ((Scheme.Modules.pushforward i).obj L) q).presheaf.map
            (homOfLE h).op y)) (q + 1) rfl
        (s3bAffineHomRowTermEquiv_res_closed R N ((Scheme.Modules.pushforward i).obj L)
          h a ha q y hy) =
      atlasLineExtRestriction i L A j t hU hV hj hL h a ha q
        ((s3bAffineSectionResolution R N ((Scheme.Modules.pushforward i).obj L)
          U hU a ha).extMk
          (s3bAffineHomRowTermEquiv R N ((Scheme.Modules.pushforward i).obj L)
            U a ha q y) (q + 1) rfl hy) := by
  exact extOfBaseChangeIsos_eq_of_square _ (affineOpenRestriction_flat hU hV h)
    (atlasLineSourceBaseChangeIso i L A j t hU hV hj hL h)
    (omegaSectionBaseChangeIso R N a ha h) q _ _
    (s3bAffineHomRow_extMk_restriction R N ((Scheme.Modules.pushforward i).obj L)
      h a ha hU hV q y hy)

end ArithCoh.SerreLambda
