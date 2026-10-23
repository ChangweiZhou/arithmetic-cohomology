module

public import RequestProject.SerreLambda.AffineQuotientBaseChange
public import RequestProject.SerreLambda.AffineLineCoefficientFrames
public import RequestProject.SerreLambda.AffineSectionBaseChange

/-! The independently defined restriction adjoints of the actual source line
and projective canonical twist are isomorphisms. Their original geometric
coefficient frames commute with the original quotient/scalar tensor maps. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical ArithCoh.Projective

section FrameSquare
variable {B S : Type} [CommRing B] [CommRing S] (ρ : B →+* S)
  {M Q : ModuleCat B} {M' Q' : ModuleCat S}

/-- A genuine frame square certifies that its independently defined map is an iso. -/
theorem isIso_of_coefficient_frame_square
    (e : M ≅ Q) (e' : M' ≅ Q')
    (eQ : (ModuleCat.extendScalars ρ).obj Q ≅ Q')
    (k : (ModuleCat.extendScalars ρ).obj M ⟶ M')
    (hk : (ModuleCat.extendScalars ρ).map e.hom ≫ eQ.hom = k ≫ e'.hom) :
    IsIso k := by
  have he : k = (ModuleCat.extendScalars ρ).map e.hom ≫ eQ.hom ≫ e'.inv := by
    rw [← Category.assoc, hk, Category.assoc, e'.hom_inv_id, Category.comp_id]
  rw [he]
  infer_instance

end FrameSquare

section Source
variable {X Y : Scheme.{0}} (i : X ⟶ Y) [IsClosedImmersion i]
  (L : X.Modules) {T : X.Opens}
  (t : L.restrict T.ι ≅ SheafOfModules.unit T.toScheme.ringCatSheaf)
  {U V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
  (hUT : i ⁻¹ᵁ U ≤ T) (h : V ≤ U)

/-- The genuine line frame commutes with the induced quotient coefficient map. -/
theorem sourceLineCoefficientFrame_coefficient_square :
    (sourceLineCoefficientFrame i L t U hU hUT).hom ≫
        affineQuotientCoefficientHom (Y.presheaf.map (homOfLE h).op).hom
          (RingHom.ker (i.app U).hom) (RingHom.ker (i.app V).hom)
          (immersionKernel_restriction_le i h) =
      actualSectionRestriction ((Scheme.Modules.pushforward i).obj L) h ≫
        (ModuleCat.restrictScalars (Y.presheaf.map (homOfLE h).op).hom).map
          (sourceLineCoefficientFrame i L t V hV
            ((i.preimage_mono h).trans hUT)).hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  exact (sourceLineCoefficientFrame_restrict i L t U hU hUT hV h s).symm

/-- Actual source-section base change commutes with the original quotient
endpoint tensor iso, for the original equations on the larger affine open. -/
theorem sourceLineCoefficientFrame_tensor_square
    (hρ : (Y.presheaf.map (homOfLE h).op).hom.Flat)
    {n : ℕ} (f : Fin n → Γ(Y, U))
    (hfU : familyIdeal f = RingHom.ker (i.app U).hom)
    (hfV : familyIdeal ((Y.presheaf.map (homOfLE h).op).hom ∘ f) =
      RingHom.ker (i.app V).hom) :
    (ModuleCat.extendScalars (Y.presheaf.map (homOfLE h).op).hom).map
        (sourceLineCoefficientFrame i L t U hU hUT).hom ≫
      (equationQuotientBaseChangeAtIdeal (Y.presheaf.map (homOfLE h).op).hom
        (RingHom.ker (i.app U).hom) (RingHom.ker (i.app V).hom) hρ f hfU hfV).hom =
      actualSectionBaseChange ((Scheme.Modules.pushforward i).obj L) h ≫
        (sourceLineCoefficientFrame i L t V hV
          ((i.preimage_mono h).trans hUT)).hom := by
  have hs := affineCoefficientLinearization_square
    (Y.presheaf.map (homOfLE h).op)
    (sourceLineCoefficientFrame i L t U hU hUT).hom
    (sourceLineCoefficientFrame i L t V hV ((i.preimage_mono h).trans hUT)).hom
    (actualSectionRestriction ((Scheme.Modules.pushforward i).obj L) h)
    (affineQuotientCoefficientHom (Y.presheaf.map (homOfLE h).op).hom
      (RingHom.ker (i.app U).hom) (RingHom.ker (i.app V).hom)
      (immersionKernel_restriction_le i h))
    (sourceLineCoefficientFrame_coefficient_square i L t hU hV hUT h)
  have hq : affineCoefficientLinearization (Y.presheaf.map (homOfLE h).op)
      (affineQuotientCoefficientHom (Y.presheaf.map (homOfLE h).op).hom
        (RingHom.ker (i.app U).hom) (RingHom.ker (i.app V).hom)
        (immersionKernel_restriction_le i h)) =
      (equationQuotientBaseChangeAtIdeal (Y.presheaf.map (homOfLE h).op).hom
        (RingHom.ker (i.app U).hom) (RingHom.ker (i.app V).hom) hρ f hfU hfV).hom :=
    affineQuotientCoefficientLinearization_eq _ _ _ _ hρ f hfU hfV
  rw [hq] at hs
  exact hs

include t hU hV hUT in
/-- This is the original tensor-section map, with invertibility proved using
its genuine line frame and actual quotient comparison. -/
theorem sourceLineSectionBaseChange_isIso
    (hρ : (Y.presheaf.map (homOfLE h).op).hom.Flat)
    {n : ℕ} (f : Fin n → Γ(Y, U))
    (hfU : familyIdeal f = RingHom.ker (i.app U).hom)
    (hfV : familyIdeal ((Y.presheaf.map (homOfLE h).op).hom ∘ f) =
      RingHom.ker (i.app V).hom) :
    IsIso (actualSectionBaseChange ((Scheme.Modules.pushforward i).obj L) h) :=
  isIso_of_coefficient_frame_square _ _ _ _ _
    (sourceLineCoefficientFrame_tensor_square i L t hU hV hUT h hρ f hfU hfV)

/-- The actual source-line tensor comparison, bundled after its invertibility proof. -/
def sourceLineSectionBaseChangeIso
    (hρ : (Y.presheaf.map (homOfLE h).op).hom.Flat)
    {n : ℕ} (f : Fin n → Γ(Y, U))
    (hfU : familyIdeal f = RingHom.ker (i.app U).hom)
    (hfV : familyIdeal ((Y.presheaf.map (homOfLE h).op).hom ∘ f) =
      RingHom.ker (i.app V).hom) :
    (ModuleCat.extendScalars (Y.presheaf.map (homOfLE h).op).hom).obj
        (ModuleCat.of Γ(Y, U) Γ((Scheme.Modules.pushforward i).obj L, U)) ≅
      ModuleCat.of Γ(Y, V) Γ((Scheme.Modules.pushforward i).obj L, V) := by
  letI := sourceLineSectionBaseChange_isIso i L t hU hV hUT h hρ f hfU hfV
  exact asIso (actualSectionBaseChange ((Scheme.Modules.pushforward i).obj L) h)

end Source

section Omega
variable (R : Type) [CommRing R] (N : ℕ)
  {U V : (space R N).Opens} (a : Fin (N + 1))
  (ha : U ≤ stdOpen R N a) (h : V ≤ U)

/-- The original omega frame commutes with actual scalar coefficient restriction. -/
theorem omegaCoefficientFrame_coefficient_square :
    (omegaCoefficientFrame R N U a ha).hom ≫
        affineScalarCoefficientHom ((space R N).presheaf.map (homOfLE h).op) =
      actualSectionRestriction (omegaPN R N) h ≫
        (ModuleCat.restrictScalars ((space R N).presheaf.map (homOfLE h).op).hom).map
          (omegaCoefficientFrame R N V a (h.trans ha)).hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  exact (omegaCoefficientFrame_restrict R N U a ha h s).symm

/-- The actual omega section tensor map commutes with its scalar endpoint iso. -/
theorem omegaCoefficientFrame_tensor_square :
    (ModuleCat.extendScalars ((space R N).presheaf.map (homOfLE h).op).hom).map
        (omegaCoefficientFrame R N U a ha).hom ≫
      (equationTermExtendScalarsIso ((space R N).presheaf.map (homOfLE h).op).hom 0 0).hom =
      actualSectionBaseChange (omegaPN R N) h ≫
        (omegaCoefficientFrame R N V a (h.trans ha)).hom := by
  have hs := affineCoefficientLinearization_square
    ((space R N).presheaf.map (homOfLE h).op)
    (omegaCoefficientFrame R N U a ha).hom
    (omegaCoefficientFrame R N V a (h.trans ha)).hom
    (actualSectionRestriction (omegaPN R N) h)
    (affineScalarCoefficientHom ((space R N).presheaf.map (homOfLE h).op))
    (omegaCoefficientFrame_coefficient_square R N a ha h)
  rw [affineScalarCoefficientLinearization_eq] at hs
  exact hs

include a ha in
/-- Invertibility is proved for the independently defined omega tensor map. -/
theorem omegaSectionBaseChange_isIso :
    IsIso (actualSectionBaseChange (omegaPN R N) h) :=
  isIso_of_coefficient_frame_square _ _ _ _ _
    (omegaCoefficientFrame_tensor_square R N a ha h)

/-- The same actual omega section map, bundled as an isomorphism. -/
def omegaSectionBaseChangeIso :
    (ModuleCat.extendScalars ((space R N).presheaf.map (homOfLE h).op).hom).obj
        (ModuleCat.of Γ(space R N, U) Γ(omegaPN R N, U)) ≅
      ModuleCat.of Γ(space R N, V) Γ(omegaPN R N, V) := by
  letI := omegaSectionBaseChange_isIso R N a ha h
  exact asIso (actualSectionBaseChange (omegaPN R N) h)

end Omega
end ArithCoh.SerreLambda
