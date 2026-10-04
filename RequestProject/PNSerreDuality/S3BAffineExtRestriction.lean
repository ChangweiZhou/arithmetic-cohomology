module

public import RequestProject.PNSerreDuality.S3BAffineDualRow
public import RequestProject.PNSerreDuality.S3BAffineSectionBaseChange
public import RequestProject.SerreLambda.AffineResolutionBaseChange
public import RequestProject.SerreLambda.ExtAtlasRestrictionEquations

/-! Restriction naturality of the actual omega-valued S3B Hom row and its
modern Ext classes. All resolution terms and the original section maps are
retained. The terminal square is proved on tensor generators from genuine
twist multiplication, rather than supplied as a compatibility hypothesis. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Opposite
open ArithCoh.Projective ArithCoh.TwistGeneration ArithCoh.SerreLambda
open scoped TensorProduct ChangeOfRings

namespace ArithCoh.PNSerre

variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F : (space R N).Modules) [F.IsFinitePresentation]
  {U V : (space R N).Opens} (h : V ≤ U)
  (a : Fin (N + 1)) (ha : U ≤ stdOpen R N a)

/-- The row element exposed as its literal section-linear morphism. -/
def s3bAffineHomRowTermHom (W : (space R N).Opens)
    (b : Fin (N + 1)) (hb : W ≤ stdOpen R N b) (q : ℕ)
    (y : Γ(s3bAffineDualTerm R N F q, W)) :
    ModuleCat.of Γ(space R N, W) Γ(resolutionTerm R N F q, W) ⟶
      ModuleCat.of Γ(space R N, W) Γ(omegaPN R N, W) :=
  s3bAffineHomRowTermEquiv R N F W b hb q y

/-- Literal restriction of the actual omega-valued Hom evaluation. -/
theorem s3bAffineHomRowTermEquiv_res (q : ℕ)
    (y : Γ(s3bAffineDualTerm R N F q, U))
    (x : Γ(resolutionTerm R N F q, U)) :
    (omegaPN R N).presheaf.map (homOfLE h).op
        (s3bAffineHomRowTermHom R N F U a ha q y x) =
      s3bAffineHomRowTermHom R N F V a (h.trans ha) q
        ((s3bAffineDualTerm R N F q).presheaf.map (homOfLE h).op y)
        ((resolutionTerm R N F q).presheaf.map (homOfLE h).op x) :=
  twistSumSectionHomEquiv_res
    (fun _ : Fin (resolutionPresentation R N F q).rank =>
      -((resolutionPresentation R N F q).degree : ℤ))
    (-((N : ℤ) + 1)) a ha h y x

/-- The required terminal Hom square follows on each `1 ⊗ x` from the
original sheaf restriction law for twist multiplication. -/
theorem s3bAffineHomRowTermEquiv_baseChange (q : ℕ)
    (y : Γ(s3bAffineDualTerm R N F q, U)) :
    (s3bAffineSectionBaseChangeMap R N F h).f q ≫
        s3bAffineHomRowTermEquiv R N F V a (h.trans ha) q
          ((s3bAffineDualTerm R N F q).presheaf.map (homOfLE h).op y) =
      (ModuleCat.extendScalars ((space R N).presheaf.map (homOfLE h).op).hom).map
          (s3bAffineHomRowTermEquiv R N F U a ha q y) ≫
        actualSectionBaseChange (omegaPN R N) h := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  change s3bAffineHomRowTermHom R N F V a (h.trans ha) q
      ((s3bAffineDualTerm R N F q).presheaf.map (homOfLE h).op y)
      (actualSectionBaseChange (resolutionTerm R N F q) h
        ((1 : Γ(space R N, V)) ⊗ₜ[Γ(space R N, U),
          ((space R N).presheaf.map (homOfLE h).op).hom] x)) =
    actualSectionBaseChange (omegaPN R N) h
      ((ModuleCat.extendScalars ((space R N).presheaf.map (homOfLE h).op).hom).map
        (s3bAffineHomRowTermHom R N F U a ha q y)
        ((1 : Γ(space R N, V)) ⊗ₜ[Γ(space R N, U),
          ((space R N).presheaf.map (homOfLE h).op).hom] x))
  rw [actualSectionBaseChange_one_tmul, ModuleCat.ExtendScalars.map_tmul,
    actualSectionBaseChange_one_tmul]
  exact (s3bAffineHomRowTermEquiv_res R N F h a ha q y x).symm

/-- The independently defined all-column transpose commutes with actual
section restriction. -/
theorem s3bAffineDualDifferential_res (q : ℕ)
    (y : Γ(s3bAffineDualTerm R N F q, U)) :
    (s3bAffineDualTerm R N F (q + 1)).presheaf.map (homOfLE h).op
        (s3bAffineDualDifferential R N F U a ha q y) =
      s3bAffineDualDifferential R N F V a (h.trans ha) q
        ((s3bAffineDualTerm R N F q).presheaf.map (homOfLE h).op y) :=
  twistSumSectionTranspose_res (s3bTwistDifferential R N F q)
    (-((N : ℤ) + 1)) a ha h y

/-- A closed actual row representative restricts to a closed representative;
closedness on the smaller affine is proved, not assumed. -/
theorem s3bAffineHomRowTermEquiv_res_closed (q : ℕ)
    (y : Γ(s3bAffineDualTerm R N F q, U))
    (hy : (s3bAffineSectionComplex R N F U).d (q + 1) q ≫
      s3bAffineHomRowTermEquiv R N F U a ha q y = 0) :
    (s3bAffineSectionComplex R N F V).d (q + 1) q ≫
      s3bAffineHomRowTermEquiv R N F V a (h.trans ha) q
        ((s3bAffineDualTerm R N F q).presheaf.map (homOfLE h).op y) = 0 := by
  have hd : s3bAffineDualDifferential R N F U a ha q y = 0 := by
    apply (s3bAffineHomRowTermEquiv R N F U a ha (q + 1)).injective
    rw [map_zero, ← s3bAffineHomRowTermEquiv_d]
    exact hy
  change (s3bAffineHomRow R N F V).d q (q + 1)
    (s3bAffineHomRowTermEquiv R N F V a (h.trans ha) q
      ((s3bAffineDualTerm R N F q).presheaf.map (homOfLE h).op y)) = 0
  rw [s3bAffineHomRowTermEquiv_d, ← s3bAffineDualDifferential_res R N F h a ha,
    hd, map_zero, map_zero]

variable (hU : IsAffineOpen U) (hV : IsAffineOpen V)

/-- The actual restriction of every S3B column, with its actual augmentation,
is a comparison from the genuinely scalar-extended projective resolution. -/
def s3bAffineSectionResolutionBaseChangeHom :
    ProjectiveResolution.Hom
      (affineResolutionExtendScalars
        ((space R N).presheaf.map (homOfLE h).op).hom
        (affineOpenRestriction_flat hU hV h)
        (s3bAffineSectionResolution R N F U hU a ha))
      (s3bAffineSectionResolution R N F V hV a (h.trans ha))
      (actualSectionBaseChange F h) where
  hom := s3bAffineSectionBaseChangeMap R N F h
  hom_f_zero_comp_π_f_zero := by
    rw [affineResolutionExtendScalars_π_f_zero]
    exact s3bAffineSectionBaseChangeMap_augmentation R N F h

/-- Genuine two-variable Ext naturality for a closed actual S3B Hom-row
representative. The coefficient remains omega, and both boundary maps are
the independently defined adjoints of actual section restriction. -/
theorem s3bAffineHomRow_extMk_restriction (q : ℕ)
    (y : Γ(s3bAffineDualTerm R N F q, U))
    (hy : (s3bAffineSectionComplex R N F U).d (q + 1) q ≫
      s3bAffineHomRowTermEquiv R N F U a ha q y = 0) :
    (Ext.mk₀ (actualSectionBaseChange F h)).comp
        ((s3bAffineSectionResolution R N F V hV a (h.trans ha)).extMk
          (s3bAffineHomRowTermEquiv R N F V a (h.trans ha) q
            ((s3bAffineDualTerm R N F q).presheaf.map (homOfLE h).op y))
          (q + 1) rfl (s3bAffineHomRowTermEquiv_res_closed R N F h a ha q y hy))
        (zero_add q) =
      (equationExtExtendScalars
        ((space R N).presheaf.map (homOfLE h).op).hom
        (affineOpenRestriction_flat hU hV h)
        ((s3bAffineSectionResolution R N F U hU a ha).extMk
          (s3bAffineHomRowTermEquiv R N F U a ha q y) (q + 1) rfl hy)).comp
        (Ext.mk₀ (actualSectionBaseChange (omegaPN R N) h)) (add_zero q) := by
  exact equationExtExtendScalars_extMk_naturality
    ((space R N).presheaf.map (homOfLE h).op).hom
    (affineOpenRestriction_flat hU hV h)
    (s3bAffineSectionResolution R N F U hU a ha)
    (s3bAffineSectionResolution R N F V hV a (h.trans ha))
    (actualSectionBaseChange F h) (s3bAffineSectionBaseChangeMap R N F h)
    (s3bAffineSectionBaseChangeMap_augmentation R N F h)
    (actualSectionBaseChange (omegaPN R N) h)
    (s3bAffineHomRowTermEquiv R N F U a ha q y)
    (s3bAffineHomRowTermEquiv R N F V a (h.trans ha) q
      ((s3bAffineDualTerm R N F q).presheaf.map (homOfLE h).op y))
    hy (s3bAffineHomRowTermEquiv_res_closed R N F h a ha q y hy)
    (s3bAffineHomRowTermEquiv_baseChange R N F h a ha q y)

/-- The prescribed Hom-homology-to-Ext comparison commutes with restriction
on every actual closed complementary-twist row representative. -/
theorem s3bAffineHomRowExtEquiv_restriction (q : ℕ)
    (y : Γ(s3bAffineDualTerm R N F q, U))
    (hy : (s3bAffineSectionComplex R N F U).d (q + 1) q ≫
      s3bAffineHomRowTermEquiv R N F U a ha q y = 0) :
    (Ext.mk₀ (actualSectionBaseChange F h)).comp
        (s3bAffineHomRowExtEquiv R N F V hV a (h.trans ha) q
          ((s3bAffineSectionResolution R N F V hV a (h.trans ha)).linearYonedaHomologyClass
            (s3bAffineHomRowTermEquiv R N F V a (h.trans ha) q
              ((s3bAffineDualTerm R N F q).presheaf.map (homOfLE h).op y))
            (s3bAffineHomRowTermEquiv_res_closed R N F h a ha q y hy)))
        (zero_add q) =
      (equationExtExtendScalars
        ((space R N).presheaf.map (homOfLE h).op).hom
        (affineOpenRestriction_flat hU hV h)
        (s3bAffineHomRowExtEquiv R N F U hU a ha q
          ((s3bAffineSectionResolution R N F U hU a ha).linearYonedaHomologyClass
            (s3bAffineHomRowTermEquiv R N F U a ha q y) hy))).comp
        (Ext.mk₀ (actualSectionBaseChange (omegaPN R N) h)) (add_zero q) := by
  rw [s3bAffineHomRowExtEquiv_class, s3bAffineHomRowExtEquiv_class]
  exact s3bAffineHomRow_extMk_restriction R N F h a ha hU hV q y hy

end ArithCoh.PNSerre
