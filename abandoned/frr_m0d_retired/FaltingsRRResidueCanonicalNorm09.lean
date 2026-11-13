import FaltingsRRResidueCanonicalNorm08

/-!
# Residue norm on `omegaAdj`: chart-independence, part IX (changing the refinement)

For two principal refinements `(a, r)` and `(a', r')` of the same chart `i`, with the same
regular-immersion chart `k`, and a common affine open `W` in both ranges, the Kähler images
in `Ω[Γ(W)]` of the two explicit frame differentials agree
(`principalKaehlerMap_frameDifferential_indep`).
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite NumberField
open ArithCoh.RelativeCanonical ArithCoh.Archimedean
open scoped TensorProduct ChangeOfRings

namespace ArithCoh.Faltings.ResidueCanonicalNorm

section Generic

open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreNormalDeterminantFrame
open ArithCoh.Archimedean.ComplexFibreAmbientDifferentialFrame

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (i : Fin (C.dimension + 1)) {R : CommRingCat.{0}} [Algebra ℂ R]
  (k : C.regularImmersion.ι)
  (hSmooth : SmoothOfRelativeDimension 1
    (genericFibreMap C.toProjectiveFlatRelativeCurve))

local instance : Algebra ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    (complexFibreCurveChartOpen C.toProjectiveFlatRelativeCurve σ i)

/-- The Kähler projection on the common receiver of a refinement `F`. -/
abbrev commonProjection (F : chartRing C.toProjectiveFlatRelativeCurve σ i ⟶ R) :=
  (ModuleCat.extendScalars F.hom).map (ModuleCat.ofHom (X := polynomialAmbientModule
      C.toProjectiveFlatRelativeCurve σ i)
    (Y := ModuleCat.of (chartRing C.toProjectiveFlatRelativeCurve σ i)
      (KaehlerDifferential ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i)))
    (complexFibreCoordinatePolynomialExtension C.toProjectiveFlatRelativeCurve σ i).toKaehler)

include hSmooth in
/-- Two equal refinement maps, with any lifts, give the same Kähler value of the
frame lifts. -/
theorem commonFrameLift_value_eq
    (F F' : chartRing C.toProjectiveFlatRelativeCurve σ i ⟶ R) (hFF : F = F')
    [IsOpenImmersion (Spec.map F)] [IsOpenImmersion (Spec.map F')]
    (aR : Spec R ⟶ (conormalCover C k).toScheme) (aR' : Spec R ⟶ (conormalCover C k).toScheme)
    (hR : refinedChartMap C.toProjectiveFlatRelativeCurve σ i F ≫
      complexFibreι C.toProjectiveFlatRelativeCurve σ = aR ≫ (conormalCover C k).ι)
    (hR' : refinedChartMap C.toProjectiveFlatRelativeCurve σ i F' ≫
      complexFibreι C.toProjectiveFlatRelativeCurve σ = aR' ≫ (conormalCover C k).ι)
    (qR : Module.Basis (Fin 1) R ((ModuleCat.extendScalars F.hom).obj
      (ModuleCat.of (chartRing C.toProjectiveFlatRelativeCurve σ i)
        (KaehlerDifferential ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i)))))
    (hF : ∀ c : ℂ, F (algebraMap ℂ _ c) = algebraMap ℂ R c)
    (hF' : ∀ c : ℂ, F' (algebraMap ℂ _ c) = algebraMap ℂ R c)
    (y : extendedAmbientModule C.toProjectiveFlatRelativeCurve σ i F)
    (y' : extendedAmbientModule C.toProjectiveFlatRelativeCurve σ i F')
    (hy : IsCommonFrameLift C σ i F k aR hR y) (hy' : IsCommonFrameLift C σ i F' k aR' hR' y') :
    commonKaehlerMap F hF (commonProjection C σ i F y) =
      commonKaehlerMap F' hF' (commonProjection C σ i F' y') := by
  subst hFF
  have ha : aR = aR' := (cancel_mono (conormalCover C k).ι).mp (hR.symm.trans hR')
  subst ha
  exact congrArg (commonKaehlerMap F hF)
    (commonFrameLift_unique C σ i F k aR hR hSmooth qR y y' hy hy')

end Generic

section NestedIso

variable {A S T R : CommRingCat.{0}} (f : A ⟶ S) (g : S ⟶ T) (τ : T ⟶ R)

/-- `nestedToCommon` is an isomorphism. -/
def nestedToCommonIso (X : ModuleCat.{0} A) :
    (ModuleCat.extendScalars τ.hom).obj
        ((ModuleCat.extendScalars g.hom).obj ((ModuleCat.extendScalars f.hom).obj X)) ≅
      (ModuleCat.extendScalars ((f ≫ g) ≫ τ).hom).obj X :=
  (ModuleCat.extendScalars τ.hom).mapIso ((ModuleCat.extendScalarsComp f.hom g.hom).symm.app X) ≪≫
    (ModuleCat.extendScalarsComp (f ≫ g).hom τ.hom).symm.app X

theorem nestedToCommonIso_hom (X : ModuleCat.{0} A) :
    (nestedToCommonIso f g τ X).hom = nestedToCommon f g τ X := rfl

/-- A rank-one basis of the nested module gives one of the common receiver. -/
def nestedToCommonBasis {X : ModuleCat.{0} A}
    (q : Module.Basis (Fin 1) T ((ModuleCat.extendScalars g.hom).obj
      ((ModuleCat.extendScalars f.hom).obj X))) :
    Module.Basis (Fin 1) R ((ModuleCat.extendScalars ((f ≫ g) ≫ τ).hom).obj X) := by
  letI : Algebra T R := τ.hom.toAlgebra
  exact (q.baseChange R).map ((LinearEquiv.refl R (R ⊗[T] ((ModuleCat.extendScalars g.hom).obj
      ((ModuleCat.extendScalars f.hom).obj X))) :
      R ⊗[T] ((ModuleCat.extendScalars g.hom).obj ((ModuleCat.extendScalars f.hom).obj X)) ≃ₗ[R]
        (ModuleCat.extendScalars τ.hom).obj
          ((ModuleCat.extendScalars g.hom).obj ((ModuleCat.extendScalars f.hom).obj X))).trans
    (nestedToCommonIso f g τ X).toLinearEquiv)

end NestedIso

section Principal

open ArithCoh.Curves ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreNestedAdjunctionReceiver
open ArithCoh.Archimedean.ComplexFibreNormalizedNestedAdjunction
open ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunction
open ArithCoh.Archimedean.CommonAdjunctionAnalyticRefinement
open ArithCoh.Archimedean.ComplexFibreAmbientDifferentialFrame

variable {K : Type} [Field K] [NumberField K]
variable (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1))
local instance : Algebra ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    (complexFibreCurveChartOpen C.toProjectiveFlatRelativeCurve σ i)
variable (a : chartRing C.toProjectiveFlatRelativeCurve σ i) (r : principalRing C σ i a)
local instance : Algebra ℂ (principalRing C σ i a) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ) _
local instance : Algebra ℂ (localizedRing C σ i a r) :=
  ((algebraMap (principalRing C σ i a) (Localization.Away r)).comp
    (algebraMap ℂ (principalRing C σ i a))).toAlgebra
variable (k : C.regularImmersion.ι)
variable (b : Spec (localizedRing C σ i a r) ⟶ (conormalCover C k).toScheme)
variable (h : refinedChartMap C.toProjectiveFlatRelativeCurve σ i
    (principalRestriction C σ i a ≫ localizationMap C σ i a r) ≫
      complexFibreι C.toProjectiveFlatRelativeCurve σ = b ≫ (conormalCover C k).ι)
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
variable (q : Module.Basis (Fin 1) (localizedRing C σ i a r)
  (nestedKaehlerModule C σ i (principalRestriction C σ i a) (localizationMap C σ i a r)))
variable (W : (complexFibre C.toProjectiveFlatRelativeCurve σ).Opens) (hW : IsAffineOpen W)
variable (hRange : W ≤ (refinedChartMap C.toProjectiveFlatRelativeCurve σ i
    (principalRestriction C σ i a ≫ localizationMap C σ i a r)).opensRange)
local instance : Algebra ℂ Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ) W

attribute [-instance] OreLocalization.instSMulOfIsScalarTower

/-- **Common frame lift of a principal refinement.** -/
theorem exists_principalCommonFrameLift :
    ∃ y : extendedAmbientModule C.toProjectiveFlatRelativeCurve σ i
        ((principalRestriction C σ i a ≫ localizationMap C σ i a r) ≫
          principalCommonMap C σ i a r W hW hRange),
      IsCommonFrameLift C σ i _ k (Spec.map (principalCommonMap C σ i a r W hW hRange) ≫ b)
        (OriginalConormalFrameRefinement.factorization C σ i _
          (principalCommonMap C σ i a r W hW hRange) k b h) y ∧
      principalKaehlerMap C σ i a r W hW hRange (frameDifferential C σ i a r k b h hSmooth q) =
        principalCommonKaehlerMap C σ i a r W hW hRange (commonProjection C σ i _ y) := by
  obtain ⟨x, hx1, hx2⟩ := exists_frameLift C σ i (principalRestriction C σ i a)
    (localizationMap C σ i a r) k b h hSmooth q
  refine ⟨_, nestedToCommon_frameWedge C σ i (principalRestriction C σ i a)
    (localizationMap C σ i a r) (principalCommonMap C σ i a r W hW hRange) k b h x hx2, ?_⟩
  change principalKaehlerMap C σ i a r W hW hRange (principalKaehlerReceiverEquiv C σ i a r
    (normalizedNestedAdjunction C σ i _ _ k b h hSmooth q _)) = _
  rw [← hx1, kaehlerMap_receiver, nestedToCommon_kaehlerProjection]

theorem principalCommon_composite_eq (a' : chartRing C.toProjectiveFlatRelativeCurve σ i)
    (r' : principalRing C σ i a')
    (hRange' : W ≤ (refinedChartMap C.toProjectiveFlatRelativeCurve σ i
      (principalRestriction C σ i a' ≫ localizationMap C σ i a' r')).opensRange) :
    (principalRestriction C σ i a ≫ localizationMap C σ i a r) ≫
        principalCommonMap C σ i a r W hW hRange =
      (principalRestriction C σ i a' ≫ localizationMap C σ i a' r') ≫
        principalCommonMap C σ i a' r' W hW hRange' := by
  apply Spec.map_injective
  apply (cancel_mono (complexFibreCurveChart_isAffineOpen C.toProjectiveFlatRelativeCurve σ i).fromSpec).1
  rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc]
  change Spec.map (principalCommonMap C σ i a r W hW hRange) ≫
      refinedChartMap C.toProjectiveFlatRelativeCurve σ i
        (principalRestriction C σ i a ≫ localizationMap C σ i a r) =
    Spec.map (principalCommonMap C σ i a' r' W hW hRange') ≫
      refinedChartMap C.toProjectiveFlatRelativeCurve σ i
        (principalRestriction C σ i a' ≫ localizationMap C σ i a' r')
  rw [commonRefinementRingMap_spec_comp, commonRefinementRingMap_spec_comp]

/-- **Changing the principal refinement** (fixed `i`, `k`). The Kähler images in
`Ω[Γ(W)]` of the frame differentials of two principal refinements agree. -/
theorem principalKaehlerMap_frameDifferential_indep
    (a' : chartRing C.toProjectiveFlatRelativeCurve σ i) (r' : principalRing C σ i a')
    (b' : Spec (localizedRing C σ i a' r') ⟶ (conormalCover C k).toScheme)
    (h' : refinedChartMap C.toProjectiveFlatRelativeCurve σ i
      (principalRestriction C σ i a' ≫ localizationMap C σ i a' r') ≫
        complexFibreι C.toProjectiveFlatRelativeCurve σ = b' ≫ (conormalCover C k).ι)
    (q' : Module.Basis (Fin 1) (localizedRing C σ i a' r')
      (nestedKaehlerModule C σ i (principalRestriction C σ i a') (localizationMap C σ i a' r')))
    (hRange' : W ≤ (refinedChartMap C.toProjectiveFlatRelativeCurve σ i
      (principalRestriction C σ i a' ≫ localizationMap C σ i a' r')).opensRange) :
    principalKaehlerMap C σ i a r W hW hRange (frameDifferential C σ i a r k b h hSmooth q) =
      principalKaehlerMap C σ i a' r' W hW hRange'
        (frameDifferential C σ i a' r' k b' h' hSmooth q') := by
  obtain ⟨y, hy, e⟩ := exists_principalCommonFrameLift C σ i a r k b h hSmooth q W hW hRange
  obtain ⟨y', hy', e'⟩ := exists_principalCommonFrameLift C σ i a' r' k b' h' hSmooth q' W hW hRange'
  rw [e, e']
  exact commonFrameLift_value_eq C σ i k hSmooth _ _
    (principalCommon_composite_eq C σ i a r W hW hRange a' r' hRange') _ _ _ _
    (nestedToCommonBasis (principalRestriction C σ i a) (localizationMap C σ i a r)
      (principalCommonMap C σ i a r W hW hRange) q) _ _ y y' hy hy'

end Principal

end ArithCoh.Faltings.ResidueCanonicalNorm
