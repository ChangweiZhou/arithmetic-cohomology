import FaltingsRRResidueCanonicalNorm
import FaltingsOriginalPullbackUnitNaturality
import RequestProject.Archimedean.AffineTildePullbackSectionNormalization

/-!
# Residue norm on `omegaAdj`: chart-independence, part II (changing the common open)

Generic part: for an open immersion `f : Spec T ⟶ X`, a presentation
`J : L.restrict f ≅ tilde M` and an affine `W` in the image, the section extension
isomorphism `Γ(L,W) ≅ Γ(X,W) ⊗[T] M` sends the restriction of the chart generator
`J⁻¹(m)` to `1 ⊗ m` (`sectionExtensionIso_generator`); hence these generators span
(`extendScalars_iso_induction`).

Specialization: `actualSectionDifferentialEquiv` sends the generator of `m` to the
image of `m` in Kähler differentials (`actualSectionDifferentialEquiv_generator`),
and for `W' ≤ W` the Kähler value of the restricted section equals the original
one (`actualSectionDifferentialEquiv_eval_restrict`,
`actualRRResidueCanonicalChartValue_restrict`).
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite NumberField
open ArithCoh.RelativeCanonical
open scoped TensorProduct ChangeOfRings
local macro "rrSections%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Archimedean.CommonRefinedAdjunctionSections
    (`ArithCoh.Archimedean.CommonRefinedAdjunctionSections ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.ResidueCanonicalNorm

section Generic

variable {X : Scheme.{0}} {T : CommRingCat.{0}} (L : X.Modules)
  (f : Spec T ⟶ X) [IsOpenImmersion f] (M : ModuleCat.{0} T) (J : L.restrict f ≅ tilde M)

/-- The section of `L` over the image of the chart corresponding to `m`. -/
def chartGenerator (m : M) : Γ(L, f ''ᵁ ⊤) := J.inv.app ⊤ (tilde.toOpen M ⊤ m)

theorem originalAffineSectionsLinearIso_inv_apply (W : X.Opens) (hW : IsAffineOpen W)
    {V : X.Opens} (hV : W ≤ V) (x : Γ(L, V)) :
    (ArithCoh.Archimedean.originalAffineSectionsLinearIso L W hW).inv
        (L.presheaf.map (homOfLE hV).op x) =
      L.presheaf.map (homOfLE (show W.ι ''ᵁ (hW.isoSpec.inv ''ᵁ ⊤) ≤ V by
        rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.opensRange_of_isIso,
          Scheme.Opens.ι_image_top]; exact hV)).op x := by
  have key : (ArithCoh.Archimedean.originalAffineSectionsLinearIso L W hW).hom
      (L.presheaf.map (homOfLE (show W.ι ''ᵁ (hW.isoSpec.inv ''ᵁ ⊤) ≤ V by
        rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.opensRange_of_isIso,
          Scheme.Opens.ι_image_top]; exact hV)).op x) = L.presheaf.map (homOfLE hV).op x := by
    change (L.presheaf.map _ ≫ L.presheaf.map _) (L.presheaf.map _ x) = _
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp]
    rfl
  rw [← key, Iso.hom_inv_id_apply]

/-- Restriction followed by the restriction/pullback comparison is the
pulled-back top section. -/
theorem restrictFunctorIsoPullback_hom_top {Y Z : Scheme.{0}} (j : Y ⟶ Z) [IsOpenImmersion j]
    (N : Z.Modules) (s : Γ(N, ⊤)) :
    ((Scheme.Modules.restrictFunctorIsoPullback j).hom.app N).app ⊤
        (N.presheaf.map (homOfLE (le_top : j ''ᵁ ⊤ ≤ ⊤)).op s) =
      pullbackSectionTop j N ⊤ (by simp only [Scheme.Hom.preimage_top]; exact le_rfl) s := by
  let φ := (Scheme.Modules.restrictFunctorIsoPullback j).hom.app N
  have hu : ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app N).app ⊤ s =
      φ.app (j ⁻¹ᵁ ⊤) (N.presheaf.map (homOfLE (j.image_preimage_le ⊤)).op s) := by
    rw [← ArithCoh.Archimedean.originalRestrictPullback_unit_section j N ⊤ s]
    exact (congrArg (fun q => q.app (j ⁻¹ᵁ ⊤)
      (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app N).app ⊤ s))
      ((Scheme.Modules.restrictFunctorIsoPullback j).inv_hom_id_app N)).symm
  unfold pullbackSectionTop
  rw [hu]
  have hn : ((Scheme.Modules.pullback j).obj N).presheaf.map (homOfLE (show (⊤ : Y.Opens) ≤ j ⁻¹ᵁ ⊤ by
        simp only [Scheme.Hom.preimage_top]; exact le_rfl)).op
        (φ.app (j ⁻¹ᵁ ⊤) (N.presheaf.map (homOfLE (j.image_preimage_le ⊤)).op s)) =
      φ.app ⊤ ((N.restrict j).presheaf.map (homOfLE (show (⊤ : Y.Opens) ≤ j ⁻¹ᵁ ⊤ by
        simp only [Scheme.Hom.preimage_top]; exact le_rfl)).op
        (N.presheaf.map (homOfLE (j.image_preimage_le ⊤)).op s)) := by
    have := congrArg (fun z => z (N.presheaf.map (homOfLE (j.image_preimage_le ⊤)).op s))
      (φ.mapPresheaf.naturality (homOfLE (show (⊤ : Y.Opens) ≤ j ⁻¹ᵁ ⊤ by
        simp only [Scheme.Hom.preimage_top]; exact le_rfl)).op)
    simp only [ConcreteCategory.comp_apply] at this
    exact this.symm
  refine Eq.trans ?_ hn.symm
  change _ = φ.app ⊤ ((N.presheaf.map _ ≫ N.presheaf.map _) s)
  rw [← Functor.map_comp]
  rfl

theorem sectionRestrictionIso_generator (W : X.Opens) (hW : IsAffineOpen W) (α : T ⟶ Γ(X,W))
    [IsOpenImmersion (Spec.map α)] (hα : Spec.map α ≫ f = hW.fromSpec)
    (hWf : W.ι ''ᵁ (hW.isoSpec.inv ''ᵁ ⊤) ≤ f ''ᵁ ⊤) (m : M) :
    ((rrSections% sectionRestrictionIso) L f M J W hW α hα).hom.app ⊤
      (L.presheaf.map (homOfLE hWf).op (chartGenerator L f M J m)) =
    tilde.toOpen ((ModuleCat.extendScalars α.hom).obj M) ⊤ ((1 : Γ(X,W)) ⊗ₜ[T, α.hom] m) := by
  simp only [rrSections% sectionRestrictionIso.eq_1, Iso.trans_hom, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply]
  have h1 : ((Scheme.Modules.restrictFunctorComp (Spec.map α) f).app L).hom.app ⊤
      (((Scheme.Modules.restrictFunctorCongr hα.symm).app L).hom.app ⊤
        (((Scheme.Modules.restrictFunctorComp hW.isoSpec.inv W.ι).app L).symm.hom.app ⊤
          (L.presheaf.map (homOfLE hWf).op (chartGenerator L f M J m)))) =
      (L.restrict f).presheaf.map (homOfLE (le_top : Spec.map α ''ᵁ ⊤ ≤ ⊤)).op
        (chartGenerator L f M J m) := by
    change (L.presheaf.map _ ≫ L.presheaf.map _ ≫ L.presheaf.map _ ≫ L.presheaf.map _)
      (chartGenerator L f M J m) = L.presheaf.map _ (chartGenerator L f M J m)
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
    rfl
  erw [h1]
  have h2 : ((Scheme.Modules.restrictFunctor (Spec.map α)).mapIso J).hom.app ⊤
      ((L.restrict f).presheaf.map (homOfLE (le_top : Spec.map α ''ᵁ ⊤ ≤ ⊤)).op
        (chartGenerator L f M J m)) =
      (tilde M).presheaf.map (homOfLE (le_top : Spec.map α ''ᵁ ⊤ ≤ ⊤)).op
        (tilde.toOpen M ⊤ m) := by
    change J.hom.app _ _ = _
    have hn := congrArg (fun z => z (chartGenerator L f M J m))
      (J.hom.mapPresheaf.naturality (homOfLE (le_top : Spec.map α ''ᵁ ⊤ ≤ ⊤)).op)
    refine hn.trans ?_
    change (tilde M).presheaf.map _ (J.hom.app ⊤ (J.inv.app ⊤ (tilde.toOpen M ⊤ m))) = _
    congr 1
    exact congrArg (fun q => q.app ⊤ (tilde.toOpen M ⊤ m)) J.inv_hom_id
  erw [h2]
  change ((affineTildePullbackIso α).hom.app M).app ⊤
    (((Scheme.Modules.restrictFunctorIsoPullback (Spec.map α)).hom.app (tilde M)).app ⊤
      ((tilde M).presheaf.map (homOfLE (le_top : Spec.map α ''ᵁ ⊤ ≤ ⊤)).op
        (tilde.toOpen M ⊤ m))) = _
  exact (congrArg (fun z => ((affineTildePullbackIso α).hom.app M).app ⊤ z)
    (restrictFunctorIsoPullback_hom_top (Spec.map α) (tilde M) (tilde.toOpen M ⊤ m))).trans
    (affineTildePullbackIso_sectionTop α M m)

/-- Generator formula: the section extension isomorphism sends the restriction
of the chart generator attached to `m` to `1 ⊗ m`. -/
theorem sectionExtensionIso_generator (W : X.Opens) (hW : IsAffineOpen W) (α : T ⟶ Γ(X,W))
    [IsOpenImmersion (Spec.map α)] (hα : Spec.map α ≫ f = hW.fromSpec)
    (hWf : W ≤ f ''ᵁ ⊤) (m : M) :
    ((rrSections% sectionExtensionIso) L f M J W hW α hα).hom
      (L.presheaf.map (homOfLE hWf).op (chartGenerator L f M J m)) =
    ((1 : Γ(X,W)) ⊗ₜ[T, α.hom] m : (ModuleCat.extendScalars α.hom).obj M) := by
  simp only [rrSections% sectionExtensionIso.eq_1, Iso.trans_hom, ConcreteCategory.comp_apply,
    Iso.symm_hom]
  rw [originalAffineSectionsLinearIso_inv_apply]
  change (tilde.isoTop _).inv
    (((rrSections% sectionRestrictionIso) L f M J W hW α hα).hom.app ⊤ _) = _
  rw [sectionRestrictionIso_generator]
  exact (tilde.isoTop _).hom_inv_id_apply _

/-- The common refinement ring map is compatible with shrinking the common open. -/
theorem commonRefinementRingMap_restrict {W W' : X.Opens} (hW : IsAffineOpen W)
    (hW' : IsAffineOpen W') (hRange : W ≤ f.opensRange) (hRange' : W' ≤ f.opensRange)
    (hWW : W' ≤ W) :
    ArithCoh.Archimedean.CommonAdjunctionAnalyticRefinement.commonRefinementRingMap f W' hW' hRange' =
      ArithCoh.Archimedean.CommonAdjunctionAnalyticRefinement.commonRefinementRingMap f W hW hRange ≫
        X.presheaf.map (homOfLE hWW).op := by
  apply Spec.map_injective
  rw [← cancel_mono f,
    ArithCoh.Archimedean.CommonAdjunctionAnalyticRefinement.commonRefinementRingMap_spec_comp,
    Spec.map_comp, Category.assoc,
    ArithCoh.Archimedean.CommonAdjunctionAnalyticRefinement.commonRefinementRingMap_spec_comp,
    IsAffineOpen.map_fromSpec hW hW' (homOfLE hWW).op]

/-- Abstract induction principle along a scalar-extension presentation. -/
theorem extendScalars_iso_induction {R : CommRingCat.{0}} (α : T ⟶ R) {N : Type}
    [AddCommGroup N] [Module R N]
    (e : ModuleCat.of R N ≅ (ModuleCat.extendScalars α.hom).obj M) (g : M → N)
    (hg : ∀ m, e.hom (g m) = ((1 : R) ⊗ₜ[T, α.hom] m : (ModuleCat.extendScalars α.hom).obj M))
    (P : N → Prop) (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hgen : ∀ (c : R) (m : M), P (c • g m)) (s : N) : P s := by
  have hs : e.inv (e.hom s) = s := Iso.hom_inv_id_apply e s
  rw [← hs]
  generalize e.hom s = x
  induction x using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using h0
  | add x y hx hy => simpa only [map_add] using hadd _ _ hx hy
  | tmul c m =>
    have h1 : (c ⊗ₜ[T, α.hom] m : (ModuleCat.extendScalars α.hom).obj M) =
        ((show R from c) • ((1 : R) ⊗ₜ[T, α.hom] m : (ModuleCat.extendScalars α.hom).obj M) :
          (ModuleCat.extendScalars α.hom).obj M) := by
      rw [ModuleCat.ExtendScalars.smul_tmul, mul_one]
    have h2 : e.inv ((1 : R) ⊗ₜ[T, α.hom] m : (ModuleCat.extendScalars α.hom).obj M) = g m := by
      rw [← hg m, Iso.hom_inv_id_apply]
    rw [h1, map_smul, h2]
    exact hgen (show R from c) m

end Generic

section RefinedChart

open ArithCoh.Curves ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreNormalizedNestedAdjunction
open ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunction
open ArithCoh.Archimedean.CommonAdjunctionAnalyticRefinement
open ArithCoh.Archimedean.CommonRefinedAdjunctionSections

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

include hRange in
theorem refinedRange_le_image_top :
    W ≤ (refinedChartMap C.toProjectiveFlatRelativeCurve σ i
      (principalRestriction C σ i a ≫ localizationMap C σ i a r)) ''ᵁ ⊤ := by
  rw [Scheme.Hom.image_top_eq_opensRange]; exact hRange

/-- The original adjunction generator attached to a differential of the refined ring. -/
abbrev refinedGenerator (m : KaehlerDifferential ℂ (localizedRing C σ i a r)) :
    Γ(complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C),
      (refinedChartMap C.toProjectiveFlatRelativeCurve σ i
        (principalRestriction C σ i a ≫ localizationMap C σ i a r)) ''ᵁ ⊤) :=
  chartGenerator (complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C))
    (refinedChartMap C.toProjectiveFlatRelativeCurve σ i
      (principalRestriction C σ i a ≫ localizationMap C σ i a r))
    (principalDifferentialModule C σ i a r)
    (originalPrincipalAdjunctionIso C σ i a r k b h hSmooth q) m

/-- Generator formula for the actual section differential map. -/
theorem actualSectionDifferentialEquiv_generator
    (m : KaehlerDifferential ℂ (localizedRing C σ i a r)) :
    letI : Algebra (localizedRing C σ i a r) Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W) :=
      (commonRefinementRingMap _ W hW hRange).hom.toAlgebra
    letI : IsScalarTower ℂ (localizedRing C σ i a r) Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W) :=
      commonRefinementScalarTower _ W hW hRange
        (complexFibreMap C.toProjectiveFlatRelativeCurve σ) (refinedChartMap_over_base C σ i a r)
    actualSectionDifferentialEquiv C σ i a r k b h hSmooth q W hW hRange
        ((complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C)).presheaf.map
          (homOfLE (refinedRange_le_image_top C σ i a r W hRange)).op
          (refinedGenerator C σ i a r k b h hSmooth q m)) =
      KaehlerDifferential.map ℂ ℂ (localizedRing C σ i a r)
        Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W) m := by
  letI : Algebra (localizedRing C σ i a r) Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W) :=
    (commonRefinementRingMap _ W hW hRange).hom.toAlgebra
  letI : IsScalarTower ℂ (localizedRing C σ i a r) Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W) :=
    commonRefinementScalarTower _ W hW hRange
      (complexFibreMap C.toProjectiveFlatRelativeCurve σ) (refinedChartMap_over_base C σ i a r)
  letI : Algebra.FormallyEtale (localizedRing C σ i a r) Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W) :=
    commonRefinementRingMap_formallyEtale _ W hW hRange
  unfold actualSectionDifferentialEquiv
  simp only [LinearEquiv.trans_apply, rrSections% singleEtaleKaehlerEquiv.eq_1]
  erw [sectionExtensionIso_generator]
  erw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul]

section Restrict

variable {W W' : (complexFibre C.toProjectiveFlatRelativeCurve σ).Opens}
  (hW : IsAffineOpen W) (hW' : IsAffineOpen W')
  (hRange : W ≤ (refinedChartMap C.toProjectiveFlatRelativeCurve σ i
    (principalRestriction C σ i a ≫ localizationMap C σ i a r)).opensRange)
  (hRange' : W' ≤ (refinedChartMap C.toProjectiveFlatRelativeCurve σ i
    (principalRestriction C σ i a ≫ localizationMap C σ i a r)).opensRange)
  (hWW : W' ≤ W)
local instance : Algebra ℂ Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ) W
local instance : Algebra ℂ Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W') :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ) W'
variable (p : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)
  (j : W ≤ (complexFibreChosenChart C.toProjectiveFlatRelativeCurve σ hSmooth p).affineOpen)
  (t : ComplexFibreChartSectionRing C.toProjectiveFlatRelativeCurve σ hSmooth p)
  (hP : W = (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen t)
  (x0 : ComplexFibreAffinePoint C.toProjectiveFlatRelativeCurve σ W)
  (j' : W' ≤ (complexFibreChosenChart C.toProjectiveFlatRelativeCurve σ hSmooth p).affineOpen)
  (t' : ComplexFibreChartSectionRing C.toProjectiveFlatRelativeCurve σ hSmooth p)
  (hP' : W' = (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen t')
  (x0' : ComplexFibreAffinePoint C.toProjectiveFlatRelativeCurve σ W')

include hRange' hWW in
/-- On differentials of the refined ring, evaluation does not see the common open. -/
theorem kaehlerMap_eval_restrict {z : ℂ}
    (hz : z ∈ (complexFibrePrincipalChart C.toProjectiveFlatRelativeCurve σ hSmooth p W j t hP x0).target)
    (hz' : z ∈ (complexFibrePrincipalChart C.toProjectiveFlatRelativeCurve σ hSmooth p W' j' t' hP' x0').target)
    (m : KaehlerDifferential ℂ (localizedRing C σ i a r)) :
    letI : Algebra (localizedRing C σ i a r) Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W) :=
      (commonRefinementRingMap _ W hW hRange).hom.toAlgebra
    letI : IsScalarTower ℂ (localizedRing C σ i a r) Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W) :=
      commonRefinementScalarTower _ W hW hRange
        (complexFibreMap C.toProjectiveFlatRelativeCurve σ) (refinedChartMap_over_base C σ i a r)
    letI : Algebra (localizedRing C σ i a r) Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W') :=
      (commonRefinementRingMap _ W' hW' hRange').hom.toAlgebra
    letI : IsScalarTower ℂ (localizedRing C σ i a r) Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W') :=
      commonRefinementScalarTower _ W' hW' hRange'
        (complexFibreMap C.toProjectiveFlatRelativeCurve σ) (refinedChartMap_over_base C σ i a r)
    complexFibrePrincipalChartKaehlerEvaluation C.toProjectiveFlatRelativeCurve σ hSmooth
        p W' j' t' hP' x0' z hz'
        (KaehlerDifferential.map ℂ ℂ (localizedRing C σ i a r)
          Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W') m) =
      complexFibrePrincipalChartKaehlerEvaluation C.toProjectiveFlatRelativeCurve σ hSmooth
        p W j t hP x0 z hz
        (KaehlerDifferential.map ℂ ℂ (localizedRing C σ i a r)
          Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W) m) := by
  letI : Algebra (localizedRing C σ i a r) Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W) :=
    (commonRefinementRingMap _ W hW hRange).hom.toAlgebra
  letI : IsScalarTower ℂ (localizedRing C σ i a r) Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W) :=
    commonRefinementScalarTower _ W hW hRange
      (complexFibreMap C.toProjectiveFlatRelativeCurve σ) (refinedChartMap_over_base C σ i a r)
  letI : Algebra (localizedRing C σ i a r) Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W') :=
    (commonRefinementRingMap _ W' hW' hRange').hom.toAlgebra
  letI : IsScalarTower ℂ (localizedRing C σ i a r) Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W') :=
    commonRefinementScalarTower _ W' hW' hRange'
      (complexFibreMap C.toProjectiveFlatRelativeCurve σ) (refinedChartMap_over_base C σ i a r)
  have hα := commonRefinementRingMap_restrict _ hW hW' hRange hRange' hWW
  have hmem : m ∈ Submodule.span (localizedRing C σ i a r)
      (Set.range (KaehlerDifferential.D ℂ (localizedRing C σ i a r))) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hmem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, rfl⟩ := hx
    rw [KaehlerDifferential.map_D, KaehlerDifferential.map_D]
    have hu : algebraMap (localizedRing C σ i a r) Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W') u =
        affineSectionRestriction hWW
          (algebraMap (localizedRing C σ i a r) Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W) u) :=
      congrArg (fun φ => φ.hom u) hα
    rw [hu]
    exact ArithCoh.Faltings.ResidueCanonicalNorm.principalChartKaehlerEvaluation_restrict_D
      C.toProjectiveFlatRelativeCurve σ hSmooth p hWW j t hP x0 j' t' hP' x0' hz hz' _
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul c x _ hx =>
    rw [LinearMap.map_smul, LinearMap.map_smul,
      ← algebraMap_smul Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W') c,
      ← algebraMap_smul Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W) c,
      ArithCoh.Faltings.ResidueCanonicalNorm.complexFibrePrincipalChartKaehlerEvaluation_smul,
      ArithCoh.Faltings.ResidueCanonicalNorm.complexFibrePrincipalChartKaehlerEvaluation_smul, hx]
    have hu : algebraMap (localizedRing C σ i a r) Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W') c =
        affineSectionRestriction hWW
          (algebraMap (localizedRing C σ i a r) Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,W) c) :=
      congrArg (fun φ => φ.hom c) hα
    rw [hu, ArithCoh.Faltings.ResidueCanonicalNorm.principalChartEvaluation_restrict
      C.toProjectiveFlatRelativeCurve σ hSmooth p hWW j t hP x0 j' t' hP' x0' hz']

include hWW in
/-- Changing the common open: the Kähler value at a coordinate point of the
actual section differential of a restricted section is unchanged. -/
theorem actualSectionDifferentialEquiv_eval_restrict {z : ℂ}
    (hz : z ∈ (complexFibrePrincipalChart C.toProjectiveFlatRelativeCurve σ hSmooth p W j t hP x0).target)
    (hz' : z ∈ (complexFibrePrincipalChart C.toProjectiveFlatRelativeCurve σ hSmooth p W' j' t' hP' x0').target)
    (s : Γ(complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C), W)) :
    complexFibrePrincipalChartKaehlerEvaluation C.toProjectiveFlatRelativeCurve σ hSmooth
        p W' j' t' hP' x0' z hz'
        (actualSectionDifferentialEquiv C σ i a r k b h hSmooth q W' hW' hRange'
          ((complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C)).presheaf.map
            (homOfLE hWW).op s)) =
      complexFibrePrincipalChartKaehlerEvaluation C.toProjectiveFlatRelativeCurve σ hSmooth
        p W j t hP x0 z hz
        (actualSectionDifferentialEquiv C σ i a r k b h hSmooth q W hW hRange s) := by
  refine extendScalars_iso_induction (principalDifferentialModule C σ i a r)
    (commonRefinementRingMap _ W hW hRange)
    ((rrSections% sectionExtensionIso)
      (complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C))
      (refinedChartMap C.toProjectiveFlatRelativeCurve σ i
        (principalRestriction C σ i a ≫ localizationMap C σ i a r))
      (principalDifferentialModule C σ i a r)
      (originalPrincipalAdjunctionIso C σ i a r k b h hSmooth q) W hW
      (commonRefinementRingMap _ W hW hRange) (commonRefinementRingMap_spec_comp _ W hW hRange))
    (fun m => (complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C)).presheaf.map
      (homOfLE (refinedRange_le_image_top C σ i a r W hRange)).op
      (refinedGenerator C σ i a r k b h hSmooth q m))
    (fun m => sectionExtensionIso_generator _ _ _ _ W hW _ _ _ m)
    (fun s => complexFibrePrincipalChartKaehlerEvaluation C.toProjectiveFlatRelativeCurve σ hSmooth
        p W' j' t' hP' x0' z hz'
        (actualSectionDifferentialEquiv C σ i a r k b h hSmooth q W' hW' hRange'
          ((complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C)).presheaf.map
            (homOfLE hWW).op s)) =
      complexFibrePrincipalChartKaehlerEvaluation C.toProjectiveFlatRelativeCurve σ hSmooth
        p W j t hP x0 z hz
        (actualSectionDifferentialEquiv C σ i a r k b h hSmooth q W hW hRange s)) ?_ ?_ ?_ s
  · simp only [map_zero]
  · intro x y hx hy
    simp only [map_add, hx, hy]
  · intro c m
    dsimp only
    rw [Scheme.Modules.map_smul]
    have hcomp : (complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C)).presheaf.map
          (homOfLE hWW).op
          ((complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C)).presheaf.map
            (homOfLE (refinedRange_le_image_top C σ i a r W hRange)).op
            (refinedGenerator C σ i a r k b h hSmooth q m)) =
        (complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C)).presheaf.map
            (homOfLE (refinedRange_le_image_top C σ i a r W' hRange')).op
            (refinedGenerator C σ i a r k b h hSmooth q m) := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl
    rw [hcomp, LinearEquiv.map_smul, LinearEquiv.map_smul,
      ArithCoh.Faltings.ResidueCanonicalNorm.complexFibrePrincipalChartKaehlerEvaluation_smul,
      ArithCoh.Faltings.ResidueCanonicalNorm.complexFibrePrincipalChartKaehlerEvaluation_smul,
      actualSectionDifferentialEquiv_generator C σ i a r k b h hSmooth q W' hW' hRange',
      actualSectionDifferentialEquiv_generator C σ i a r k b h hSmooth q W hW hRange,
      kaehlerMap_eval_restrict C σ i a r hSmooth hW hW' hRange hRange' hWW p j t hP x0 j' t' hP' x0' hz hz']
    congr 1
    exact ArithCoh.Faltings.ResidueCanonicalNorm.principalChartEvaluation_restrict
      C.toProjectiveFlatRelativeCurve σ hSmooth p hWW j t hP x0 j' t' hP' x0' hz' c


end Restrict

end RefinedChart

section ChartValue

open ArithCoh.Curves ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreNormalizedNestedAdjunction
open ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunction
open ArithCoh.Archimedean.CommonAdjunctionAnalyticRefinement
open ArithCoh.Archimedean.CommonRefinedAdjunctionSections

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (hSmooth : SmoothOfRelativeDimension 1
    (genericFibreMap C.toProjectiveFlatRelativeCurve))
variable (w : InfinitePlace K)
local instance : TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve w.embedding
variable
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding))
  (i : Fin (C.dimension + 1))
local instance : Algebra ℂ (chartRing C.toProjectiveFlatRelativeCurve w.embedding i) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve w.embedding)
    (complexFibreCurveChartOpen C.toProjectiveFlatRelativeCurve w.embedding i)
variable (a : chartRing C.toProjectiveFlatRelativeCurve w.embedding i)
local instance : Algebra ℂ (principalRing C w.embedding i a) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve w.embedding) _
variable (r : principalRing C w.embedding i a)
local instance : Algebra ℂ (localizedRing C w.embedding i a r) :=
  ((algebraMap (principalRing C w.embedding i a) (Localization.Away r)).comp
    (algebraMap ℂ (principalRing C w.embedding i a))).toAlgebra
variable
  (k : C.regularImmersion.ι)
  (b : Spec (localizedRing C w.embedding i a r) ⟶ (conormalCover C k).toScheme)
  (h : refinedChartMap C.toProjectiveFlatRelativeCurve w.embedding i
      (principalRestriction C w.embedding i a ≫ localizationMap C w.embedding i a r) ≫
    complexFibreι C.toProjectiveFlatRelativeCurve w.embedding = b ≫ (conormalCover C k).ι)
  (q : Module.Basis (Fin 1) (localizedRing C w.embedding i a r)
    (nestedKaehlerModule C w.embedding i (principalRestriction C w.embedding i a)
      (localizationMap C w.embedding i a r)))
  {W W' : (complexFibre C.toProjectiveFlatRelativeCurve w.embedding).Opens}
  (hW : IsAffineOpen W) (hW' : IsAffineOpen W')
  (hRange : W ≤ (refinedChartMap C.toProjectiveFlatRelativeCurve w.embedding i
    (principalRestriction C w.embedding i a ≫
      localizationMap C w.embedding i a r)).opensRange)
  (hRange' : W' ≤ (refinedChartMap C.toProjectiveFlatRelativeCurve w.embedding i
    (principalRestriction C w.embedding i a ≫
      localizationMap C w.embedding i a r)).opensRange)
  (hWW : W' ≤ W)
local instance : Algebra ℂ (ComplexFibreOpenSectionRing C.toProjectiveFlatRelativeCurve w.embedding W) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve w.embedding) W
local instance : Algebra ℂ (ComplexFibreOpenSectionRing C.toProjectiveFlatRelativeCurve w.embedding W') :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve w.embedding) W'
variable
  (p : ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding)
  (j : W ≤ (complexFibreChosenChart C.toProjectiveFlatRelativeCurve w.embedding hSmooth p).affineOpen)
  (t : ComplexFibreChartSectionRing C.toProjectiveFlatRelativeCurve w.embedding hSmooth p)
  (hPrincipal : W = (complexFibre C.toProjectiveFlatRelativeCurve w.embedding).basicOpen t)
  (x0 : ComplexFibreAffinePoint C.toProjectiveFlatRelativeCurve w.embedding W)
  (hzero : (0 : ℂ) ∈
    (complexFibrePrincipalChart C.toProjectiveFlatRelativeCurve w.embedding hSmooth p W j t hPrincipal x0).target)
  (j' : W' ≤ (complexFibreChosenChart C.toProjectiveFlatRelativeCurve w.embedding hSmooth p).affineOpen)
  (t' : ComplexFibreChartSectionRing C.toProjectiveFlatRelativeCurve w.embedding hSmooth p)
  (hPrincipal' : W' = (complexFibre C.toProjectiveFlatRelativeCurve w.embedding).basicOpen t')
  (x0' : ComplexFibreAffinePoint C.toProjectiveFlatRelativeCurve w.embedding W')
  (hzero' : (0 : ℂ) ∈
    (complexFibrePrincipalChart C.toProjectiveFlatRelativeCurve w.embedding hSmooth p W' j' t' hPrincipal' x0').target)

/-- **Changing the common open** (step 1): the residue chart value of a restricted
section on a smaller principal common open equals the value on the larger one. -/
theorem actualRRResidueCanonicalChartValue_restrict
    (s : Γ(complexLine C.toProjectiveFlatRelativeCurve w.embedding (omegaAdj C), W)) :
    actualRRResidueCanonicalChartValue C hSmooth w P A hConnected i a r k b h q W' hW' hRange'
        p j' t' hPrincipal' x0' hzero'
        ((complexLine C.toProjectiveFlatRelativeCurve w.embedding (omegaAdj C)).presheaf.map
          (homOfLE hWW).op s) =
      actualRRResidueCanonicalChartValue C hSmooth w P A hConnected i a r k b h q W hW hRange
        p j t hPrincipal x0 hzero s := by
  unfold actualRRResidueCanonicalChartValue
  rw [actualSectionDifferentialEquiv_eval_restrict C w.embedding i a r k b h hSmooth q hW hW'
    hRange hRange' hWW p j t hPrincipal x0 j' t' hPrincipal' x0' hzero hzero' s]

end ChartValue

end ArithCoh.Faltings.ResidueCanonicalNorm
