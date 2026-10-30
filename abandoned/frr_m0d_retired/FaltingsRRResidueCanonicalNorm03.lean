import FaltingsRRResidueCanonicalNorm02
import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackUnitCore
import RequestProject.RelativeCanonical.GeometricComplexPointSection

/-!
# Residue norm on `omegaAdj`: chart-independence, part III (descent to the point fibre)

Generic part: for an affine presentation `e : (L|_W)|_{Spec} ≅ tilde Q` and a point
`x = Spec.map ψ ≫ hW.fromSpec`, `pointFibreReadback` maps the geometric point fibre
of `L` at `x` to `R ⊗[ψ] Q`, sending the fibre value of `s` to `1 ⊗ s`
(`pointFibreReadback_unitTop`).

Specialization (step 5 of the plan): for one refined adjunction chart at `p`, the
Kähler evaluation at the centre of the adjunction value descends to a functional
`actualRRResidueCanonicalChartFunctional` on
`GeometricComplexPointFibre (complexLine … (omegaAdj C)) p.1`
(`…_section`), hence the residue chart value of a section depends only on its
fibre value (`actualRRResidueCanonicalChartValue_eq_of_fibre_eq`).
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

section GenericFibre

open ArithCoh.Archimedean.H1BaseChange

variable {X : Scheme.{0}} (L : X.Modules) (W : X.Opens) (hW : IsAffineOpen W)
  (Q : ModuleCat.{0} Γ(X, W)) (e : (L.restrict W.ι).restrict hW.isoSpec.inv ≅ tilde Q)
  {R : CommRingCat.{0}} (ψ : Γ(X, W) ⟶ R) (x : Spec R ⟶ X)
  (hx : Spec.map ψ ≫ hW.fromSpec = x)

theorem unitTop_restrict' {Y Z : Scheme.{0}} (f : Y ⟶ Z) (N : Z.Modules) {U V : Z.Opens}
    (hUV : U ≤ V) (h : ⊤ ≤ f ⁻¹ᵁ U) (h' : ⊤ ≤ f ⁻¹ᵁ V) (t : Γ(N, V)) :
    unitTop f N U h (N.presheaf.map (homOfLE hUV).op t) = unitTop f N V h' t := by
  unfold unitTop
  rw [unit_restrict, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

theorem presheaf_map_map_eq {Y : Scheme.{0}} (N : Y.Modules) {U V V' Z : Y.Opens}
    (a : V ⟶ U) (b : Z ⟶ V) (a' : V' ⟶ U) (b' : Z ⟶ V') (t : Γ(N, U)) :
    N.presheaf.map b.op (N.presheaf.map a.op t) = N.presheaf.map b'.op (N.presheaf.map a'.op t) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp]
  rfl

/-- Readback of the point fibre of `L` at a point through the affine
presentation `e` of `L` on `W`. -/
def pointFibreReadback (v : Γ((Scheme.Modules.pullback x).obj L, ⊤)) :
    (ModuleCat.extendScalars ψ.hom).obj Q :=
  (tilde.isoTop _).inv (((affineTildePullbackIso ψ).hom.app Q).app ⊤
    (((Scheme.Modules.pullback (Spec.map ψ)).map e.hom).app ⊤
      (((Scheme.Modules.pullback (Spec.map ψ)).map
          ((Scheme.Modules.restrictFunctorComp hW.isoSpec.inv W.ι).hom.app L)).app ⊤
        (((Scheme.Modules.pullback (Spec.map ψ)).map
            ((Scheme.Modules.restrictFunctorIsoPullback hW.fromSpec).inv.app L)).app ⊤
          (((Scheme.Modules.pullbackComp (Spec.map ψ) hW.fromSpec).inv.app L).app ⊤
            (((Scheme.Modules.pullbackCongr hx.symm).hom.app L).app ⊤ v))))))

theorem pointFibreReadback_add (v v' : Γ((Scheme.Modules.pullback x).obj L, ⊤)) :
    pointFibreReadback L W hW Q e ψ x hx (v + v') =
      pointFibreReadback L W hW Q e ψ x hx v + pointFibreReadback L W hW Q e ψ x hx v' := by
  simp only [pointFibreReadback, map_add]

theorem pointFibreReadback_unitTop (h : ⊤ ≤ x ⁻¹ᵁ W) (s : Γ(L, W)) :
    pointFibreReadback L W hW Q e ψ x hx (unitTop x L W h s) =
      ((1 : R) ⊗ₜ[Γ(X, W), ψ.hom] ((tilde.isoTop Q).inv (e.hom.app ⊤
        ((ArithCoh.Archimedean.originalAffineSectionsLinearIso L W hW).inv s))) :
        (ModuleCat.extendScalars ψ.hom).obj Q) := by
  unfold pointFibreReadback
  subst hx
  rw [unitTop_congr (rfl : Spec.map ψ ≫ hW.fromSpec = Spec.map ψ ≫ hW.fromSpec).symm L W h h s,
    unitTop_comp, unitTop_natural, ArithCoh.Archimedean.originalRestrictPullback_unit_section]
  erw [unitTop_natural (Spec.map ψ) ((Scheme.Modules.restrictFunctorComp hW.isoSpec.inv W.ι).hom.app L)]
  erw [unitTop_natural (Spec.map ψ) e.hom]
  have hy : (ArithCoh.Archimedean.originalAffineSectionsLinearIso L W hW).inv s =
      L.presheaf.map (homOfLE (show W.ι ''ᵁ (hW.isoSpec.inv ''ᵁ ⊤) ≤ W by
        rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.opensRange_of_isIso,
          Scheme.Opens.ι_image_top])).op s := by
    have := originalAffineSectionsLinearIso_inv_apply L W hW (le_refl W) s
    have h0 : L.presheaf.map (homOfLE (le_refl W)).op s = s := by
      rw [show (homOfLE (le_refl W)) = 𝟙 W from rfl, op_id, CategoryTheory.Functor.map_id]
      rfl
    rw [h0] at this
    exact this
  have hz : ((Scheme.Modules.restrictFunctorComp hW.isoSpec.inv W.ι).hom.app L).app
      (hW.fromSpec ⁻¹ᵁ W) (L.presheaf.map (homOfLE (hW.fromSpec.image_preimage_le W)).op s) =
      ((L.restrict W.ι).restrict hW.isoSpec.inv).presheaf.map
        (homOfLE (le_top : hW.fromSpec ⁻¹ᵁ W ≤ ⊤)).op
        ((ArithCoh.Archimedean.originalAffineSectionsLinearIso L W hW).inv s) := by
    refine Eq.trans ?_ (congrArg (((L.restrict W.ι).restrict hW.isoSpec.inv).presheaf.map
        (homOfLE (le_top : hW.fromSpec ⁻¹ᵁ W ≤ ⊤)).op) hy.symm)
    rw [Scheme.Modules.restrictFunctorComp_hom_app_app, Scheme.Modules.restrict_map,
      Scheme.Modules.restrict_map]
    exact presheaf_map_map_eq L _ _ _ _ s
  erw [hz]
  have hn : e.hom.app (hW.fromSpec ⁻¹ᵁ W)
      (((L.restrict W.ι).restrict hW.isoSpec.inv).presheaf.map
        (homOfLE (le_top : hW.fromSpec ⁻¹ᵁ W ≤ ⊤)).op
        ((ArithCoh.Archimedean.originalAffineSectionsLinearIso L W hW).inv s)) =
      (tilde Q).presheaf.map (homOfLE (le_top : hW.fromSpec ⁻¹ᵁ W ≤ ⊤)).op
        (e.hom.app ⊤ ((ArithCoh.Archimedean.originalAffineSectionsLinearIso L W hW).inv s)) := by
    have := congrArg (fun z => z ((ArithCoh.Archimedean.originalAffineSectionsLinearIso L W hW).inv s))
      (e.hom.mapPresheaf.naturality (homOfLE (le_top : hW.fromSpec ⁻¹ᵁ W ≤ ⊤)).op)
    simp only [ConcreteCategory.comp_apply] at this
    exact this
  rw [hn, unitTop_restrict' (Spec.map ψ) (tilde Q) (le_top : hW.fromSpec ⁻¹ᵁ W ≤ ⊤) h
    (by simp only [Scheme.Hom.preimage_top]; exact le_rfl)]
  generalize e.hom.app ⊤ ((ArithCoh.Archimedean.originalAffineSectionsLinearIso L W hW).inv s) = y
  obtain ⟨m, rfl⟩ : ∃ m, tilde.toOpen Q ⊤ m = y := ⟨(tilde.isoTop Q).inv y, (tilde.isoTop Q).inv_hom_id_apply y⟩
  have hq := affineTildePullbackIso_sectionTop ψ Q m
  change ((tilde.isoTop _).inv (((affineTildePullbackIso ψ).hom.app Q).app ⊤
    (pullbackSectionTop (Spec.map ψ) (tilde Q) ⊤ _ (tilde.toOpen Q ⊤ m)))) = _
  rw [hq]
  erw [Iso.hom_inv_id_apply, Iso.hom_inv_id_apply]

theorem sectionExtensionIso_hom_eq {T : CommRingCat.{0}} (f : Spec T ⟶ X) [IsOpenImmersion f]
    (M : ModuleCat.{0} T) (J : L.restrict f ≅ tilde M) (α : T ⟶ Γ(X,W))
    [IsOpenImmersion (Spec.map α)] (hα : Spec.map α ≫ f = hW.fromSpec) (s : Γ(L, W)) :
    ((rrSections% sectionExtensionIso) L f M J W hW α hα).hom s =
      (tilde.isoTop _).inv
        (((rrSections% sectionRestrictionIso) L f M J W hW α hα).hom.app ⊤
          ((ArithCoh.Archimedean.originalAffineSectionsLinearIso L W hW).inv s)) := by
  simp only [rrSections% sectionExtensionIso.eq_1, Iso.trans_hom, ConcreteCategory.comp_apply,
    Iso.symm_hom]
  rfl

end GenericFibre

section ChartFibre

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
  (W : (complexFibre C.toProjectiveFlatRelativeCurve w.embedding).Opens) (hW : IsAffineOpen W)
  (hRange : W ≤ (refinedChartMap C.toProjectiveFlatRelativeCurve w.embedding i
    (principalRestriction C w.embedding i a ≫
      localizationMap C w.embedding i a r)).opensRange)
local instance : Algebra ℂ (ComplexFibreOpenSectionRing C.toProjectiveFlatRelativeCurve w.embedding W) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve w.embedding) W
variable
  (p : ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding)
  (j : W ≤ (complexFibreChosenChart C.toProjectiveFlatRelativeCurve w.embedding hSmooth p).affineOpen)
  (t : ComplexFibreChartSectionRing C.toProjectiveFlatRelativeCurve w.embedding hSmooth p)
  (hPrincipal : W = (complexFibre C.toProjectiveFlatRelativeCurve w.embedding).basicOpen t)
  (x0 : ComplexFibreAffinePoint C.toProjectiveFlatRelativeCurve w.embedding W)
  (hzero : (0 : ℂ) ∈
    (complexFibrePrincipalChart C.toProjectiveFlatRelativeCurve w.embedding hSmooth p W j t hPrincipal x0).target)

theorem fromExtendScalars_one_tmul {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    {X : ModuleCat.{0} R} {Y : ModuleCat.{0} S}
    (g : X ⟶ (ModuleCat.restrictScalars f).obj Y) (x : X) :
    (ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars f g).hom
      ((1 : S) ⊗ₜ[R, f] x : (ModuleCat.extendScalars f).obj X) = g x := by
  erw [ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars_hom_apply]
  exact one_smul S (g x)

/-- The ring map of the evaluation point (coordinate `0`, i.e. `p`) on `W`. -/
def chartPointHom : Γ(complexFibre C.toProjectiveFlatRelativeCurve w.embedding, W) ⟶
    CommRingCat.of ℂ :=
  ArithCoh.Archimedean.affinePointSectionHom hW
    ((complexFibrePrincipalChart C.toProjectiveFlatRelativeCurve w.embedding hSmooth
      p W j t hPrincipal x0).symm 0).1

include hzero in
theorem chartPointHom_spec :
    Spec.map (chartPointHom C hSmooth w W hW p j t hPrincipal x0) ≫ hW.fromSpec = p.1 := by
  rw [chartPointHom, ArithCoh.Archimedean.spec_affinePointSectionHom]
  simp only [IsAffineOpen.fromSpec, Category.assoc, Iso.hom_inv_id_assoc]
  exact congrArg Subtype.val (complexFibrePrincipalChart_symm_zero_anchor
    C.toProjectiveFlatRelativeCurve w.embedding hSmooth p W j t hPrincipal x0 hzero)

theorem chartPointHom_apply (g : Γ(complexFibre C.toProjectiveFlatRelativeCurve w.embedding, W)) :
    (chartPointHom C hSmooth w W hW p j t hPrincipal x0).hom g =
      complexFibrePrincipalChartEvaluationAlgHom C.toProjectiveFlatRelativeCurve w.embedding
        hSmooth p W j t hPrincipal x0 0 g := rfl

/-- The section extension isomorphism of the actual adjunction chart on `W`. -/
abbrev chartExtensionIso :=
  (rrSections% sectionExtensionIso)
    (complexLine C.toProjectiveFlatRelativeCurve w.embedding (omegaAdj C))
    (refinedChartMap C.toProjectiveFlatRelativeCurve w.embedding i
      (principalRestriction C w.embedding i a ≫ localizationMap C w.embedding i a r))
    (principalDifferentialModule C w.embedding i a r)
    (originalPrincipalAdjunctionIso C w.embedding i a r k b h hSmooth q) W hW
    (commonRefinementRingMap _ W hW hRange) (commonRefinementRingMap_spec_comp _ W hW hRange)

/-- The evaluated adjunction value as a linear functional on the scalar
extension presentation of `Γ(omegaAdj, W)`, valued in `ℂ` via evaluation at `p`. -/
def chartEvalLinear :
    (ModuleCat.extendScalars (commonRefinementRingMap _ W hW hRange).hom).obj
        (principalDifferentialModule C w.embedding i a r) →ₗ[
      Γ(complexFibre C.toProjectiveFlatRelativeCurve w.embedding, W)]
      (ModuleCat.restrictScalars (chartPointHom C hSmooth w W hW p j t hPrincipal x0).hom).obj
        (ModuleCat.of ℂ ℂ) where
  toFun y := complexFibrePrincipalChartKaehlerEvaluation C.toProjectiveFlatRelativeCurve w.embedding
      hSmooth p W j t hPrincipal x0 0 hzero
      (actualSectionDifferentialEquiv C w.embedding i a r k b h hSmooth q W hW hRange
        ((chartExtensionIso C hSmooth w i a r k b h q W hW hRange).inv y))
  map_add' y y' := by simp only [map_add]
  map_smul' g y := by
    rw [map_smul, LinearEquiv.map_smul, complexFibrePrincipalChartKaehlerEvaluation_smul]
    rfl

/-- **Step 5.** The chart value as a function on the geometric point fibre of
`omegaAdj` at `p`: the evaluated adjunction value descends to the fibre. -/
def actualRRResidueCanonicalChartFunctional
    (v : GeometricComplexPointFibre (complexLine C.toProjectiveFlatRelativeCurve w.embedding
      (omegaAdj C)) p.1) : ℂ :=
  (ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars
    (chartPointHom C hSmooth w W hW p j t hPrincipal x0).hom (Y := ModuleCat.of ℂ ℂ)
    (ModuleCat.ofHom (X := (ModuleCat.extendScalars (commonRefinementRingMap _ W hW hRange).hom).obj
        (principalDifferentialModule C w.embedding i a r))
        (Y := (ModuleCat.restrictScalars (chartPointHom C hSmooth w W hW p j t hPrincipal x0).hom).obj
          (ModuleCat.of ℂ ℂ))
        (chartEvalLinear C hSmooth w i a r k b h q W hW hRange p j t hPrincipal x0 hzero))).hom
    (pointFibreReadback (complexLine C.toProjectiveFlatRelativeCurve w.embedding (omegaAdj C))
      W hW _
      ((rrSections% sectionRestrictionIso)
        (complexLine C.toProjectiveFlatRelativeCurve w.embedding (omegaAdj C))
        (refinedChartMap C.toProjectiveFlatRelativeCurve w.embedding i
          (principalRestriction C w.embedding i a ≫ localizationMap C w.embedding i a r))
        (principalDifferentialModule C w.embedding i a r)
        (originalPrincipalAdjunctionIso C w.embedding i a r k b h hSmooth q) W hW
        (commonRefinementRingMap _ W hW hRange) (commonRefinementRingMap_spec_comp _ W hW hRange))
      (chartPointHom C hSmooth w W hW p j t hPrincipal x0) p.1
      (chartPointHom_spec C hSmooth w W hW p j t hPrincipal x0 hzero) v)

/-- On the fibre value of an actual section, the functional is the Kähler
evaluation of the adjunction value of that section. -/
theorem actualRRResidueCanonicalChartFunctional_section
    (hp : Set.range p.1 ⊆ (W : Set (complexFibre C.toProjectiveFlatRelativeCurve w.embedding)))
    (s : Γ(complexLine C.toProjectiveFlatRelativeCurve w.embedding (omegaAdj C), W)) :
    actualRRResidueCanonicalChartFunctional C hSmooth w i a r k b h q W hW hRange p j t hPrincipal
        x0 hzero (geometricComplexPointSection _ p.1 W hp s) =
      complexFibrePrincipalChartKaehlerEvaluation C.toProjectiveFlatRelativeCurve w.embedding
        hSmooth p W j t hPrincipal x0 0 hzero
        (actualSectionDifferentialEquiv C w.embedding i a r k b h hSmooth q W hW hRange s) := by
  unfold actualRRResidueCanonicalChartFunctional
  change (ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars _ _).hom
    (pointFibreReadback _ W hW _ _ _ p.1 _ (ArithCoh.Archimedean.H1BaseChange.unitTop p.1 _ W _ s)) = _
  rw [pointFibreReadback_unitTop, ← sectionExtensionIso_hom_eq, fromExtendScalars_one_tmul]
  change complexFibrePrincipalChartKaehlerEvaluation C.toProjectiveFlatRelativeCurve w.embedding
      hSmooth p W j t hPrincipal x0 0 hzero
      (actualSectionDifferentialEquiv C w.embedding i a r k b h hSmooth q W hW hRange
        ((chartExtensionIso C hSmooth w i a r k b h q W hW hRange).inv
          ((chartExtensionIso C hSmooth w i a r k b h q W hW hRange).hom s))) = _
  rw [Iso.hom_inv_id_apply]

theorem actualRRResidueCanonicalChartFunctional_add
    (v v' : GeometricComplexPointFibre (complexLine C.toProjectiveFlatRelativeCurve w.embedding
      (omegaAdj C)) p.1) :
    actualRRResidueCanonicalChartFunctional C hSmooth w i a r k b h q W hW hRange p j t hPrincipal
        x0 hzero (v + v') =
      actualRRResidueCanonicalChartFunctional C hSmooth w i a r k b h q W hW hRange p j t hPrincipal
          x0 hzero v +
        actualRRResidueCanonicalChartFunctional C hSmooth w i a r k b h q W hW hRange p j t
          hPrincipal x0 hzero v' := by
  unfold actualRRResidueCanonicalChartFunctional
  rw [pointFibreReadback_add, map_add]

/-- The residue chart value as a function on the point fibre. -/
def actualRRResidueCanonicalChartFibreValue
    (v : GeometricComplexPointFibre (complexLine C.toProjectiveFlatRelativeCurve w.embedding
      (omegaAdj C)) p.1) : ℝ :=
  ‖actualRRResidueCanonicalChartFunctional C hSmooth w i a r k b h q W hW hRange p j t hPrincipal
      x0 hzero v‖ *
    Real.exp (-ArithCoh.Faltings.Calculus.originalGreenCanonicalResidueLog
      C.toProjectiveFlatRelativeCurve w.embedding hSmooth P A hConnected p)

theorem actualRRResidueCanonicalChartFibreValue_section
    (hp : Set.range p.1 ⊆ (W : Set (complexFibre C.toProjectiveFlatRelativeCurve w.embedding)))
    (s : Γ(complexLine C.toProjectiveFlatRelativeCurve w.embedding (omegaAdj C), W)) :
    actualRRResidueCanonicalChartFibreValue C hSmooth w P A hConnected i a r k b h q W hW hRange p
        j t hPrincipal x0 hzero (geometricComplexPointSection _ p.1 W hp s) =
      actualRRResidueCanonicalChartValue C hSmooth w P A hConnected i a r k b h q W hW hRange
        p j t hPrincipal x0 hzero s := by
  unfold actualRRResidueCanonicalChartFibreValue actualRRResidueCanonicalChartValue
  rw [actualRRResidueCanonicalChartFunctional_section]

/-- **Step 5.** The chart value of a section depends only on its value in the
geometric point fibre at `p`. -/
theorem actualRRResidueCanonicalChartValue_eq_of_fibre_eq
    (hp : Set.range p.1 ⊆ (W : Set (complexFibre C.toProjectiveFlatRelativeCurve w.embedding)))
    (s s' : Γ(complexLine C.toProjectiveFlatRelativeCurve w.embedding (omegaAdj C), W))
    (hs : geometricComplexPointSection _ p.1 W hp s = geometricComplexPointSection _ p.1 W hp s') :
    actualRRResidueCanonicalChartValue C hSmooth w P A hConnected i a r k b h q W hW hRange
        p j t hPrincipal x0 hzero s =
      actualRRResidueCanonicalChartValue C hSmooth w P A hConnected i a r k b h q W hW hRange
        p j t hPrincipal x0 hzero s' := by
  rw [← actualRRResidueCanonicalChartFibreValue_section C hSmooth w P A hConnected i a r k b h q W
      hW hRange p j t hPrincipal x0 hzero hp s, hs,
    actualRRResidueCanonicalChartFibreValue_section]

end ChartFibre

end ArithCoh.Faltings.ResidueCanonicalNorm
