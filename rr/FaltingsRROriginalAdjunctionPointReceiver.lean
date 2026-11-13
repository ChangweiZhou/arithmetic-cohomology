import FaltingsRROriginalAdjunctionSectionFactorization
import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackUnit
import RequestProject.Archimedean.CanonicalAmbientSectionAdjunction
import RequestProject.RelativeCanonical.GeometricComplexPointSection
import Mathlib.AlgebraicGeometry.Stalk

/-!
SOURCE ONLY, UNCOMPILED. The actual point pullback of the SAME original
omegaAdj section receiver. The affine comparison is the existing tilde/Gamma
comparison and is normalized by the original pullback adjunction unit. Its
target is the cotangent fibre, never the zero module of differentials of C/C.
The original eOmega is retained as an actual sheaf map. No fibre comparison,
scalar normalization, differential equation, or trace equality is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Archimedean.H1BaseChange
open ArithCoh.Archimedean.CanonicalAmbientSectionAdjunction
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreNestedAdjunctionReceiver
open ArithCoh.Archimedean.ComplexFibreOmegaAdjunctionAssembly
open ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunction
open ArithCoh.Archimedean.CommonAdjunctionAnalyticRefinement
open ArithCoh.Archimedean.CommonRefinedAdjunctionSections
open scoped TensorProduct ChangeOfRings

local macro "pointUnit%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackUnit
    (`ArithCoh.Archimedean.H1BaseChange ++ n.getId.eraseMacroScopes))
local macro "pointSections%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Archimedean.CommonRefinedAdjunctionSections
    (`ArithCoh.Archimedean.CommonRefinedAdjunctionSections ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RiemannRochConstruction

section ActualAffinePoint
variable {X : Scheme.{0}} (p : Spec (CommRingCat.of ℂ) ⟶ X)
  (W : X.Opens) (hp : Set.range p ⊆ (W : Set X))

/-- Literal germ followed by the actual point's stalkClosedPointTo. This is
definitionally the scalar map used by the original conormal stalk input. -/
def originalRRPointSectionScalarMap : Γ(X,W) ⟶ CommRingCat.of ℂ :=
  X.presheaf.germ W (p (IsLocalRing.closedPoint (CommRingCat.of ℂ)))
    (hp ⟨_,rfl⟩) ≫ Scheme.stalkClosedPointTo p

/-- The same scalar map is ordinary structure-sheaf evaluation. -/
theorem originalRRPointSectionScalarMap_eq_appLE :
    originalRRPointSectionScalarMap p W hp =
      canonicalSectionScalarMap p W (fun x _ => hp ⟨x,rfl⟩) := by
  rw [originalRRPointSectionScalarMap, Scheme.germ_stalkClosedPointTo]
  unfold canonicalSectionScalarMap
  simp only [Scheme.Hom.appLE, Iso.trans_hom, Functor.mapIso_hom,
    Iso.op_hom, eqToIso.hom, Category.assoc]
  congr 2

/-- The scalar map has exactly the original point as its affine spectrum. -/
theorem originalRRPointSectionScalarMap_spec (hW : IsAffineOpen W) :
    Spec.map (originalRRPointSectionScalarMap p W hp) ≫ hW.fromSpec = p := by
  rw [originalRRPointSectionScalarMap_eq_appLE]
  unfold canonicalSectionScalarMap
  rw [Spec.map_comp_assoc, IsAffineOpen.SpecMap_appLE_fromSpec
    p hW (isAffineOpen_top _) (fun x _ => hp ⟨x, rfl⟩)]
  rw [IsAffineOpen.fromSpec_top, ← Scheme.isoSpec_Spec_hom,
    Iso.hom_inv_id_assoc]

/-- Canonical curve-stalk-to-point map, not an Ab-stalk scalar upgrade. -/
def originalRRPointStalkScalarMap :
    X.presheaf.stalk (p (IsLocalRing.closedPoint (CommRingCat.of ℂ))) ⟶
      CommRingCat.of ℂ :=
  Scheme.stalkClosedPointTo p

/-- The exact germ square needed to extend an equality from the curve stalk
to the SAME point scalar field. -/
theorem originalRRPointStalkScalarMap_germ :
    X.presheaf.germ W (p (IsLocalRing.closedPoint (CommRingCat.of ℂ)))
        (hp ⟨_, rfl⟩) ≫ originalRRPointStalkScalarMap p =
      originalRRPointSectionScalarMap p W hp := rfl

variable (F : X.Modules) (hW : IsAffineOpen W)
local notation "β" => originalRRPointSectionScalarMap p W hp

/-- Restriction followed by the actual affine point pullback. -/
private def originalRRPointAffineRestrictionIso :
    (Scheme.Modules.pullback p).obj F ≅
      (Scheme.Modules.pullback (Spec.map β)).obj (F.restrict hW.fromSpec) :=
  (Scheme.Modules.pullbackCongr
    (originalRRPointSectionScalarMap_spec p W hp hW).symm).app F ≪≫
    (Scheme.Modules.pullbackComp (Spec.map β) hW.fromSpec).symm.app F ≪≫
    (Scheme.Modules.pullback (Spec.map β)).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback hW.fromSpec).symm.app F)

/-- The literal affine restriction map preserves the original section unit. -/
private theorem originalRRPointAffineRestrictionIso_section (s : Γ(F,W)) :
    (originalRRPointAffineRestrictionIso p W hp F hW).hom.app ⊤
      (geometricComplexPointSection F p W hp s) =
    affinePullbackSectionsUnit β (F.restrict hW.fromSpec)
      ((affineOpenSectionsIso F W hW).inv s) := by
  change (originalRRPointAffineRestrictionIso p W hp F hW).hom.app ⊤
    ((pointUnit% unitTop) p F W (fun x _ => hp ⟨x,rfl⟩) s) = _
  unfold originalRRPointAffineRestrictionIso
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [pointUnit% unitTop_congr]
  rw [(pointUnit% unitTop_comp_full) (Spec.map β) hW.fromSpec F W
    (by rw [hW.fromSpec_preimage_self])]
  rw [pointUnit% unitTop_natural]
  rw [← affineOpenSectionsIso_inv_unitTop F W hW s,
    ← pointUnit% affinePullbackSectionsUnit_eq_unitTop]

variable [(F.restrict hW.fromSpec).IsQuasicoherent]

/-- EXISTING affine tensor comparison, followed by the original geometric
factorization. The inverse is the desired genuine point-fibre receiver. -/
private def originalRRPointSectionTensorIso :
    (ModuleCat.extendScalars (β).hom).obj (ModuleCat.of Γ(X,W) Γ(F,W)) ≅
      GeometricComplexPointFibre F p :=
  (ModuleCat.extendScalars (β).hom).mapIso (affineOpenSectionsIso F W hW).symm ≪≫
    affinePullbackSectionsIso β (F.restrict hW.fromSpec) ≪≫
    (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      (originalRRPointAffineRestrictionIso p W hp F hW).symm

private theorem originalRRPointSectionTensorIso_one_tmul (s : Γ(F,W)) :
    (originalRRPointSectionTensorIso p W hp F hW).hom
        ((1 : ℂ) ⊗ₜ[Γ(X,W), (β).hom] s) =
      geometricComplexPointSection F p W hp s := by
  let e := (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
    (originalRRPointAffineRestrictionIso p W hp F hW)
  apply e.toLinearEquiv.injective
  change e.hom (e.inv ((affinePullbackSectionsIso β (F.restrict hW.fromSpec)).hom
      ((1 : ℂ) ⊗ₜ[Γ(X,W), (β).hom] ((affineOpenSectionsIso F W hW).inv s)))) = _
  rw [Iso.inv_hom_id_apply, affinePullbackSectionsIso_one_tmul]
  exact (originalRRPointAffineRestrictionIso_section p W hp F hW s).symm

/-- Canonical affine sections at the actual point, with the actual scalar
map. This is an equivalence of genuine module fibres, not of chosen lines. -/
def originalRRPointSectionScalarEquiv :
    letI := (β).hom.toAlgebra
    GeometricComplexPointFibre F p ≃ₗ[ℂ] (ℂ ⊗[Γ(X,W)] Γ(F,W)) :=
  (originalRRPointSectionTensorIso p W hp F hW).toLinearEquiv.symm

/-- The original section maps to its one-tensor, exactly. -/
theorem originalRRPointSectionScalarEquiv_section (s : Γ(F,W)) :
    letI := (β).hom.toAlgebra
    originalRRPointSectionScalarEquiv p W hp F hW
      (geometricComplexPointSection F p W hp s) = 1 ⊗ₜ[Γ(X,W)] s := by
  letI := (β).hom.toAlgebra
  apply (originalRRPointSectionTensorIso p W hp F hW).toLinearEquiv.injective
  rw [LinearEquiv.apply_symm_apply]
  exact (originalRRPointSectionTensorIso_one_tmul p W hp F hW s).symm

end ActualAffinePoint

/-- Actual point pullback of the chosen arithmetic omega identification.
This map is independent of Ψ and of all normalized adjunction charts. -/
def originalRROmegaPointFibreEquiv
    {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (N : C.X.Modules) (eOmega : N ≅ omegaAdj C)
    (p : Spec (CommRingCat.of ℂ) ⟶ complexFibre C.toProjectiveFlatRelativeCurve σ) :
    GeometricComplexPointFibre (complexLine C.toProjectiveFlatRelativeCurve σ N) p ≃ₗ[ℂ]
      GeometricComplexPointFibre (complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C)) p :=
  ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
    ((Scheme.Modules.pullback p).mapIso
      ((Scheme.Modules.pullback (complexFibreι C.toProjectiveFlatRelativeCurve σ)).mapIso eOmega))).toLinearEquiv

/-- eOmega acts on an original section by the SAME original sheaf map. -/
theorem originalRROmegaPointFibreEquiv_section
    {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (N : C.X.Modules) (eOmega : N ≅ omegaAdj C)
    (p : Spec (CommRingCat.of ℂ) ⟶ complexFibre C.toProjectiveFlatRelativeCurve σ)
    (W : (complexFibre C.toProjectiveFlatRelativeCurve σ).Opens)
    (hp : Set.range p ⊆ (W : Set (complexFibre C.toProjectiveFlatRelativeCurve σ)))
    (s : Γ(complexLine C.toProjectiveFlatRelativeCurve σ N,W)) :
    originalRROmegaPointFibreEquiv C σ N eOmega p
      (geometricComplexPointSection (complexLine C.toProjectiveFlatRelativeCurve σ N) p W hp s) =
    geometricComplexPointSection (complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C))
      p W hp (((Scheme.Modules.pullback (complexFibreι C.toProjectiveFlatRelativeCurve σ)).mapIso
        eOmega).hom.app W s) :=
  (pointUnit% unitTop_natural) p
    (((Scheme.Modules.pullback (complexFibreι C.toProjectiveFlatRelativeCurve σ)).mapIso eOmega).hom)
    W (fun x _ => hp ⟨x,rfl⟩) s

/-- Inverse eOmega on an original section. In particular, applying this to
Ψ⁻¹ D(tW) gives the literal frozen canonical differential, not a new choice. -/
theorem originalRROmegaPointFibreEquiv_symm_section
    {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (N : C.X.Modules) (eOmega : N ≅ omegaAdj C)
    (p : Spec (CommRingCat.of ℂ) ⟶ complexFibre C.toProjectiveFlatRelativeCurve σ)
    (W : (complexFibre C.toProjectiveFlatRelativeCurve σ).Opens)
    (hp : Set.range p ⊆ (W : Set (complexFibre C.toProjectiveFlatRelativeCurve σ)))
    (s : Γ(complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C),W)) :
    (originalRROmegaPointFibreEquiv C σ N eOmega p).symm
      (geometricComplexPointSection (complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C))
        p W hp s) =
    geometricComplexPointSection (complexLine C.toProjectiveFlatRelativeCurve σ N) p W hp
      (((Scheme.Modules.pullback (complexFibreι C.toProjectiveFlatRelativeCurve σ)).mapIso
        eOmega).inv.app W s) :=
  (pointUnit% unitTop_natural) p
    (((Scheme.Modules.pullback (complexFibreι C.toProjectiveFlatRelativeCurve σ)).mapIso eOmega).inv)
    W (fun x _ => hp ⟨x,rfl⟩) s

section OriginalAdjunction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (i : Fin (C.dimension + 1))
local instance : Algebra ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ) _
variable (a : chartRing C.toProjectiveFlatRelativeCurve σ i)
local instance : Algebra ℂ (principalRing C σ i a) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ) _
variable (r : principalRing C σ i a)
local instance : Algebra ℂ (localizedRing C σ i a r) :=
  ((algebraMap (principalRing C σ i a) (Localization.Away r)).comp
    (algebraMap ℂ (principalRing C σ i a))).toAlgebra
variable (k : C.regularImmersion.ι)
  (b : Spec (localizedRing C σ i a r) ⟶ (conormalCover C k).toScheme)
  (h : refinedChartMap C.toProjectiveFlatRelativeCurve σ i
    (principalRestriction C σ i a ≫ localizationMap C σ i a r) ≫
      complexFibreι C.toProjectiveFlatRelativeCurve σ = b ≫ (conormalCover C k).ι)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (q : Module.Basis (Fin 1) (localizedRing C σ i a r)
    (nestedKaehlerModule C σ i (principalRestriction C σ i a) (localizationMap C σ i a r)))
  (W : (complexFibre C.toProjectiveFlatRelativeCurve σ).Opens) (hW : IsAffineOpen W)
  (hRange : W ≤ (refinedChartMap C.toProjectiveFlatRelativeCurve σ i
    (principalRestriction C σ i a ≫ localizationMap C σ i a r)).opensRange)
local notation "X" => complexFibre C.toProjectiveFlatRelativeCurve σ
local notation "L" => complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C)
local notation "U" => Γ(X,W)
local notation "T" => localizedRing C σ i a r
local notation "f" => principalRestriction C σ i a
local notation "g" => localizationMap C σ i a r
local notation "u" => refinedChartMap C.toProjectiveFlatRelativeCurve σ i (f ≫ g)
local notation "α" => commonRefinementRingMap u W hW hRange
local instance : Algebra ℂ U :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ) W

/-- Quasicoherence needed by the affine receiver comes from the already
constructed SAME nested module presentation, not from an extra hypothesis. -/
private def originalRRAdjunctionAffinePresentation :
    (L).restrict hW.fromSpec ≅
      tilde ((ModuleCat.extendScalars (α).hom).obj (nestedAdjunctionModule C σ i f g)) :=
  (Scheme.Modules.restrictFunctorComp hW.isoSpec.inv W.ι).app L ≪≫
    (pointSections% sectionRestrictionIso) L u (nestedAdjunctionModule C σ i f g)
      (omegaAdjNestedIso C σ i f g k b h) W hW α
      (commonRefinementRingMap_spec_comp u W hW hRange)

local instance : ((L).restrict hW.fromSpec).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent (Spec U).ringCatSheaf).prop_of_iso
    (originalRRAdjunctionAffinePresentation C σ i a r k b h W hW hRange).symm
    inferInstance

variable (p : Spec (CommRingCat.of ℂ) ⟶ (complexFibre C.toProjectiveFlatRelativeCurve σ))
  (hp : Set.range p ⊆ (W : Set (complexFibre C.toProjectiveFlatRelativeCurve σ)))
local instance : Algebra U ℂ := (originalRRPointSectionScalarMap p W hp).hom.toAlgebra

/-- Canonical SAME omegaAdj section fibre, independently of Ψ. Inverting
this map sends an actual scalar-extended conormal section to the genuine
geometric fibre without defining it by its desired differential value. -/
def originalRRAdjunctionPointSectionEquiv :
    GeometricComplexPointFibre L p ≃ₗ[ℂ] (ℂ ⊗[U] Γ(L,W)) :=
  originalRRPointSectionScalarEquiv p W hp L hW

/-- Original unit normalization for the canonical omegaAdj section fibre. -/
theorem originalRRAdjunctionPointSectionEquiv_section_tmul (s : Γ(L,W)) :
    originalRRAdjunctionPointSectionEquiv C σ i a r k b h W hW hRange p hp
      (geometricComplexPointSection L p W hp s) = 1 ⊗ₜ[U] s :=
  originalRRPointSectionScalarEquiv_section p W hp L hW s

/-- Inverse normalization, used on the independently constructed conormal
point coordinate. -/
theorem originalRRAdjunctionPointSectionEquiv_symm_tmul (s : Γ(L,W)) :
    (originalRRAdjunctionPointSectionEquiv C σ i a r k b h W hW hRange p hp).symm
      (1 ⊗ₜ[U] s) = geometricComplexPointSection L p W hp s := by
  apply (originalRRAdjunctionPointSectionEquiv C σ i a r k b h W hW hRange p hp).injective
  rw [LinearEquiv.apply_symm_apply, originalRRAdjunctionPointSectionEquiv_section_tmul]

/-- The SAME normalized section adjunction, on its genuine point fibre.
The target retains the cotangent fibre ℂ ⊗[ΓW] Ω(ΓW/ℂ). -/
def originalRRAdjunctionPointDifferentialEquiv :
    GeometricComplexPointFibre L p ≃ₗ[ℂ] (ℂ ⊗[U] KaehlerDifferential ℂ U) :=
  (originalRRAdjunctionPointSectionEquiv C σ i a r k b h W hW hRange p hp).trans
    (LinearEquiv.baseChange U ℂ _ _
      (actualSectionDifferentialEquiv C σ i a r k b h hSmooth q W hW hRange))

/-- Original section readback for the SAME Ψ and actual point map. -/
theorem originalRRAdjunctionPointDifferential_section (s : Γ(L,W)) :
    originalRRAdjunctionPointDifferentialEquiv C σ i a r k b h hSmooth q W hW hRange p hp
      (geometricComplexPointSection L p W hp s) =
      1 ⊗ₜ[U] (actualSectionDifferentialEquiv C σ i a r k b h hSmooth q W hW hRange s) := by
  rw [originalRRAdjunctionPointDifferentialEquiv, LinearEquiv.trans_apply,
    originalRRAdjunctionPointSectionEquiv_section_tmul, LinearEquiv.baseChange_tmul]

/-- Equality is checked in the actual cotangent fibre without losing any
information from the omegaAdj point fibre. -/
theorem originalRRAdjunctionPointDifferential_eq_iff
    (v z : GeometricComplexPointFibre L p) :
    originalRRAdjunctionPointDifferentialEquiv C σ i a r k b h hSmooth q W hW hRange p hp v =
      originalRRAdjunctionPointDifferentialEquiv C σ i a r k b h hSmooth q W hW hRange p hp z
      ↔ v = z :=
  (originalRRAdjunctionPointDifferentialEquiv C σ i a r k b h hSmooth q W hW hRange p hp).injective.eq_iff

variable (N : C.X.Modules) (eOmega : N ≅ omegaAdj C)
local notation "PB" => Scheme.Modules.pullback (complexFibreι C.toProjectiveFlatRelativeCurve σ)

/-- The chosen arithmetic canonical-line identification is not discarded. -/
def originalRRCanonicalPointDifferentialEquiv :
    GeometricComplexPointFibre ((PB).obj N) p ≃ₗ[ℂ] (ℂ ⊗[U] KaehlerDifferential ℂ U) :=
  (originalRROmegaPointFibreEquiv C σ N eOmega p).trans
      (originalRRAdjunctionPointDifferentialEquiv C σ i a r k b h hSmooth q W hW hRange p hp)

/-- Actual fibre evaluation commutes with the retained eOmega sheaf map. -/
theorem originalRRCanonicalPointDifferential_section (s : Γ((PB).obj N,W)) :
    originalRRCanonicalPointDifferentialEquiv C σ i a r k b h hSmooth q W hW hRange
      p hp N eOmega (geometricComplexPointSection ((PB).obj N) p W hp s) =
      1 ⊗ₜ[U] (actualSectionDifferentialEquiv C σ i a r k b h hSmooth q W hW hRange
        (((PB).mapIso eOmega).hom.app W s)) := by
  unfold originalRRCanonicalPointDifferentialEquiv
  rw [LinearEquiv.trans_apply, originalRROmegaPointFibreEquiv_section]
  exact originalRRAdjunctionPointDifferential_section C σ i a r k b h hSmooth q W hW hRange
    p hp (((PB).mapIso eOmega).hom.app W s)

/-- The literal frozen differential section, Ψ⁻¹(D t) pulled through eOmega,
has cotangent-fibre value 1 ⊗ D t. No trace value is used. -/
theorem originalRRCanonicalPointDifferential_frozen (t : U) :
    originalRRCanonicalPointDifferentialEquiv C σ i a r k b h hSmooth q W hW hRange
      p hp N eOmega
      (geometricComplexPointSection ((PB).obj N) p W hp
        (((PB).mapIso eOmega).inv.app W
          ((actualSectionDifferentialEquiv C σ i a r k b h hSmooth q W hW hRange).symm
            (KaehlerDifferential.D ℂ U t)))) =
      1 ⊗ₜ[U] (KaehlerDifferential.D ℂ U t) := by
  rw [originalRRCanonicalPointDifferential_section]
  have he := ConcreteCategory.congr_hom
    (congrArg (fun a => a.app W) ((PB).mapIso eOmega).inv_hom_id)
    ((actualSectionDifferentialEquiv C σ i a r k b h hSmooth q W hW hRange).symm
      (KaehlerDifferential.D ℂ U t))
  change ((PB).mapIso eOmega).hom.app W (((PB).mapIso eOmega).inv.app W _) = _ at he
  rw [he, LinearEquiv.apply_symm_apply]

end OriginalAdjunction
end ArithCoh.Faltings.RiemannRochConstruction
