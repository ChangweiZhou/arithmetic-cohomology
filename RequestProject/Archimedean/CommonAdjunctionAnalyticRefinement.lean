import RequestProject.Archimedean.ComplexFibreOriginalPrincipalAdjunction
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Common actual affine refinement for adjunction and an analytic chart

A principal open of the retained analytic affine chart is chosen inside the
original frame open and the image of the actual adjunction refinement. Its
map to the actual refined ring is obtained by the universal property of the
open immersion. The scalar compatibility and formal etaleness of this map
are proved from that geometry. No equality of the two coordinate rings is
assumed.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean.CommonAdjunctionAnalyticRefinement

section CommonRefinement

variable {X : Scheme} {T : CommRingCat}
variable (f : Spec T ⟶ X) [IsOpenImmersion f]

/-- A basic open of the actual analytic affine chart can also be required
to lie in the original frame and actual adjunction-refinement image. -/
theorem exists_commonBasicOpen
    {U V : X.Opens} (hU : IsAffineOpen U) (x : X)
    (hxU : x ∈ U) (hxV : x ∈ V) (hxRange : x ∈ f.opensRange) :
    ∃ a : Γ(X, U), x ∈ X.basicOpen a ∧
      X.basicOpen a ≤ V ∧ X.basicOpen a ≤ f.opensRange := by
  obtain ⟨a, ha, hxa⟩ :=
    hU.exists_basicOpen_le (V := V ⊓ f.opensRange) ⟨x, hxV, hxRange⟩ hxU
  exact ⟨a, hxa, ha.trans inf_le_left, ha.trans inf_le_right⟩

variable (W : X.Opens) (hW : IsAffineOpen W) (hRange : W ≤ f.opensRange)

include hRange in
private theorem commonRefinement_range : Set.range W.ι ⊆ Set.range f := by
  rintro x ⟨w, rfl⟩
  change W.ι w ∈ f.opensRange
  exact hRange w.property

/-- The inclusion of the common open lifts through the actual open immersion. -/
def commonRefinementLift : W.toScheme ⟶ Spec T :=
  IsOpenImmersion.lift f W.ι (commonRefinement_range f W hRange)

/-- The actual ring map into the common-open section ring. -/
def commonRefinementRingMap : T ⟶ Γ(X, W) :=
  Spec.homEquiv (hW.isoSpec.inv ≫ commonRefinementLift f W hRange)

/-- This ring map has exactly the constructed geometric refinement as spectrum. -/
theorem commonRefinementRingMap_spec :
    Spec.map (commonRefinementRingMap f W hW hRange) =
      hW.isoSpec.inv ≫ commonRefinementLift f W hRange :=
  Spec.map_preimage _

/-- The spectrum map composes to the original canonical affine-open map. -/
theorem commonRefinementRingMap_spec_comp :
    Spec.map (commonRefinementRingMap f W hW hRange) ≫ f = hW.fromSpec := by
  rw [commonRefinementRingMap_spec, Category.assoc]
  change hW.isoSpec.inv ≫ (commonRefinementLift f W hRange ≫ f) =
    hW.isoSpec.inv ≫ W.ι
  rw [commonRefinementLift, IsOpenImmersion.lift_fac]

/-- The same ring map is literal pullback of structure-sheaf sections. -/
theorem commonRefinementRingMap_eq_appTop :
    commonRefinementRingMap f W hW hRange =
      (Scheme.ΓSpecIso T).inv ≫ (commonRefinementLift f W hRange).appTop ≫
        W.topIso.hom := by
  have h := Scheme.ΓSpecIso_inv_naturality (commonRefinementRingMap f W hW hRange)
  rw [commonRefinementRingMap_spec, Scheme.Hom.comp_appTop,
    hW.isoSpec_inv_appTop] at h
  apply (cancel_mono (Scheme.ΓSpecIso Γ(X, W)).inv).1
  simpa only [Category.assoc] using h

/-- The common refinement is an actual open immersion. -/
instance commonRefinementRingMap_isOpenImmersion :
    IsOpenImmersion (Spec.map (commonRefinementRingMap f W hW hRange)) := by
  haveI : IsOpenImmersion
      (Spec.map (commonRefinementRingMap f W hW hRange) ≫ f) := by
    rw [commonRefinementRingMap_spec_comp]
    infer_instance
  exact IsOpenImmersion.of_comp _ f

/-- Formal etaleness comes from the actual open immersion. -/
theorem commonRefinementRingMap_formallyEtale :
    letI : Algebra T Γ(X, W) := (commonRefinementRingMap f W hW hRange).hom.toAlgebra
    Algebra.FormallyEtale T Γ(X, W) := by
  letI : Algebra T Γ(X, W) := (commonRefinementRingMap f W hW hRange).hom.toAlgebra
  have hEt : RingHom.Etale (commonRefinementRingMap f W hW hRange).hom :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mp
      (inferInstance : Etale (Spec.map (commonRefinementRingMap f W hW hRange)))
  exact hEt.formallyEtale

variable [Algebra ℂ T]
variable (g : X ⟶ Spec (CommRingCat.of ℂ))
variable (hf : f ≫ g = Spec.map (CommRingCat.ofHom (algebraMap ℂ T)))

include hf in
/-- The geometric square forces the actual scalar-section square. -/
theorem commonRefinementRingMap_scalar :
    CommRingCat.ofHom (algebraMap ℂ T) ≫ commonRefinementRingMap f W hW hRange =
      affineSectionScalarMap g W := by
  apply Spec.map_injective
  calc
    Spec.map (CommRingCat.ofHom (algebraMap ℂ T) ≫
        commonRefinementRingMap f W hW hRange) =
      Spec.map (commonRefinementRingMap f W hW hRange) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ T)) := Spec.map_comp _ _
    _ = Spec.map (commonRefinementRingMap f W hW hRange) ≫ (f ≫ g) := by rw [hf]
    _ = hW.fromSpec ≫ g := by rw [← Category.assoc, commonRefinementRingMap_spec_comp]
    _ = Spec.map (affineSectionScalarMap g W) :=
      (spec_affineSectionScalarMap g W hW).symm

/-- The constructed ring map is linear over the actual complex scalar maps. -/
def commonRefinementAlgHom :
    letI := affineSectionAlgebra g W
    T →ₐ[ℂ] Γ(X, W) := by
  letI := affineSectionAlgebra g W
  refine { (commonRefinementRingMap f W hW hRange).hom with commutes' := ?_ }
  intro c
  exact congrArg (fun k : CommRingCat.of ℂ ⟶ Γ(X, W) => k.hom c)
    (commonRefinementRingMap_scalar f W hW hRange g hf)

/-- The tower uses the original geometric scalar action on the common-open
section ring and the literal constructed refinement ring map. -/
def commonRefinementScalarTower :
    letI := affineSectionAlgebra g W
    letI : Algebra T Γ(X, W) := (commonRefinementRingMap f W hW hRange).hom.toAlgebra
    IsScalarTower ℂ T Γ(X, W) := by
  letI := affineSectionAlgebra g W
  letI : Algebra T Γ(X, W) := (commonRefinementRingMap f W hW hRange).hom.toAlgebra
  exact IsScalarTower.of_algebraMap_eq fun c =>
    (congrArg (fun k : CommRingCat.of ℂ ⟶ Γ(X, W) => k.hom c)
      (commonRefinementRingMap_scalar f W hW hRange g hf)).symm

end CommonRefinement

section OriginalPrincipal

open ComplexFibreExtendedConormal ComplexFibreOriginalPrincipalAdjunction

variable {K : Type} [Field K] [NumberField K]
variable (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1))

local instance : Algebra ℂ (chartRing C.toProjectiveFlatRelativeCurve σ i) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    (complexFibreCurveChartOpen C.toProjectiveFlatRelativeCurve σ i)

variable (a : chartRing C.toProjectiveFlatRelativeCurve σ i)

local instance : Algebra ℂ (principalRing C σ i a) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ) _

variable (r : principalRing C σ i a)

local instance : Algebra ℂ (localizedRing C σ i a r) :=
  ((algebraMap (principalRing C σ i a) (Localization.Away r)).comp
    (algebraMap ℂ (principalRing C σ i a))).toAlgebra

/-- The original two-stage principal refinement is over the original
complex base with its already specified localization scalar action. -/
theorem refinedChartMap_over_base :
    refinedChartMap C.toProjectiveFlatRelativeCurve σ i
        (principalRestriction C σ i a ≫ localizationMap C σ i a r) ≫
      complexFibreMap C.toProjectiveFlatRelativeCurve σ =
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (localizedRing C σ i a r))) := by
  let g := complexFibreMap C.toProjectiveFlatRelativeCurve σ
  let U := complexFibreCurveChartOpen C.toProjectiveFlatRelativeCurve σ i
  have hδ : affineSectionScalarMap g U ≫
      (principalRestriction C σ i a ≫ localizationMap C σ i a r) =
      CommRingCat.ofHom (algebraMap ℂ (localizedRing C σ i a r)) := by
    rw [← Category.assoc]
    change (affineSectionScalarMap g U ≫
      affineSectionRestriction
        ((complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le a)) ≫
      localizationMap C σ i a r = _
    rw [affineSectionScalarMap_restrict]
    rfl
  change (Spec.map (principalRestriction C σ i a ≫ localizationMap C σ i a r) ≫
      (complexFibreCurveChart_isAffineOpen C.toProjectiveFlatRelativeCurve σ i).fromSpec) ≫
      g = _
  rw [Category.assoc,
    ← spec_affineSectionScalarMap g U
      (complexFibreCurveChart_isAffineOpen C.toProjectiveFlatRelativeCurve σ i),
    ← Spec.map_comp, hδ]

end OriginalPrincipal

end ArithCoh.Archimedean.CommonAdjunctionAnalyticRefinement
