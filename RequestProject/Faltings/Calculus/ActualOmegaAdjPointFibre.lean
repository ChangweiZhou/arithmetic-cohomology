import RequestProject.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler
import RequestProject.RelativeCanonical.GeometricComplexPointSectionCoordinates
import RequestProject.RelativeCanonical.GeometricComplexPointSectionScalar

/-! SAME accepted global omegaAdj map on the actual moduleSpecΓ point fibre.
Immediate original FRR consumer: published actual native omegaAdj/Cartier
point tensor and intrinsic residue point metric. No Green reconstruction,
new global-e geometry,or assumed point/fibre compatibility. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Jorgenson.DeligneDualLine ArithCoh.Jorgenson.OmegaAdjKaehler
namespace ArithCoh.Faltings.RiemannRochConstruction.CanonicalPointFibre

private theorem coordinates_frame {X : Scheme.{0}} (F : X.Modules) (U : X.Opens)
    (A : ModuleTrivialOn F U) :
    Scheme.Modules.IsFrameOn ((A.e U le_rfl).symm 1) U := by
  intro W hW _
  have hres : F.presheaf.map (homOfLE hW).op ((A.e U le_rfl).symm 1) =
      (A.e W hW).symm 1 := by
    simpa only [ArithCoh.Geom.resO,map_one] using
      ModuleTrivialOn.symm_res A U W le_rfl hW (1 : Γ(X,U))
  rw [hres]
  have he (r : Γ(X,W)) : (A.e W hW) (r • (A.e W hW).symm 1) = r := by
    rw [map_smul,LinearEquiv.apply_symm_apply]
    exact mul_one r
  constructor
  · intro r t h
    exact (he r).symm.trans ((congrArg (A.e W hW) h).trans (he t))
  · intro z
    exact ⟨A.e W hW z,(A.e W hW).injective (he _)⟩

private def actualPointCoordinates {X : Scheme.{0}} (F : X.Modules)
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (U : X.Opens)
    (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hp : pU ≫ U.ι = p)
    (A : ModuleTrivialOn F U) : GeometricComplexPointFibre F p ≃ₗ[ℂ] ℂ :=
  geometricComplexPointFibreCoordinates F p U pU hp
    (sectionFrameRestrictionUnitIso F U ((A.e U le_rfl).symm 1) (coordinates_frame F U A))

private def actualPointEvaluation {X : Scheme.{0}}
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (U : X.Opens)
    (hr : Set.range p ⊆ (U : Set X)) : Γ(X,U) →+* ℂ :=
  (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv.hom.comp
    (p.appLE U ⊤ (fun x _ => hr ⟨x,rfl⟩)).hom

private theorem actualPointCoordinates_generator {X : Scheme.{0}} (F : X.Modules)
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (U : X.Opens)
    (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hp : pU ≫ U.ι = p)
    (hr : Set.range p ⊆ (U : Set X)) (A : ModuleTrivialOn F U) :
    actualPointCoordinates F p U pU hp A
      (geometricComplexPointSection F p U hr ((A.e U le_rfl).symm 1)) = 1 :=
  geometricComplexPointFibreCoordinates_section F p U pU hp hr
    ((A.e U le_rfl).symm 1) (coordinates_frame F U A)

private theorem actualPointCoordinates_section {X : Scheme.{0}} (F : X.Modules)
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (U : X.Opens)
    (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hp : pU ≫ U.ι = p)
    (hr : Set.range p ⊆ (U : Set X)) (A : ModuleTrivialOn F U) (s : Γ(F,U)) :
    actualPointCoordinates F p U pU hp A (geometricComplexPointSection F p U hr s) =
      actualPointEvaluation p U hr (A.e U le_rfl s) := by
  have hs : s = (A.e U le_rfl s) • ((A.e U le_rfl).symm 1) := by
    apply (A.e U le_rfl).injective
    rw [map_smul,LinearEquiv.apply_symm_apply,smul_eq_mul,mul_one]
  conv_lhs => rw [hs]
  rw [geometricComplexPointSection_smul,map_smul,actualPointCoordinates_generator,
    smul_eq_mul,mul_one]
  rfl

private def actualPointIsoMap {X : Scheme.{0}} {F G : X.Modules}
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (e : F ≅ G) :
    GeometricComplexPointFibre F p ≃ₗ[ℂ] GeometricComplexPointFibre G p :=
  ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
    ((Scheme.Modules.pullback p).mapIso e)).toLinearEquiv

private theorem actualPointIsoMap_section {X : Scheme.{0}} {F G : X.Modules}
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (e : F ≅ G)
    (U : X.Opens) (hr : Set.range p ⊆ (U : Set X)) (s : Γ(F,U)) :
    actualPointIsoMap p e (geometricComplexPointSection F p U hr s) =
      geometricComplexPointSection G p U hr (e.hom.app U s) := by
  let T := (Scheme.Modules.pullback p).map e.hom
  let ηF := (Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F
  let ηG := (Scheme.Modules.pullbackPushforwardAdjunction p).unit.app G
  let htop : ⊤ ≤ p ⁻¹ᵁ U := fun x _ => hr ⟨x,rfl⟩
  have hu : T.app (p ⁻¹ᵁ U) (ηF.app U s) = ηG.app U (e.hom.app U s) :=
    congrArg (fun q : F ⟶ (Scheme.Modules.pushforward p).obj
      ((Scheme.Modules.pullback p).obj G) => q.app U s)
      ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.naturality e.hom).symm
  have hn := ConcreteCategory.congr_hom
    ((Scheme.Modules.Hom.mapPresheaf T).naturality (homOfLE htop).op) (ηF.app U s)
  change T.app ⊤ (((Scheme.Modules.pullback p).obj F).presheaf.map (homOfLE htop).op
    (ηF.app U s)) = ((Scheme.Modules.pullback p).obj G).presheaf.map
      (homOfLE htop).op (ηG.app U (e.hom.app U s))
  change T.app ⊤ (((Scheme.Modules.pullback p).obj F).presheaf.map (homOfLE htop).op
      (ηF.app U s)) = ((Scheme.Modules.pullback p).obj G).presheaf.map (homOfLE htop).op
      (T.app (p ⁻¹ᵁ U) (ηF.app U s)) at hn
  rw [hn,hu]

private theorem specGamma_same : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom =
    (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv := by
  have hInv : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv =
      (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).hom := by
    rw [Scheme.ΓSpecIso_inv,StructureSheaf.globalSectionsIso_hom]
  apply (cancel_epi (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv).mp
  rw [Iso.inv_hom_id,hInv,Iso.hom_inv_id]

private theorem actualPointEvaluation_original {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of ℂ)) (U : X.Opens) (q : AffineSchemePoint f U)
    (a : Γ(X,U)) :
    actualPointEvaluation (q.val ≫ U.ι) U
      (by rintro _ ⟨x,rfl⟩; exact (q.val x).property) a =
    ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler.originalPointEvaluation f U q a := by
  have ht : U.ι.appLE U ⊤ (fun x _ => x.property) = U.topIso.inv := by
    simp only [Scheme.Opens.ι_appLE,Scheme.Opens.topIso_inv]
    congr 1
  have hq : q.val.appLE ⊤ ⊤ (fun _ _ => trivial) = q.val.appTop := by
    simp [Scheme.Hom.appLE]
  have he : (q.val ≫ U.ι).appLE U ⊤ (fun x _ => (q.val x).property) =
      U.topIso.inv ≫ q.val.appTop := by
    rw [← Scheme.Hom.appLE_comp_appLE q.val U.ι U ⊤ ⊤
      (fun x _ => x.property) (fun _ _ => trivial),ht,hq]
  change (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
    ((q.val ≫ U.ι).appLE U ⊤ (fun x _ => (q.val x).property) a) = _
  rw [he]
  unfold ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler.originalPointEvaluation
  rw [specGamma_same]
  rfl

private theorem actualPointIsoMap_normalized {X : Scheme.{0}} {F G : X.Modules}
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (e : F ≅ G) (U : X.Opens)
    (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hp : pU ≫ U.ι = p)
    (hr : Set.range p ⊆ (U : Set X)) (A : ModuleTrivialOn F U) (B : ModuleTrivialOn G U)
    (delta J : ℂ)
    (hbase : actualPointEvaluation p U hr
      (B.e U le_rfl (e.hom.app U ((A.e U le_rfl).symm 1))) / delta = 1/J)
    (v : GeometricComplexPointFibre F p) :
    actualPointCoordinates G p U pU hp B (actualPointIsoMap p e v) / delta =
      actualPointCoordinates F p U pU hp A v / J := by
  let va := geometricComplexPointSection F p U hr ((A.e U le_rfl).symm 1)
  let CA := actualPointCoordinates F p U pU hp A
  let CB := actualPointCoordinates G p U pU hp B
  have hva : CA va = 1 := actualPointCoordinates_generator F p U pU hp hr A
  have hv : v = CA v • va := by
    apply CA.injective
    rw [map_smul,hva,smul_eq_mul,mul_one]
  change CB (actualPointIsoMap p e v) / delta = CA v / J
  calc
    _ = CA v * (CB (actualPointIsoMap p e va) / delta) := by
      conv_lhs => rw [hv]
      rw [map_smul,map_smul,smul_eq_mul,mul_div_assoc]
    _ = CA v * (1/J) := by
      rw [actualPointIsoMap_section,actualPointCoordinates_section,hbase]
    _ = _ := by ring

/-- A definitional abbreviation of the literal whole-point equality;kept
opaque to elaboration so the actual global e is never expanded. -/
@[irreducible] private def wholePointStatement {X : Scheme.{0}} {F G : X.Modules}
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (e : F ≅ G) (U : X.Opens)
    (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hp : pU ≫ U.ι = p)
    (A : ModuleTrivialOn F U) (B : ModuleTrivialOn G U) (delta J : ℂ) : Prop :=
  (∀ v : GeometricComplexPointFibre F p,
    actualPointCoordinates G p U pU hp B (actualPointIsoMap p e v) / delta =
      actualPointCoordinates F p U pU hp A v / J) ∧
  (∀ (weight : ℝ) (v : GeometricComplexPointFibre F p),
    ‖actualPointCoordinates G p U pU hp B (actualPointIsoMap p e v) / delta‖ * weight =
      ‖actualPointCoordinates F p U pU hp A v / J‖ * weight)

private theorem actualPointIsoMap_normalized_whole {X : Scheme.{0}} {F G : X.Modules}
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (e : F ≅ G) (U : X.Opens)
    (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hp : pU ≫ U.ι = p)
    (hr : Set.range p ⊆ (U : Set X)) (A : ModuleTrivialOn F U) (B : ModuleTrivialOn G U)
    (delta J : ℂ)
    (hbase : actualPointEvaluation p U hr
      (B.e U le_rfl (e.hom.app U ((A.e U le_rfl).symm 1))) / delta = 1/J) :
    wholePointStatement p e U pU hp A B delta J := by
  unfold wholePointStatement
  constructor
  · intro v
    exact actualPointIsoMap_normalized p e U pU hp hr A B delta J hbase v
  · intro weight v
    exact congrArg (fun z : ℂ => ‖z‖ * weight)
      (actualPointIsoMap_normalized p e U pU hp hr A B delta J hbase v)

open ArithCoh.Projective
open ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  {c : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ}
  (D : AdjunctionChart C σ hSmooth c)
  (g : Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,fibreOpen C σ D.V))
  (hD : Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g ≤ D.dom)
  (hc : Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g ≤
    cotangentFrameDom C.toProjectiveFlatRelativeCurve σ hSmooth c)
attribute [local irreducible] omegaAdjKaehlerIso

/-- SAME global e on EVERY vector in its genuine moduleSpecGamma point
pullback,normalized by d(SAME original arithmetic lift). No section/fibre
compatibility premise is supplied. This is the actual first-factor map for
the original native omegaAdj(E)|E tensor metric and determinant receiver. -/
def actualPoint_omegaAdjKaehler_pointFibre_div_jacobian
    (q : AffineSchemePoint (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
      (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g))
    (r : Γ(space (𝓞 K) C.dimension,D.V))
    (hJ : originalPointEvaluation (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
      (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g) q
      (originalJacobian C σ hSmooth D g hD r) ≠ 0) := by
  let U := Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g
  let F := complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C)
  let G := (complexFibreMap C.toProjectiveFlatRelativeCurve σ).kaehler
  let p := q.val ≫ U.ι
  have hr : Set.range p ⊆ (U : Set (complexFibre C.toProjectiveFlatRelativeCurve σ)) := by
    rintro _ ⟨x,rfl⟩
    exact (q.val x).property
  let A := (fibreFrame C.toProjectiveFlatRelativeCurve σ (omegaAdjFrame C D.j D.a)).mono
    (hD.trans D.dom_le_omega)
  let B := (cotangentFrame C.toProjectiveFlatRelativeCurve σ hSmooth c).mono hc
  let delta := originalPointEvaluation (complexFibreMap C.toProjectiveFlatRelativeCurve σ) U q
    (B.e U le_rfl (originalDifferential C σ hSmooth D g hD r))
  let J := originalPointEvaluation (complexFibreMap C.toProjectiveFlatRelativeCurve σ) U q
    (originalJacobian C σ hSmooth D g hD r)
  let e := omegaAdjKaehlerIso C σ hSmooth
  have hbase : actualPointEvaluation p U hr
      (B.e U le_rfl (e.hom.app U ((A.e U le_rfl).symm 1))) / delta = 1/J := by
    rw [actualPointEvaluation_original]
    have h := actualPoint_omegaAdjKaehler_coefficient_div_jacobian C σ hSmooth D g hD hc q r
      ((A.e U le_rfl).symm 1) hJ
    simpa only [A,B,U,e,delta,J,ModuleTrivialOn.mono,LinearEquiv.apply_symm_apply,map_one] using h
  have result : wholePointStatement p e U q.val rfl A B delta J :=
    actualPointIsoMap_normalized_whole p e U q.val rfl hr A B delta J hbase
  exact result
end ArithCoh.Faltings.RiemannRochConstruction.CanonicalPointFibre
