import RequestProject.Faltings.Calculus.ActualCartierTensorPointSections
import Mathlib.CategoryTheory.Adjunction.Mates

/-! Immediate actual canonical N tensor metric norm-product receiver.
Private generic linear steps implement only the original-surface consumer;
no independent general duality/norm/Green framework is introduced. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField TopologicalSpace
open ArithCoh.Projective ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Archimedean ArithCoh.Jorgenson.DeligneDualLine ArithCoh.Jorgenson.OmegaAdjKaehler
open ArithCoh.Mumford.ExternalTensorOpenIso ArithCoh.Mumford.ExternalTensorSections
open ArithCoh.DRR.Divisor
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorMetricProduct
local macro "pointCoordinates%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualOmegaAdjPointFibre
    `ArithCoh.Faltings.RiemannRochConstruction.CanonicalPointFibre.actualPointCoordinates)
local macro "pointCoordinatesSection%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualOmegaAdjPointFibre
    `ArithCoh.Faltings.RiemannRochConstruction.CanonicalPointFibre.actualPointCoordinates_section)
local macro "pointCoordinatesGenerator%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualOmegaAdjPointFibre
    `ArithCoh.Faltings.RiemannRochConstruction.CanonicalPointFibre.actualPointCoordinates_generator)
local macro "pointNorm%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualOmegaCartierCanonicalPointNorm
    `ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorPoleMetric.pointNorm)
local macro "weightedPointNorm%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualCartierFactorTensorPointMetric
    `ArithCoh.Faltings.RiemannRochConstruction.FactorTensorPointMetric.weightedPointNorm)
local macro "sectionProduct%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualCartierTensorPointSections
    `ArithCoh.Faltings.RiemannRochConstruction.TensorPointSections.sectionProduct_of_tensor)
elab "unfoldSectionProductAt" h:ident : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let id ← Lean.Elab.Tactic.getFVarId h
    Lean.Elab.Tactic.unfoldLocalDecl
      (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualCartierTensorPointSections
        `ArithCoh.Faltings.RiemannRochConstruction.TensorPointSections.sectionProductStatement) id

private theorem pointNorm_smul {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : InnerProductSpace.Core ℂ V) (a : ℂ) (v : V) :
    pointNorm% c (a • v) = ‖a‖ * pointNorm% c v := by
  letI := c
  letI : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  letI : NormedSpace ℂ V := InnerProductSpace.Core.toNormedSpace
  exact norm_smul a v

private theorem pointNorm_of_coordinate {V : Type*} [AddCommGroup V] [Module ℂ V]
    (a : V ≃ₗ[ℂ] ℂ) (u : V) (hu : a u = 1)
    (c : InnerProductSpace.Core ℂ V) (v : V) :
    pointNorm% c v = ‖a v‖ * pointNorm% c u := by
  have hv : v = a v • u := by
    apply a.injective
    rw [map_smul,smul_eq_mul,hu,mul_one]
  calc
    _ = pointNorm% c (a v • u) := congrArg (pointNorm% c) hv
    _ = _ := pointNorm_smul c (a v) u

private theorem coordinate_transport {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (a : V ≃ₗ[ℂ] ℂ) (b : W ≃ₗ[ℂ] ℂ)
    (e : V ≃ₗ[ℂ] W) (u : V) (ha : a u = 1) (hb : b (e u) = 1) (v : V) :
    a v = b (e v) := by
  have hv : v = a v • u := by
    apply a.injective
    rw [map_smul,smul_eq_mul,ha,mul_one]
  calc
    _ = b (e (a v • u)) := by rw [map_smul,map_smul,smul_eq_mul,hb,mul_one]
    _ = _ := congrArg (fun z => b (e z)) hv.symm

namespace PointComp
variable {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (F : Z.Modules)

private theorem unit_section (W : Z.Opens) (s : Γ(F,W)) :
    ((Scheme.Modules.pullbackComp f g).hom.app F).app ((f ≫ g) ⁻¹ᵁ W)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        ((Scheme.Modules.pullback g).obj F)).app (g ⁻¹ᵁ W)
          (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F).app W s)) =
    ((Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).unit.app F).app W s := by
  have hu := unit_conjugateEquiv
    ((Scheme.Modules.pullbackPushforwardAdjunction g).comp (Scheme.Modules.pullbackPushforwardAdjunction f))
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g))
    (Scheme.Modules.pullbackComp f g).inv F
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at hu
  have hv := congrArg (fun α => α ≫ (Scheme.Modules.pushforward (f ≫ g)).map
    ((Scheme.Modules.pullbackComp f g).hom.app F)) hu
  simp only [Category.assoc,← Functor.map_comp,Iso.inv_hom_id_app] at hv
  rw [Adjunction.comp_unit_app] at hv
  have he := ConcreteCategory.congr_hom (congrArg (fun α => α.app W) hv) s
  exact he


variable {A B : Scheme.{0}} (f : B ⟶ A) (F : A.Modules)
  (p : Spec (CommRingCat.of ℂ) ⟶ B)

private theorem point_section_comp (W : A.Opens) (U : B.Opens)
    (hU : U ≤ f ⁻¹ᵁ W) (hpU : Set.range p ⊆ (U : Set B)) (β : Γ(F,W)) :
    ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map (((Scheme.Modules.pullbackComp p f).app F).hom))
      (geometricComplexPointSection ((Scheme.Modules.pullback f).obj F) p U hpU
        (((Scheme.Modules.pullback f).obj F).presheaf.map (homOfLE hU).op
          (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).app W β))) =
      geometricComplexPointSection F (p ≫ f) W
        (by rintro _ ⟨x,rfl⟩; exact hU (hpU ⟨x,rfl⟩)) β := by
  rw [geometricComplexPointSection_restrict]
  let e := (Scheme.Modules.pullbackComp p f).hom.app F
  let hp : ⊤ ≤ p ⁻¹ᵁ (f ⁻¹ᵁ W) := by
    intro x _
    exact hU (hpU ⟨x,rfl⟩)
  let b := (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app
      ((Scheme.Modules.pullback f).obj F)).app (f ⁻¹ᵁ W)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).app W β))
  have hn := ConcreteCategory.congr_hom
    ((Scheme.Modules.Hom.mapPresheaf e).naturality (homOfLE hp).op) b
  dsimp only [geometricComplexPointSection]
  change e.app ⊤
    (((Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback f).obj F)).presheaf.map
      (homOfLE hp).op b) = _
  change e.app ⊤
    (((Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback f).obj F)).presheaf.map
      (homOfLE hp).op b) =
    ((Scheme.Modules.pullback (p ≫ f)).obj F).presheaf.map (homOfLE hp).op
      (e.app (p ⁻¹ᵁ (f ⁻¹ᵁ W)) b) at hn
  rw [hn]
  dsimp only [e,b]
  exact congrArg (fun s => ((Scheme.Modules.pullback (p ≫ f)).obj F).presheaf.map
    (homOfLE hp).op s) (unit_section p f F W β)

end PointComp

private def arithmeticFactorIso {X Y : Scheme.{0}} (f : X ⟶ Y)
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (F : Y.Modules) :
    GeometricComplexPointFibre ((Scheme.Modules.pullback f).obj F) p ≃ₗ[ℂ]
      GeometricComplexPointFibre F (p ≫ f) :=
  ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
    ((Scheme.Modules.pullbackComp p f).app F)).toLinearEquiv

private theorem arithmeticFactorIso_section {X Y : Scheme.{0}} (f : X ⟶ Y)
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (F : Y.Modules)
    (W : Y.Opens) (U : X.Opens) (hU : U ≤ f ⁻¹ᵁ W)
    (hrU : Set.range p ⊆ (U : Set X))
    (hrW : Set.range (p ≫ f) ⊆ (W : Set Y)) (s : Γ(F,W)) :
    arithmeticFactorIso f p F
      (geometricComplexPointSection ((Scheme.Modules.pullback f).obj F) p U hrU
        (pulledSection f F W U hU s)) = geometricComplexPointSection F (p ≫ f) W hrW s := by
  exact PointComp.point_section_comp f F p W U hU hrU s

private theorem actual_tensor_norm_product {X Y : Scheme.{0}} (f : X ⟶ Y)
    (F G : Y.Modules) (hF : LocallyRankOne F) (hG : LocallyRankOne G)
    (p : Spec (CommRingCat.of ℂ) ⟶ X)
    (W : Y.Opens) (pW : Spec (CommRingCat.of ℂ) ⟶ W.toScheme) (hpW : pW ≫ W.ι = p ≫ f)
    (hrW : Set.range (p ≫ f) ⊆ (W : Set Y))
    (U : X.Opens) (hU : U ≤ f ⁻¹ᵁ W) (hrU : Set.range p ⊆ (U : Set X))
    (A : ModuleTrivialOn F W) (B : ModuleTrivialOn G W)
    (aN : GeometricComplexPointFibre (sheafTensor F G) (p ≫ f) ≃ₗ[ℂ] ℂ)
    (haN : aN = pointCoordinates% (sheafTensor F G) (p ≫ f) W pW hpW (tensorFrame hF hG A B))
    (beta : Γ(F,W)) (hbeta : A.e W le_rfl beta = 1)
    (aF : GeometricComplexPointFibre ((Scheme.Modules.pullback f).obj F) p ≃ₗ[ℂ] ℂ)
    (cF : InnerProductSpace.Core ℂ (GeometricComplexPointFibre ((Scheme.Modules.pullback f).obj F) p))
    (cG : InnerProductSpace.Core ℂ (GeometricComplexPointFibre G (p ≫ f)))
    (haF : aF (geometricComplexPointSection ((Scheme.Modules.pullback f).obj F) p U hrU
      (pulledSection f F W U hU beta)) = 1)
    (hprod : 0 <
      pointNorm% cF (geometricComplexPointSection ((Scheme.Modules.pullback f).obj F) p U hrU
        (pulledSection f F W U hU beta)) *
      pointNorm% cG (geometricComplexPointSection G (p ≫ f) W hrW ((B.e W le_rfl).symm 1)))
    (cN : InnerProductSpace.Core ℂ (GeometricComplexPointFibre (sheafTensor F G) (p ≫ f)))
    (hcN : cN = (geometricFibreWeightedHermitianCore (sheafTensor F G) (p ≫ f) aN
      (pointNorm% cF (geometricComplexPointSection ((Scheme.Modules.pullback f).obj F) p U hrU
          (pulledSection f F W U hU beta)) *
        pointNorm% cG (geometricComplexPointSection G (p ≫ f) W hrW ((B.e W le_rfl).symm 1)))⁻¹
      (inv_pos.mpr hprod)))
    (s : Γ(F,W)) (t : Γ(G,W)) :
    pointNorm% cN
      (geometricComplexPointSection (sheafTensor F G) (p ≫ f) W hrW
        (sheafTensorSection F G W (s ⊗ₜ[Γ(Y,W)] t))) =
    pointNorm% cF (geometricComplexPointSection ((Scheme.Modules.pullback f).obj F) p U hrU
      (pulledSection f F W U hU s)) *
    pointNorm% cG (geometricComplexPointSection G (p ≫ f) W hrW t) := by
  rw [hcN]
  let a := pointCoordinates% F (p ≫ f) W pW hpW A
  let b := pointCoordinates% G (p ≫ f) W pW hpW B
  let uf := geometricComplexPointSection ((Scheme.Modules.pullback f).obj F) p U hrU
    (pulledSection f F W U hU beta)
  let ug := geometricComplexPointSection G (p ≫ f) W hrW ((B.e W le_rfl).symm 1)
  have ha : a (geometricComplexPointSection F (p ≫ f) W hrW beta) = 1 := by
    rw [pointCoordinatesSection% F (p ≫ f) W pW hpW hrW A,hbeta,map_one]
  have hb : b ug = 1 := pointCoordinatesGenerator% G (p ≫ f) W pW hpW hrW B
  have he : a (arithmeticFactorIso f p F uf) = 1 := by
    rw [arithmeticFactorIso_section f p F W U hU hrU hrW]
    exact ha
  have hs := pointNorm_of_coordinate aF uf haF cF
    (geometricComplexPointSection ((Scheme.Modules.pullback f).obj F) p U hrU (pulledSection f F W U hU s))
  rw [coordinate_transport aF a (arithmeticFactorIso f p F) uf haF he,
    arithmeticFactorIso_section f p F W U hU hrU hrW] at hs
  have ht := pointNorm_of_coordinate b ug hb cG (geometricComplexPointSection G (p ≫ f) W hrW t)
  have hn := sectionProduct% F G hF hG (p ≫ f) W pW hpW hrW A B aN haN
  unfoldSectionProductAt hn
  have hc := weightedPointNorm% (sheafTensor F G) (p ≫ f) aN _ (inv_pos.mpr hprod)
    (geometricComplexPointSection (sheafTensor F G) (p ≫ f) W hrW
      (sheafTensorSection F G W (s ⊗ₜ[Γ(Y,W)] t)))
  rw [div_inv_eq_mul,hn s t,norm_mul] at hc
  rw [hs,ht]
  exact hc.trans (by ring)

local macro "rawSection%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualOmegaAdjRawPointNormalization
    `ArithCoh.Faltings.RiemannRochConstruction.CanonicalRawPoint.rawSection)
local macro "omegaPointCore%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualOmegaCartierCanonicalPointNorm
    `ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorPoleMetric.omegaPointCore)
local macro "weightPos%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualCartierFactorTensorPointMetric
    `ArithCoh.Faltings.RiemannRochConstruction.FactorTensorPointMetric.actualFactorUnitWeight_pos)
elab "unfoldRawPointAt" h:ident : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let id ← Lean.Elab.Tactic.getFVarId h
    Lean.Elab.Tactic.unfoldLocalDecl
      (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualOmegaAdjRawPointNormalization
        `ArithCoh.Faltings.RiemannRochConstruction.CanonicalRawPoint.rawPointStatement) id

private theorem rawFrame_coordinate_one {Y : Scheme.{0}} {F G : Y.Modules}
    (hF : LocallyRankOne F) (hG : LocallyRankOne G) {Z : Y.Opens}
    (T : ModuleTrivialOn (sheafTensor F G) Z) (AN : ModuleTrivialOn F Z) (AP : ModuleTrivialOn G Z)
    (hT : T = tensorFrame hF hG AN AP) (W : Y.Opens) (hW : W ≤ Z) :
    T.e W hW (rawSection% AN AP W hW) = 1 := by
  rw [hT]
  change (tensorFrame hF hG AN AP).e W hW
    (sheafTensorSection F G W ((AN.e W hW).symm 1 ⊗ₜ[Γ(Y,W)] (AP.e W hW).symm 1)) = 1
  rw [tensorFrame_tmul,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,mul_one]

local macro "rawPoint%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.Calculus.ActualOmegaAdjRawPointNormalization
    `ArithCoh.Faltings.RiemannRochConstruction.CanonicalRawPoint.rawPointStatement)

private def tensor_norm_product_of_raw {X Y : Scheme.{0}} (f : X ⟶ Y)
    (FN FP G : Y.Modules) (hFN : LocallyRankOne FN) (hFP : LocallyRankOne FP) (hG : LocallyRankOne G)
    {Z : Y.Opens} (T : ModuleTrivialOn (sheafTensor FN FP) Z)
    (AN : ModuleTrivialOn FN Z) (AP : ModuleTrivialOn FP Z)
    (hT : T = tensorFrame hFN hFP AN AP)
    (W : Y.Opens) (hW : W ≤ Z) (U : X.Opens) (hU : U ≤ f ⁻¹ᵁ W) (hU0 : U ≤ f ⁻¹ᵁ Z)
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme)
    (hp : pU ≫ U.ι = p) (hrU : Set.range p ⊆ (U : Set X))
    (pW : Spec (CommRingCat.of ℂ) ⟶ W.toScheme) (hpW : pW ≫ W.ι = p ≫ f)
    (hrW : Set.range (p ≫ f) ⊆ (W : Set Y)) (B : ModuleTrivialOn G W)
    (aN : GeometricComplexPointFibre (sheafTensor (sheafTensor FN FP) G) (p ≫ f) ≃ₗ[ℂ] ℂ)
    (haN : aN = pointCoordinates% (sheafTensor (sheafTensor FN FP) G) (p ≫ f) W pW hpW
      (tensorFrame (sheafTensor_locallyRankOne FN FP hFN hFP) hG (T.mono hW) B))
    (cF : InnerProductSpace.Core ℂ (GeometricComplexPointFibre ((Scheme.Modules.pullback f).obj (sheafTensor FN FP)) p))
    (cG : InnerProductSpace.Core ℂ (GeometricComplexPointFibre G (p ≫ f)))
    (hRaw : rawPoint% f T AN AP W hW U hU hU0 p pU hp hrU)
    (hprod : 0 <
      pointNorm% cF (geometricComplexPointSection ((Scheme.Modules.pullback f).obj (sheafTensor FN FP)) p U hrU
        (pulledSection f (sheafTensor FN FP) W U hU (rawSection% AN AP W hW))) *
      pointNorm% cG (geometricComplexPointSection G (p ≫ f) W hrW ((B.e W le_rfl).symm 1)))
    (cN : InnerProductSpace.Core ℂ (GeometricComplexPointFibre (sheafTensor (sheafTensor FN FP) G) (p ≫ f)))
    (hcN : cN = geometricFibreWeightedHermitianCore (sheafTensor (sheafTensor FN FP) G) (p ≫ f) aN
      (pointNorm% cF (geometricComplexPointSection ((Scheme.Modules.pullback f).obj (sheafTensor FN FP)) p U hrU
          (pulledSection f (sheafTensor FN FP) W U hU (rawSection% AN AP W hW))) *
        pointNorm% cG (geometricComplexPointSection G (p ≫ f) W hrW ((B.e W le_rfl).symm 1)))⁻¹
      (inv_pos.mpr hprod)) :=
  let beta := rawSection% AN AP W hW
  let aF := pointCoordinates% ((Scheme.Modules.pullback f).obj (sheafTensor FN FP)) p U pU hp
    ((pullbackCoordinates f T).mono hU0)
  let haF : aF (geometricComplexPointSection ((Scheme.Modules.pullback f).obj (sheafTensor FN FP)) p U hrU
      (pulledSection f (sheafTensor FN FP) W U hU beta)) = 1 := by
    unfoldRawPointAt hRaw
    exact hRaw
  actual_tensor_norm_product f (sheafTensor FN FP) G
    (sheafTensor_locallyRankOne FN FP hFN hFP) hG
    p W pW hpW hrW U hU hrU (T.mono hW) B aN haN
    beta (rawFrame_coordinate_one hFN hFP T AN AP hT W hW)
    aF cF cG haF hprod cN hcN

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  {c : ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ}
  (D : AdjunctionChart C σ hSmooth c)
  (g : Γ(complexFibre C.toProjectiveFlatRelativeCurve σ,fibreOpen C σ D.V))
  (hD : Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g ≤ D.dom)
  (hc : Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g ≤
    cotangentFrameDom C.toProjectiveFlatRelativeCurve σ hSmooth c)
  (q : AffineSchemePoint (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g))
  (x : C.X)
  (hCartier : C.embedding ⁻¹ᵁ D.V ≤ lineInverseCover (immersionIdealSheaf E.ι) E.cartier x)
  (hJ : ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler.originalPointEvaluation
    (complexFibreMap C.toProjectiveFlatRelativeCurve σ)
    (Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g) q
    (ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler.originalJacobian C σ hSmooth D g hD
      (CanonicalTensorPoleMetric.actualCartierFrameAmbientLift C E σ hSmooth D x hCartier)) ≠ 0)
  (rho otherG : ℝ) (hG : 0 < otherG)
attribute [local irreducible] omegaAdjKaehlerIso

@[irreducible] private def actualProductStatement : Prop :=
  let U := Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g
  let p := q.val ≫ U.ι
  let pa := p ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ
  let hrU : Set.range p ⊆ (U : Set (complexFibre C.toProjectiveFlatRelativeCurve σ)) :=
    by rintro _ ⟨y,rfl⟩; exact (q.val y).property
  let W := C.embedding ⁻¹ᵁ D.V
  let hU := (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le g
  let hrW : Set.range pa ⊆ (W : Set C.X) :=
    by rintro _ ⟨y,rfl⟩; exact hU ((q.val y).property)
  let pW := IsOpenImmersion.lift W.ι pa (by simpa using hrW)
  let hpW : pW ≫ W.ι = pa := IsOpenImmersion.lift_fac _ _ _
  let hW := le_inf (C.embedding.preimage_mono D.hj) (C.embedding.preimage_mono D.ha)
  let Z := conormalCover C D.j ⊓ C.embedding ⁻¹ᵁ standardOpen (𝓞 K) C.dimension D.a
  let AN : ModuleTrivialOn _ Z := ((serreChartCoordinates
    (normalDeterminantCocycle (conormalCover C) (conormalCoordinates C)) D.j).mono inf_le_left)
  let AP : ModuleTrivialOn _ Z := ((lineCoordinatesOfRestrictionIso (serreTargetAmbientFrame C D.a)).mono inf_le_right)
  let B := (CanonicalCartierTensor.inverseCoordinates C E x).mono hCartier
  let Q := (cotangentFrame C.toProjectiveFlatRelativeCurve σ hSmooth c).mono hc
  let r := CanonicalTensorPoleMetric.actualCartierFrameAmbientLift C E σ hSmooth D x hCartier
  let delta := ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler.originalPointEvaluation
    (complexFibreMap C.toProjectiveFlatRelativeCurve σ) U q
    (Q.e U le_rfl (ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler.originalDifferential C σ hSmooth D g hD r))
  let H := Real.exp rho / ‖delta‖ * otherG
  let hH : 0 < H := mul_pos (div_pos (Real.exp_pos rho) (norm_pos_iff.mpr
    (ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler.actualPoint_differential_ne_zero
      C σ hSmooth D g hD hc q r hJ))) hG
  let cF := omegaPointCore% p (omegaAdjKaehlerIso C σ hSmooth) U q.val rfl Q rho
  let cG := CanonicalCartierTensor.canonicalInversePointCore C E pa W pW hpW x hCartier H hH
  ∀ (s : Γ(omegaAdj C,W))
    (t : Γ(lineInverse (immersionIdealSheaf E.ι) E.cartier,W)),
    pointNorm% (FactorTensorPointMetric.actualFactorTensorPointCore
      C E σ hSmooth D g hD hc q x hCartier hJ rho otherG hG)
      (geometricComplexPointSection (arithmeticSerreTarget C (immersionIdealSheaf E.ι) E.cartier)
        pa W hrW (sheafTensorSection (omegaAdj C) (lineInverse (immersionIdealSheaf E.ι) E.cartier) W
          (s ⊗ₜ[Γ(C.X,W)] t))) =
    pointNorm% cF (geometricComplexPointSection (complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C))
      p U hrU (pulledSection (complexFibreι C.toProjectiveFlatRelativeCurve σ) (omegaAdj C) W U hU s)) *
      pointNorm% cG (geometricComplexPointSection (lineInverse (immersionIdealSheaf E.ι) E.cartier) pa W hrW t)

/-- EVERY original actual tensor section has the product of its TRUE factor
norms under the SAME geometric point maps. No tensor/isometry/frame/evaluation
comparison is supplied:all calibrations are actual proved producers. -/
theorem actualCartierTensorPointNormProduct :
    actualProductStatement C E σ hSmooth D g hD hc q x hCartier hJ rho otherG hG := by
  unfold actualProductStatement
  exact
    let U := Scheme.basicOpen (complexFibre C.toProjectiveFlatRelativeCurve σ) g
    let p := q.val ≫ U.ι
    let pa := p ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ
    let hrU : Set.range p ⊆ (U : Set (complexFibre C.toProjectiveFlatRelativeCurve σ)) :=
      by rintro _ ⟨y,rfl⟩; exact (q.val y).property
    let W := C.embedding ⁻¹ᵁ D.V
    let hU := (complexFibre C.toProjectiveFlatRelativeCurve σ).basicOpen_le g
    let hrW : Set.range pa ⊆ (W : Set C.X) :=
      by rintro _ ⟨y,rfl⟩; exact hU ((q.val y).property)
    let pW := IsOpenImmersion.lift W.ι pa (by simpa using hrW)
    let hpW : pW ≫ W.ι = pa := IsOpenImmersion.lift_fac _ _ _
    let hW := le_inf (C.embedding.preimage_mono D.hj) (C.embedding.preimage_mono D.ha)
    let Z := conormalCover C D.j ⊓ C.embedding ⁻¹ᵁ standardOpen (𝓞 K) C.dimension D.a
    let AN : ModuleTrivialOn _ Z := ((serreChartCoordinates
      (normalDeterminantCocycle (conormalCover C) (conormalCoordinates C)) D.j).mono inf_le_left)
    let AP : ModuleTrivialOn _ Z := ((lineCoordinatesOfRestrictionIso (serreTargetAmbientFrame C D.a)).mono inf_le_right)
    let B := (CanonicalCartierTensor.inverseCoordinates C E x).mono hCartier
    let Q := (cotangentFrame C.toProjectiveFlatRelativeCurve σ hSmooth c).mono hc
    let r := CanonicalTensorPoleMetric.actualCartierFrameAmbientLift C E σ hSmooth D x hCartier
    let delta := ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler.originalPointEvaluation
      (complexFibreMap C.toProjectiveFlatRelativeCurve σ) U q
      (Q.e U le_rfl (ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler.originalDifferential C σ hSmooth D g hD r))
    let H := Real.exp rho / ‖delta‖ * otherG
    let hH : 0 < H := mul_pos (div_pos (Real.exp_pos rho) (norm_pos_iff.mpr
      (ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler.actualPoint_differential_ne_zero
        C σ hSmooth D g hD hc q r hJ))) hG
    let cF := omegaPointCore% p (omegaAdjKaehlerIso C σ hSmooth) U q.val rfl Q rho
    let cG := CanonicalCartierTensor.canonicalInversePointCore C E pa W pW hpW x hCartier H hH
    tensor_norm_product_of_raw (complexFibreι C.toProjectiveFlatRelativeCurve σ)
      (arithmeticNormalDeterminant C) (arithmeticAmbientCanonical C)
      (lineInverse (immersionIdealSheaf E.ι) E.cartier)
      (arithmeticNormalDeterminant_locallyRankOne C) (arithmeticAmbientCanonical_locallyRankOne C)
      (lineInverse_locallyRankOne (immersionIdealSheaf E.ι) E.cartier)
      (omegaAdjFrame C D.j D.a) AN AP rfl W hW U hU (hD.trans D.dom_le_omega)
      p q.val rfl hrU pW hpW hrW B
      (FactorTensorPointMetric.actualTensorPointCoordinate C E σ hSmooth D g q x hCartier) rfl
      cF cG
      (CanonicalRawPoint.actualOmegaAdjRawPointCoordinate C σ hSmooth D g hD q W hW hU)
      (weightPos% C E σ hSmooth D g hD hc q x hCartier hJ rho otherG hG)
      (FactorTensorPointMetric.actualFactorTensorPointCore C E σ hSmooth D g hD hc q x hCartier hJ rho otherG hG) rfl
end ArithCoh.Faltings.RiemannRochConstruction.CanonicalTensorMetricProduct
