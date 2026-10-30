import FaltingsRRHorizontalTraceFrameDeterminant

/-! Phase A3, carrier step (R4) of `ActualRRTraceAdjunctionFrameIdentity`.

The carrier `actualRRTraceFrameCarrier C E σ j` identifies Codex's native
E-then-point fibre of `S|E` at the support point `j` with our point fibre of
`complexLine S` at the same point (canonical pullback-composition maps). Under it
the native generic evaluation of every vector of `K ⊗ H0(E, S|E)` is our support
evaluation of its scalar extension (`actualRRTraceFrameCarrier_native`).

Generic coherence lemmas (all schemes and maps variables) come first. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization ArithCoh.Archimedean.H1BaseChange
namespace ArithCoh.Faltings.RiemannRochConstruction.TraceFrameCarrier


theorem pullback_map_congr {X Y P : Scheme.{0}} (r : P ⟶ Y) (m₁ m₂ : Y ⟶ X) (e : m₁ = m₂)
    (F : X.Modules) :
    (Scheme.Modules.pullback r).map ((Scheme.Modules.pullbackCongr e).hom.app F) =
      (Scheme.Modules.pullbackComp r m₁).hom.app F ≫
        (Scheme.Modules.pullbackCongr (congrArg (fun m => r ≫ m) e)).hom.app F ≫
        (Scheme.Modules.pullbackComp r m₂).inv.app F := by
  subst e
  change (Scheme.Modules.pullback r).map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id]
  change _ = (Scheme.Modules.pullbackComp r m₁).hom.app F ≫ 𝟙 _ ≫
    (Scheme.Modules.pullbackComp r m₁).inv.app F
  rw [Category.id_comp, Iso.hom_inv_id_app]
  rfl

theorem pullback_assoc_app {X Y Z P : Scheme.{0}} (r : P ⟶ Z) (f : Z ⟶ Y) (g : Y ⟶ X)
    (F : X.Modules) :
    (Scheme.Modules.pullbackComp r (f ≫ g)).inv.app F ≫
      (Scheme.Modules.pullback r).map ((Scheme.Modules.pullbackComp f g).inv.app F) ≫
      (Scheme.Modules.pullbackComp r f).hom.app ((Scheme.Modules.pullback g).obj F) ≫
      (Scheme.Modules.pullbackComp (r ≫ f) g).hom.app F =
    (Scheme.Modules.pullbackCongr (Category.assoc r f g).symm).hom.app F := by
  have h₁ := congrArg (fun η => η.app F)
    (Scheme.Modules.pseudofunctor_associativity r f g)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.id_comp] at h₁
  exact h₁

theorem pullback_map_comp_hom {X Y Z P : Scheme.{0}} (r : P ⟶ Z) (f : Z ⟶ Y) (g : Y ⟶ X)
    (F : X.Modules) :
    (Scheme.Modules.pullback r).map ((Scheme.Modules.pullbackComp f g).hom.app F) =
      (Scheme.Modules.pullbackComp r f).hom.app ((Scheme.Modules.pullback g).obj F) ≫
        (Scheme.Modules.pullbackComp (r ≫ f) g).hom.app F ≫
        (Scheme.Modules.pullbackCongr (Category.assoc r f g).symm).inv.app F ≫
        (Scheme.Modules.pullbackComp r (f ≫ g)).inv.app F := by
  have h₂ : (Scheme.Modules.pullback r).map ((Scheme.Modules.pullbackComp f g).inv.app F) ≫
      (Scheme.Modules.pullbackComp r f).hom.app ((Scheme.Modules.pullback g).obj F) ≫
      (Scheme.Modules.pullbackComp (r ≫ f) g).hom.app F =
      (Scheme.Modules.pullbackComp r (f ≫ g)).hom.app F ≫
        (Scheme.Modules.pullbackCongr (Category.assoc r f g).symm).hom.app F := by
    rw [← pullback_assoc_app r f g F, Iso.hom_inv_id_app_assoc]
  rw [← cancel_epi ((Scheme.Modules.pullback r).map ((Scheme.Modules.pullbackComp f g).inv.app F)),
    ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, reassoc_of% h₂,
    Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app]
  rfl

theorem pullback_map_comp_inv {X Y Z P : Scheme.{0}} (r : P ⟶ Z) (f : Z ⟶ Y) (g : Y ⟶ X)
    (F : X.Modules) :
    (Scheme.Modules.pullback r).map ((Scheme.Modules.pullbackComp f g).inv.app F) =
      (Scheme.Modules.pullbackComp r (f ≫ g)).hom.app F ≫
        (Scheme.Modules.pullbackCongr (Category.assoc r f g).symm).hom.app F ≫
        (Scheme.Modules.pullbackComp (r ≫ f) g).inv.app F ≫
        (Scheme.Modules.pullbackComp r f).inv.app ((Scheme.Modules.pullback g).obj F) := by
  rw [← pullback_assoc_app r f g F]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app]
  erw [Category.comp_id]

@[reassoc]
theorem pullbackCongr_chain {X Y : Scheme.{0}} (a b c d : Y ⟶ X) (e₁ : b = a) (e₂ : b = c)
    (e₃ : c = d) (e : a = d) (F : X.Modules) :
    (Scheme.Modules.pullbackCongr e₁).inv.app F ≫ (Scheme.Modules.pullbackCongr e₂).hom.app F ≫
      (Scheme.Modules.pullbackCongr e₃).hom.app F = (Scheme.Modules.pullbackCongr e).hom.app F := by
  subst e₁ e₂ e₃
  rfl

variable {X D Fb Sσ P : Scheme.{0}} (ι : D ⟶ X) (πf : Fb ⟶ X) (incl : Sσ ⟶ Fb)
  (first : Sσ ⟶ D) (hsq : incl ≫ πf = first ≫ ι) (F : X.Modules) (r : P ⟶ Sσ)

theorem coeff_point_coherence (h : (r ≫ first) ≫ ι = (r ≫ incl) ≫ πf) :
    (Scheme.Modules.pullbackComp r first).inv.app ((Scheme.Modules.pullback ι).obj F) ≫
      (Scheme.Modules.pullback r).map
        ((Scheme.Modules.pullbackComp first ι ≪≫ Scheme.Modules.pullbackCongr hsq.symm ≪≫
          (Scheme.Modules.pullbackComp incl πf).symm).app F).hom ≫
      (Scheme.Modules.pullbackComp r incl).hom.app ((Scheme.Modules.pullback πf).obj F) =
    (Scheme.Modules.pullbackComp (r ≫ first) ι).hom.app F ≫
      (Scheme.Modules.pullbackCongr h).hom.app F ≫
      (Scheme.Modules.pullbackComp (r ≫ incl) πf).inv.app F := by
  rw [Iso.app_hom, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    NatTrans.comp_app, Functor.map_comp, Functor.map_comp,
    pullback_map_comp_hom, pullback_map_congr, pullback_map_comp_inv]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
  rw [pullbackCongr_chain_assoc _ _ _ _ _ _ _ h]
  erw [Category.comp_id]
end ArithCoh.Faltings.RiemannRochConstruction.TraceFrameCarrier

namespace ArithCoh.Faltings.RiemannRochConstruction.TraceFrameCarrier
local notation "Γp" => moduleSpecΓFunctor (R := CommRingCat.of ℂ)
local notation "Pt" => Spec (CommRingCat.of ℂ)
theorem point_coeff_unit {X D Fb Sσ : Scheme.{0}} (ι : D ⟶ X) (πf : Fb ⟶ X) (incl : Sσ ⟶ Fb)
    (first : Sσ ⟶ D) (hsq : incl ≫ πf = first ≫ ι) (F : X.Modules)
    (r : Pt ⟶ Sσ) (q₀ : Pt ⟶ Fb) (hr : r ≫ incl = q₀) (a : Pt ⟶ D) (ha : r ≫ first = a)
    (hq : a ≫ ι = q₀ ≫ πf) (t : Γ((Scheme.Modules.pullback ι).obj F, ⊤)) :
    ((Γp).mapIso ((Scheme.Modules.pullbackComp r incl).app ((Scheme.Modules.pullback πf).obj F) ≪≫
        (Scheme.Modules.pullbackCongr hr).app ((Scheme.Modules.pullback πf).obj F))).hom
      (((Scheme.Modules.pullbackPushforwardAdjunction r).unit.app
          ((Scheme.Modules.pullback incl).obj ((Scheme.Modules.pullback πf).obj F))).app ⊤
        (((Scheme.Modules.pullbackComp first ι ≪≫ Scheme.Modules.pullbackCongr hsq.symm ≪≫
            (Scheme.Modules.pullbackComp incl πf).symm).app F).hom.app ⊤
          (((Scheme.Modules.pullbackPushforwardAdjunction first).unit.app
            ((Scheme.Modules.pullback ι).obj F)).app ⊤ t))) =
    ((Γp).mapIso ((Scheme.Modules.pullbackComp a ι).app F ≪≫
        (Scheme.Modules.pullbackCongr hq).app F ≪≫
        (Scheme.Modules.pullbackComp q₀ πf).symm.app F)).hom
      (((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app
        ((Scheme.Modules.pullback ι).obj F)).app ⊤ t) := by
  subst hr ha
  let Q : (Scheme.Modules.pullback first).obj ((Scheme.Modules.pullback ι).obj F) ⟶
      (Scheme.Modules.pullback incl).obj ((Scheme.Modules.pullback πf).obj F) :=
    ((Scheme.Modules.pullbackComp first ι ≪≫ Scheme.Modules.pullbackCongr hsq.symm ≪≫
      (Scheme.Modules.pullbackComp incl πf).symm).app F).hom
  have h₁ := (pullbackUnit_naturality r Q ⊤
    (((Scheme.Modules.pullbackPushforwardAdjunction first).unit.app
      ((Scheme.Modules.pullback ι).obj F)).app ⊤ t)).symm
  have h₂ := (comp_unit_section r first ((Scheme.Modules.pullback ι).obj F) ⊤ t).symm
  erw [h₁, h₂]
  have hc := coeff_point_coherence ι πf incl first hsq F r hq
  change ((Scheme.Modules.pullbackComp r incl).hom.app ((Scheme.Modules.pullback πf).obj F) ≫
      (Scheme.Modules.pullbackCongr (rfl : r ≫ incl = r ≫ incl)).hom.app
        ((Scheme.Modules.pullback πf).obj F)).app ⊤
      (((Scheme.Modules.pullback r).map
        ((Scheme.Modules.pullbackComp first ι ≪≫ Scheme.Modules.pullbackCongr hsq.symm ≪≫
          (Scheme.Modules.pullbackComp incl πf).symm).app F).hom).app ⊤
        (((Scheme.Modules.pullbackComp r first).inv.app ((Scheme.Modules.pullback ι).obj F)).app ⊤
          (((Scheme.Modules.pullbackPushforwardAdjunction (r ≫ first)).unit.app
            ((Scheme.Modules.pullback ι).obj F)).app ⊤ t))) =
    ((Scheme.Modules.pullbackComp (r ≫ first) ι).hom.app F ≫
        (Scheme.Modules.pullbackCongr hq).hom.app F ≫
        (Scheme.Modules.pullbackComp (r ≫ incl) πf).inv.app F).app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction (r ≫ first)).unit.app
        ((Scheme.Modules.pullback ι).obj F)).app ⊤ t)
  rw [← hc]
  rfl
end ArithCoh.Faltings.RiemannRochConstruction.TraceFrameCarrier

namespace ArithCoh.Faltings.RiemannRochConstruction.TraceFrameCarrier
/-- Copy of Codex's private `ResidueIntrinsicPoint.pointUnit_restrict`. -/
theorem pointUnit_restrict {X : Scheme.{0}} (F : X.Modules)
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (U : X.Opens)
    (hr : Set.range p ⊆ (U : Set X)) (s : Γ(F,⊤)) :
    ((Scheme.Modules.pullback p).obj F).presheaf.map
        (homOfLE (show ⊤ ≤ p ⁻¹ᵁ U from fun x _ => hr ⟨x,rfl⟩)).op
      (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F).app U
        (F.presheaf.map (homOfLE le_top).op s)) =
    ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F).app ⊤ s := by
  let η := (Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F
  have hn := ConcreteCategory.congr_hom
    ((Scheme.Modules.Hom.mapPresheaf η).naturality (homOfLE (le_top : U ≤ ⊤)).op) s
  change η.app U (F.presheaf.map (homOfLE le_top).op s) =
    ((Scheme.Modules.pullback p).obj F).presheaf.map
      (homOfLE (p.preimage_mono (le_top : U ≤ ⊤))).op (η.app ⊤ s) at hn
  rw [hn, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  exact ConcreteCategory.congr_hom (((Scheme.Modules.pullback p).obj F).presheaf.map_id _) _
end ArithCoh.Faltings.RiemannRochConstruction.TraceFrameCarrier

/-! ### The concrete carrier at a support point -/
open NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.Archimedean ArithCoh.SheafCoh ArithCoh.ClosedImmersion
open scoped TensorProduct
set_option quotPrecheck false
local macro "carrierEval%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualRestrictionPointEvaluationEquiv
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "carrierSectionsApply%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRROriginalQuotientH0StoredFunctionApplication01
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticComplexQuotientH0Sections_support_apply)
local macro "carrierSupportH0Apply%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalSupportH0SectionsApplyCheck
    `ArithCoh.Faltings.RiemannRochConstruction.originalSupportH0Sections_apply)
namespace ArithCoh.Faltings.RiemannRochConstruction
open TraceFrameCarrier
attribute [local instance] actualBasicSectionsCoordinateAlgebra RestrictScalars.moduleOrig
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (σ : K →+* ℂ)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "S" => arithmeticSerreTarget C (immersionIdealSheaf E.ι) E.cartier
local notation "hS" => arithmeticSerreTarget_locallyRankOne C (immersionIdealSheaf E.ι) E.cartier
local notation "L" => (Scheme.Modules.pullback E.ι).obj S
local notation "Γp" => moduleSpecΓFunctor (R := CommRingCat.of ℂ)
local instance carrierGenericField :
    Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E
local instance carrierGenericFinite :
    FiniteDimensional K (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_finite C.toProjectiveFlatRelativeCurve E
local instance carrierGenericSeparable :
    Algebra.IsSeparable K (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_separable C.toProjectiveFlatRelativeCurve E
attribute [local instance] coordinateAlgebra
variable (j : actualHorizontalResidueSupportIndex C E σ)

/-- The carrier: native E-then-point fibre → our point fibre of `complexLine S`. -/
def actualRRTraceFrameCarrier :
    actualHorizontalResiduePointFibre C E σ j ≃ₗ[ℂ]
      GeometricComplexPointFibre (complexLine C₀ σ S) (primeHorizontalOriginalPoint C₀ E σ j).val :=
  ((Γp).mapIso ((Scheme.Modules.pullbackComp (actualHorizontalResidueDivisorPoint C E σ j) E.ι).app S ≪≫
    (Scheme.Modules.pullbackCongr (actualHorizontalResidueDivisorPoint_arithmetic C E σ j).symm).app S ≪≫
    (Scheme.Modules.pullbackComp (primeHorizontalOriginalPoint C₀ E σ j).val
      (complexFibreι C₀ σ)).symm.app S)).toLinearEquiv

theorem actualRRTraceFrameCarrier_apply (v : actualHorizontalResiduePointFibre C E σ j) :
    actualRRTraceFrameCarrier C E σ j v =
      ((Γp).mapIso ((Scheme.Modules.pullbackComp (actualHorizontalResidueDivisorPoint C E σ j) E.ι).app S ≪≫
        (Scheme.Modules.pullbackCongr (actualHorizontalResidueDivisorPoint_arithmetic C E σ j).symm).app S ≪≫
        (Scheme.Modules.pullbackComp (primeHorizontalOriginalPoint C₀ E σ j).val
          (complexFibreι C₀ σ)).symm.app S)).hom v := rfl

/-- Native integral sections: the native generic vector is the point value of the
genuine global section. -/
theorem actualRRTraceFrameNative_tmul (k : actualResidueFrameIndex C)
    (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
    (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
    (hj : V.1 ≤ C.regularImmersion.U k.1)
    (ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1)
    [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)] (w : actualHorizontalResidueH0 C E) :
    actualHorizontalResidueH0PointGenericVector C E σ k V hV hj ha j (1 ⊗ₜ[𝓞 K] w) =
      ((Scheme.Modules.pullbackPushforwardAdjunction (actualHorizontalResidueDivisorPoint C E σ j)).unit.app
        L).app ⊤ (H0AddEquiv (modAb L) ⊤ w) := by
  rw [actualHorizontalResidueH0PointGenericVector_native]
  letI : Nonempty (E.ι ⁻¹ᵁ actualResidueFrameOpen C E k) :=
    actualHorizontalResidueRestrictionFrame_nonempty C E k V hV
  exact pointUnit_restrict (actualHorizontalResidueRestriction C E)
    (actualHorizontalResidueDivisorPoint C E σ j) (E.ι ⁻¹ᵁ actualResidueFrameOpen C E k)
    (actualHorizontalResidueDivisorPoint_range_open C E σ j _) _

set_option maxHeartbeats 1000000 in
/-- Our support evaluation of a pure native integral vector is the carrier image
of the point value of its genuine section. -/
theorem actualRRTraceFrameEval_tmul (w : actualHorizontalResidueH0 C E) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualRRRestrictionPointEvaluation C₀ E σ S j
        (originalSupportedCanonicalPointScalarExtension C₀ E S hS σ
          ((1 : ℂ) ⊗ₜ[K] ((1 : K) ⊗ₜ[𝓞 K] w))) =
      actualRRTraceFrameCarrier C E σ j
        (((Scheme.Modules.pullbackPushforwardAdjunction
          (actualHorizontalResidueDivisorPoint C E σ j)).unit.app L).app ⊤
            (H0AddEquiv (modAb L) ⊤ w)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  unfold originalSupportedCanonicalPointScalarExtension
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul,
    LinearEquiv.baseChange_tmul]
  have ht : H0AddEquiv (modAb (restrictQuot E.ι S)) ⊤
      ((originalSupportedQuotientEquiv C₀ E S).symm w) = H0AddEquiv (modAb L) ⊤ w := by
    rw [← frrClosedImmersionOverBaseH0_sections E.ι L C.f
      ((originalSupportedQuotientEquiv C₀ E S).symm w)]
    exact congrArg (H0AddEquiv (modAb L) ⊤)
      ((originalSupportedQuotientEquiv C₀ E S).apply_symm_apply w)
  rw [(carrierEval% actualRRRestrictionPointEvaluation_fun) C₀ E σ S j,
    (carrierEval% actualRRRestrictionSectionsPointFun.eq_1),
    (carrierEval% actualRRRestrictionSupportFibreIso.eq_1),
    (carrierSectionsApply%) C₀ σ E S, (carrierSupportH0Apply%),
    arithmeticOriginalQuotientH0_tmul C₀ σ E S hS 1, map_one, one_smul, ht,
    actualRRTraceFrameCarrier_apply,
    show arithmeticComplexSupportCoefficientIso C₀ σ E S =
      (Scheme.Modules.pullbackComp (arithmeticComplexSupportFirst C₀ σ E) E.ι ≪≫
        Scheme.Modules.pullbackCongr (arithmeticComplexSupportInclusion_first C₀ σ E).symm ≪≫
        (Scheme.Modules.pullbackComp (arithmeticComplexSupportInclusion C₀ σ E)
          (complexFibreι C₀ σ)).symm).app S from rfl]
  dsimp only
  exact point_coeff_unit E.ι (complexFibreι C₀ σ) (arithmeticComplexSupportInclusion C₀ σ E)
    (arithmeticComplexSupportFirst C₀ σ E) (arithmeticComplexSupportInclusion_first C₀ σ E) S
    (actualRRRestrictionSupportPoint C₀ E σ j) (primeHorizontalOriginalPoint C₀ E σ j).val
    (actualRRRestrictionPointEvaluation._proof_5 C₀ E σ j)
    (actualHorizontalResidueDivisorPoint C E σ j) (actualRRRestrictionSupportPoint_first C E σ j)
    (actualHorizontalResidueDivisorPoint_arithmetic C E σ j).symm _

end ArithCoh.Faltings.RiemannRochConstruction
