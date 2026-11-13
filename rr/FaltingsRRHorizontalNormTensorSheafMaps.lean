import FaltingsRRHorizontalNormTensorMaps
import FaltingsRRHorizontalAffineGammaLift
import FaltingsRRHorizontalTensorPullbackNaturality
import FaltingsRRActualRestrictionMapNaturality

/-! SOURCE ONLY / UNCOMPILED. Attach the fixed ideal representation to actual
E-sheaf morphisms. No ideal is chosen here: actualRRNormTensorIdealData is
used literally in both maps. The tensor source is the original chart map. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SerreLambda ArithCoh.Geom ArithCoh.ClosedImmersion
open ArithCoh.Archimedean.ThetaFamily ArithCoh.TwistGeneration
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization
open scoped Classical TensorProduct
attribute [local instance] RestrictScalars.moduleOrig
namespace ArithCoh.Faltings.RiemannRochConstruction
local instance (X : Scheme.{0}) : CategoryTheory.MonoidalCategory
    (PresheafOfModules.{0} X.ringCatSheaf.val) :=
  PresheafOfModules.monoidalCategory (R := X.presheaf)

/-- The actual right unit is induced by the actual presheaf right unitor. -/
theorem actualRRSheafTensorRightUnit_section {X : Scheme.{0}} (F : X.Modules)
    (W : X.Opens) (x : Γ(F, W))
    (y : Γ(SheafOfModules.unit X.ringCatSheaf, W)) :
    (sheafTensorRightUnitIso F).hom.app W
      (sheafTensorSection F (SheafOfModules.unit X.ringCatSheaf) W
        (x ⊗ₜ[Γ(X, W)] y)) = (unitFrame W).e W le_rfl y • x := by
  exact sheafTensorRightUnitIso_tmul F W x y

/-- The original isomorphism transport has the same literal H0 section map. -/
theorem actualRRH0Iso_sections
    {R : Type} [CommRing R] {X : Scheme.{0}} (φ : R →+* Γ(X, ⊤))
    {F G : X.Modules} (e : F ≅ G) (x : HR φ F 0) :
    H0AddEquiv (modAb G) ⊤ (ArithCoh.PNCoh.HR_linearEquiv_of_iso φ e 0 x) =
      e.hom.app ⊤ (H0AddEquiv (modAb F) ⊤ x) :=
  H0AddEquiv_comp_mk₀ ⊤ x ((moduleSheafToAb X).map e.hom)

section ActualMaps
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M)
local instance : Algebra (𝓞 K) Γ(E.D, ⊤) := (baseHom (E.ι ≫ C.f)).toAlgebra
local instance : IsAffine E.D := isAffine_of_isAffineHom (E.ι ≫ C.f)
local instance : CompactSpace C.X := ArithCoh.ClosedImmersion.arithmeticCurve_compactSpace C
local notation "a" => actualRRNormTensorFrames C L M hL hM
local instance : Fintype (a).ι := (a).fintype
local notation "BD" => ↑(E.D.presheaf.obj (Opposite.op ⊤))
local notation "V" => fun i : (a).ι => E.ι ⁻¹ᵁ (a).U i
local notation "kL" => pullbackCocycle E.ι (lineFrameCocycle (a).U (a).A)
local notation "kM" => pullbackCocycle E.ι (lineFrameCocycle (a).U (a).B)
local notation "kLM" => pullbackCocycle E.ι
  (productChartCocycle (lineFrameCocycle (a).U (a).A) (lineFrameCocycle (a).U (a).B))
local notation "P" => RestrictScalars (𝓞 K) BD Γ(chartModule V kL, ⊤)
local notation "Q" => RestrictScalars (𝓞 K) BD Γ(chartModule V kM, ⊤)
local notation "I" => (actualRRNormTensorIdealData C E L M hL hM).1
local notation "eQ" => (actualRRNormTensorIdealData C E L M hL hM).2
local notation "R[" N "]" => (Scheme.Modules.pullback E.ι).obj N
local notation "U" => SheafOfModules.unit E.D.ringCatSheaf
local notation "φ" => baseHom (E.ι ≫ C.f)
local notation "LM" => sheafTensor L M
local notation "cL" => actualRRNormTensorLeftChart C E L M hL hM
local notation "cM" => actualRRNormTensorRightChart C E L M hL hM
local notation "cLM" => actualRRNormTensorProductChart C E L M hL hM
local notation "c" => actualRRNormTensorChartMultiplication C E L M hL hM
local notation "CT" => chartTensorIso
  (pullbackCocycle_product_transition E.ι
    (lineFrameCocycle (a).U (a).A) (lineFrameCocycle (a).U (a).B))
  (preimage_iSup_eq_top E.ι (a).cover)

omit [NumberField K] in
theorem actualRRIso_hom_inv_app {X : Scheme.{0}} {M N : X.Modules} (e : M ≅ N)
    (W : X.Opens) (v : Γ(N, W)) : e.hom.app W (e.inv.app W v) = v :=
  (appLinearEquiv e W).apply_symm_apply v

omit [NumberField K] in
theorem actualRRAppLinearEquiv_inv_app {X : Scheme.{0}} {M N : X.Modules} (e : M ≅ N)
    (W : X.Opens) (v : Γ(N, W)) : appLinearEquiv e W (e.inv.app W v) = v :=
  (appLinearEquiv e W).apply_symm_apply v

omit [NumberField K] in
theorem actualRRIso_inv_hom_app {X : Scheme.{0}} {M N : X.Modules} (e : M ≅ N)
    (W : X.Opens) (v : Γ(M, W)) : e.inv.app W (e.hom.app W v) = v :=
  (appLinearEquiv e W).symm_apply_apply v

/-- The SAME ideal functional, now on actual sections of M|E and O_E. -/
def actualRRNormTensorRightSectionMap :
    letI : R[M].IsQuasicoherent := isQuasicoherent_of_localRankOneFrames _ (pullback_locallyRankOne E.ι M hM)
    Γ(R[M], ⊤) →ₗ[BD] Γ(U, ⊤) :=
  letI : R[M].IsQuasicoherent := isQuasicoherent_of_localRankOneFrames _ (pullback_locallyRankOne E.ι M hM)
 
  ((unitFrame (⊤ : E.D.Opens)).e ⊤ le_rfl).symm.toLinearMap ∘ₗ
    (I).subtype ∘ₗ (eQ).toLinearMap ∘ₗ (rsLinearEquiv (𝓞 K) BD _).symm.toLinearMap ∘ₗ
      (appLinearEquiv cM ⊤).toLinearMap

/-- Lift on E's own affine model, not by an ambient-X extension. -/
def actualRRNormTensorRightSheafMap :
    letI : R[M].IsQuasicoherent := isQuasicoherent_of_localRankOneFrames _ (pullback_locallyRankOne E.ι M hM)
    R[M] ⟶ U :=
  letI : R[M].IsQuasicoherent := isQuasicoherent_of_localRankOneFrames _ (pullback_locallyRankOne E.ι M hM)
 
  actualRRAffineSectionMap R[M] U (actualRRNormTensorRightSectionMap C E L M hL hM)

theorem actualRRNormTensorRightSheafMap_sections (x : Γ(R[M], ⊤)) :
    letI : R[M].IsQuasicoherent := isQuasicoherent_of_localRankOneFrames _ (pullback_locallyRankOne E.ι M hM)
    (actualRRNormTensorRightSheafMap C E L M hL hM).app ⊤ x =
      actualRRNormTensorRightSectionMap C E L M hL hM x :=
  letI : R[M].IsQuasicoherent := isQuasicoherent_of_localRankOneFrames _ (pullback_locallyRankOne E.ι M hM)
 
  actualRRAffineSectionMap_apply _ _ _ x

/-- Tensor the SAME actual morphism, using the normalized original tensor
pullback comparison and the actual right unitor. -/
def actualRRNormTensorProductSheafMap :
    letI : R[M].IsQuasicoherent := isQuasicoherent_of_localRankOneFrames _ (pullback_locallyRankOne E.ι M hM)
    R[LM] ⟶ R[L] :=
  letI : R[M].IsQuasicoherent := isQuasicoherent_of_localRankOneFrames _ (pullback_locallyRankOne E.ι M hM)
 
  (lineTensorPullbackIso E.ι L M hL hM).hom ≫
    sheafTensorMap (𝟙 R[L]) (actualRRNormTensorRightSheafMap C E L M hL hM) ≫
      (sheafTensorRightUnitIso R[L]).hom

/-- The original tensor-pullback map uses precisely the three norm charts. -/
theorem actualRRNormTensor_chart_square :
    letI : R[M].IsQuasicoherent := isQuasicoherent_of_localRankOneFrames _ (pullback_locallyRankOne E.ι M hM)
    (lineTensorPullbackIso E.ι L M hL hM).hom ≫
      (sheafTensorIso cL cM).hom ≫
        (chartTensorIso
          (pullbackCocycle_product_transition E.ι
            (lineFrameCocycle (a).U (a).A) (lineFrameCocycle (a).U (a).B))
          (preimage_iSup_eq_top E.ι (a).cover)).hom = (cLM).hom := by
  letI : R[M].IsQuasicoherent := isQuasicoherent_of_localRankOneFrames _ (pullback_locallyRankOne E.ι M hM)
  rw [actualRRLineTensorPullback_eq_original E.ι L M hL hM (a).U (a).A (a).B (a).cover]
  simp only [originalTensorPullbackIso, originalPulledTensorFrameIso,
    originalLinePullbackFrameIso, tensorLineFrameIso,
    actualRRNormTensorLeftChart, actualRRNormTensorRightChart,
    actualRRNormTensorProductChart, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_inv, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- Pure chart tensors read back as their original section product. -/
theorem actualRRNormTensorProductSheafMap_chart_tmul (x : P) (y : Q) :
    letI : R[M].IsQuasicoherent := isQuasicoherent_of_localRankOneFrames _ (pullback_locallyRankOne E.ι M hM)
    (cL).hom.app ⊤
      ((actualRRNormTensorProductSheafMap C E L M hL hM).app ⊤
        ((cLM).inv.app ⊤ (c (x ⊗ₜ[BD] y)))) =
      (I).subtype (eQ y) • x := by
  letI : R[M].IsQuasicoherent := isQuasicoherent_of_localRankOneFrames _ (pullback_locallyRankOne E.ι M hM)
  have hc : c (x ⊗ₜ[BD] y) =
      (chartTensorIso
        (pullbackCocycle_product_transition E.ι
          (lineFrameCocycle (a).U (a).A) (lineFrameCocycle (a).U (a).B))
        (preimage_iSup_eq_top E.ι (a).cover)).hom.app ⊤
          (sheafTensorSection (chartModule V kL) (chartModule V kM) ⊤
            (x ⊗ₜ[BD] y)) := by
    rw [chartTensorIso_section]
    rfl
  have ht : (lineTensorPullbackIso E.ι L M hL hM).hom.app ⊤
      ((cLM).inv.app ⊤ (c (x ⊗ₜ[BD] y))) =
    sheafTensorSection R[L] R[M] ⊤
      ((cL).inv.app ⊤ x ⊗ₜ[BD] (cM).inv.app ⊤ y) := by
    have hiso : cLM = (lineTensorPullbackIso E.ι L M hL hM) ≪≫
        sheafTensorIso cL cM ≪≫ CT :=
      Iso.ext (actualRRNormTensor_chart_square C E L M hL hM).symm
    rw [hiso, hc]
    simp only [Iso.trans_inv, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    rw [actualRRIso_inv_hom_app, actualRRIso_hom_inv_app]
    exact sheafTensorSection_map (cL).inv (cM).inv ⊤ x y
  change (cL).hom.app ⊤ ((sheafTensorRightUnitIso R[L]).hom.app ⊤
    ((sheafTensorMap (𝟙 R[L]) (actualRRNormTensorRightSheafMap C E L M hL hM)).app ⊤
      ((lineTensorPullbackIso E.ι L M hL hM).hom.app ⊤ _))) = _
  rw [ht, sheafTensorSection_map, actualRRSheafTensorRightUnit_section,
    actualRRNormTensorRightSheafMap_sections]
  simp only [actualRRNormTensorRightSectionMap, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    Scheme.Modules.Hom.app_smul, ← Scheme.Modules.Hom.comp_app,
    Iso.inv_hom_id, Scheme.Modules.Hom.id_app, ModuleCat.id_apply]
  simp only [ConcreteCategory.id_apply]
  exact congrArg₂ (fun v w =>
      (I).subtype (eQ ((rsLinearEquiv (𝓞 K) BD Γ(chartModule V kM, ⊤)).symm v)) • w)
    (actualRRAppLinearEquiv_inv_app (cM) ⊤ _) (actualRRIso_hom_inv_app (cL) ⊤ _)

/-- Equality with the retained finite Q map on its ORIGINAL HR0 carrier. -/
theorem actualRRNormTensorRightSheafMap_H0 :
    letI : R[M].IsQuasicoherent := isQuasicoherent_of_localRankOneFrames _ (pullback_locallyRankOne E.ι M hM)
    cohomologyLinearMap φ (actualRRNormTensorRightSheafMap C E L M hL hM) 0 =
      actualRRNormTensorRightMap C E L M hL hM := by
  letI : R[M].IsQuasicoherent := isQuasicoherent_of_localRankOneFrames _ (pullback_locallyRankOne E.ι M hM)
  ext x
  apply (actualRRNormTensorUnitH0Equiv C E).injective
  have hu : ∀ v, actualRRNormTensorUnitH0Equiv C E v =
      (unitFrame (⊤ : E.D.Opens)).e ⊤ le_rfl (H0AddEquiv (modAb U) ⊤ v) := fun v => rfl
  have hq : ∀ v, actualRRNormTensorRightH0Equiv C E L M hL hM v =
      (cM).hom.app ⊤ (H0AddEquiv (modAb R[M]) ⊤ v) := fun v =>
    actualRRH0Iso_sections φ (cM) v
  rw [hu, actualRRH0Map_sections, actualRRNormTensorRightSheafMap_sections]
  simp only [actualRRNormTensorRightMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, LinearEquiv.trans_apply,
    LinearEquiv.restrictScalars_apply, LinearMap.restrictScalars_apply, hq,
    actualRRNormTensorRightSectionMap]
  rfl

set_option maxHeartbeats 1000000 in
/-- Equality with the retained finite P-tensored map. Bijectivity of the
actual chartMul is used only to reduce global sections to finite sums of
actual pure tensors; no tensor sheafification surjectivity is assumed. -/
theorem actualRRNormTensorProductSheafMap_H0 :
    letI : R[M].IsQuasicoherent := isQuasicoherent_of_localRankOneFrames _ (pullback_locallyRankOne E.ι M hM)
    cohomologyLinearMap φ (actualRRNormTensorProductSheafMap C E L M hL hM) 0 =
      actualRRNormTensorProductMap C E L M hL hM := by
  letI : R[M].IsQuasicoherent := isQuasicoherent_of_localRankOneFrames _ (pullback_locallyRankOne E.ι M hM)
  ext x
  apply (actualRRNormTensorLeftH0Equiv C E L M hL hM).injective
  suffices hh : ∀ t,
      (cL).hom.app ⊤ ((actualRRNormTensorProductSheafMap C E L M hL hM).app ⊤
        ((cLM).inv.app ⊤ (c t))) =
      (TensorProduct.rid BD P) (((I).subtype.lTensor P) (((eQ).lTensor P) t)) by
    let z := actualRRNormTensorProductH0Equiv C E L M hL hM x
    have hl : ∀ v, actualRRNormTensorLeftH0Equiv C E L M hL hM v =
        (cL).hom.app ⊤ (H0AddEquiv (modAb R[L]) ⊤ v) := fun v =>
      actualRRH0Iso_sections φ (cL) v
    have hp : z = (cLM).hom.app ⊤ (H0AddEquiv (modAb R[LM]) ⊤ x) :=
      actualRRH0Iso_sections φ (cLM) x
    have hz : H0AddEquiv (modAb R[LM]) ⊤ x = (cLM).inv.app ⊤ (c ((c).symm z)) := by
      rw [LinearEquiv.apply_symm_apply, hp, actualRRIso_inv_hom_app]
    have hr : actualRRNormTensorLeftH0Equiv C E L M hL hM
        (actualRRNormTensorProductMap C E L M hL hM x) =
        (TensorProduct.rid BD P) (((I).subtype.lTensor P) (((eQ).lTensor P) ((c).symm z))) := by
      simp only [actualRRNormTensorProductMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.symm_symm,
        LinearEquiv.trans_apply]
      rfl
    rw [hr, hl, actualRRH0Map_sections, hz]
    exact hh _
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y =>
      simpa only [TensorProduct.rid_tmul, LinearMap.lTensor_tmul,
        LinearEquiv.lTensor_tmul] using
        actualRRNormTensorProductSheafMap_chart_tmul C E L M hL hM x y
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
end ActualMaps
end ArithCoh.Faltings.RiemannRochConstruction
