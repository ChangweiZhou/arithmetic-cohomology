import FaltingsRROriginalCartierPrimalPointBoundary
import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-! SOURCE ONLY / UNCOMPILED. The ORIGINAL primal supported quotient on
all literal complex cone classes. Its arithmetic map is the same strict
augmentation and descShortComplex; its complex comparison is the existing
coefficient cone. Invertibility uses the two actual augmentation quasiisos,
not rank or an assumed supported pairing. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex NumberField
open CategoryTheory.Pretriangulated CochainComplex
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.PNSerre ArithCoh.PNCoh ArithCoh.Projective ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps
open ArithCoh.Archimedean ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open scoped TensorProduct nonZeroDivisors
local macro "primalQuotientSmart%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierPrimalSmartBoundary
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "primalQuotientHR%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierFiniteHR
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
local notation "R" => 𝓞 K
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "hO" => locallyRankOne_unit C.X
local notation "I" => immersionIdealSheaf E.ι
local notation "F₀" => (Scheme.Modules.pushforward C.embedding).obj I
local notation "G₀" => (Scheme.Modules.pushforward C.embedding).obj O
local notation "u₀" => (Scheme.Modules.pushforward C.embedding).map (immersionIdealInclusion E.ι)
local instance : (F₀).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C I E.cartier
local instance : (G₀).IsFinitePresentation := s3bArithmeticSource_isFinitePresentation C O hO
local notation "r" => originalCartierPrimalTotalArrow C E.ι E.cartier
local notation "CPR" => mappingCone r
local notation "CZ" => serreSheafCechFunctorZ R C.dimension
local notation "S" => curveInsertionSheafSequence C₀ E O
local notation "SZ" => (S).map CZ
local notation "qR" => originalCartierPrimalInsertionConeQuotientTotal C E

/-- The actual augmentation-cone map is a quasi-isomorphism. This is just
the existing triangle five lemma applied to its two actual augmentations. -/
theorem originalCartierPrimalConeRight_quasiIso :
    QuasiIso (originalCartierPrimalConeRight C E.ι E.cartier) := by
  letI := HasDerivedCategory.standard (ModuleCat R)
  let a := commonTwistAugmentationCech R C.dimension F₀ G₀ u₀ C.dimension_pos
  let b := s3bAugmentation R C.dimension G₀ C.dimension_pos
  let T := originalCartierPrimalCechRow C E.ι
  let t := mappingCone.triangleMap r T.f a b
    (originalCartierPrimalAugmentation_square C E.ι E.cartier)
  have ha : QuasiIso a := commonTwistAugmentationCech_quasiIso
    R C.dimension F₀ G₀ u₀ C.dimension_pos
  have hb : QuasiIso b := s3bAugmentation_quasiIso R C.dimension G₀ C.dimension_pos
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso _).1
  change IsIso ((DerivedCategory.Q.mapTriangle.map t).hom₃)
  apply isIso₃_of_isIso₁₂ (DerivedCategory.Q.mapTriangle.map t)
  · exact (DerivedCategory.mem_distTriang_iff _).2 ⟨_,_,r,⟨Iso.refl _⟩⟩
  · exact (DerivedCategory.mem_distTriang_iff _).2 ⟨_,_,T.f,⟨Iso.refl _⟩⟩
  · exact (DerivedCategory.isIso_Q_map_iff_quasiIso a).2 ha
  · exact (DerivedCategory.isIso_Q_map_iff_quasiIso b).2 hb

private theorem cartierPrimalQuotient_unitRow :
    qR = originalCartierPrimalConeQuotientTotal C E.ι E.cartier ≫
      (((CZ).mapShortComplex.mapIso (originalCartierPrimalUnitRowIso C E)).inv.τ₃) := by
  apply HomologicalComplex.hom_ext
  intro k
  apply (mappingCone.ext_from_iff r (k+1) k rfl _ _).2
  constructor
  ·     simp [originalCartierPrimalInsertionConeQuotientTotal,
      originalCartierPrimalInsertionConeRight,originalCartierPrimalConeQuotientTotal,
      originalCartierPrimalConeRight,mappingCone.map,Category.assoc]
  · simp [originalCartierPrimalInsertionConeQuotientTotal,
      originalCartierPrimalInsertionConeRight,originalCartierPrimalConeQuotientTotal,
      originalCartierPrimalConeRight,mappingCone.map,Category.assoc,
      (((CZ).mapShortComplex.mapIso (originalCartierPrimalUnitRowIso C E)).inv.comm₂₃)]

/-- In particular the actual quotient receiver covers every supported H0
class; no finite-image assumption is needed later. -/
theorem originalCartierPrimalInsertionConeQuotientTotal_quasiIso : QuasiIso qR := by
  rw [cartierPrimalQuotient_unitRow]
  letI := originalCartierPrimalConeRight_quasiIso C E
  letI := originalCartierPrimalCechConeQuotient_quasiIso C E.ι E.cartier
  letI : QuasiIso (originalCartierPrimalConeQuotientTotal C E.ι E.cartier) :=
    quasiIso_comp _ _
  letI : IsIso (((CZ).mapShortComplex.mapIso (originalCartierPrimalUnitRowIso C E)).inv.τ₃) :=
    inferInstance
  exact quasiIso_comp _ _

variable [IsIntegral E.D] (σ : K →+* ℂ)
local instance : Algebra K ℂ := σ.toAlgebra
local instance : Algebra R ℂ := (σ.comp (algebraMap R K)).toAlgebra
local instance : IsScalarTower R K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance : Module.Flat R K := IsLocalization.flat K R⁰
local instance : Module.Flat R ℂ := Module.Flat.trans R K ℂ
local notation "F" => ModuleCat.extendScalars (algebraMap R ℂ)
local notation "BC" => (F).mapHomologicalComplex (ComplexShape.up ℤ)
local instance : PreservesFiniteLimits F :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat (RingHom.flat_algebraMap_iff.mpr inferInstance)
local notation "CP" => originalCartierTotalPrimalCone C E σ
local notation "coef" => originalCartierPrimalConeCoefficients C E σ
local notation "Z" => LinearMap.ker ((CPR).d 0 1).hom
local notation "Q" => restrictQuot E.ι O
local notation "ρ" => baseAction (pnBase R C.dimension) (S).X₃
local notation "U" => pnSys R C.dimension
local notation "φ" => baseHom (complexFibreMap C₀ σ)
local notation "ι" => arithmeticComplexSupportInclusion C₀ σ E
local notation "S0" => insertionSequence ι (complexLine C₀ σ O)

private def cartierPrimalQuotientH0Data :
    (((BC).obj (SZ).X₃).sc 0).LeftHomologyData := by
  change ((((SZ).X₃).sc' (-1) 0 1).map F).LeftHomologyData
  exact (HomologicalComplex.extend.leftHomologyData (sheafCechComplex ρ U)
    ComplexShape.embeddingUpNat (i := 0) (j := 0) (k := 1)
    (by rfl) (by rfl) (by simp) (by rfl) (by simp)
    (fullCechH0Data ρ U)).map F

/-- The original supported H0 coordinate of its scalar-extended Cech
complex. Both unit changes remain inside arithmeticOriginalQuotientH0. -/
def originalCartierPrimalQuotientCechPointH0 :
    ((BC).obj (SZ).X₃).homology 0 ≃ₗ[ℂ] HR φ (S0).X₃ 0 :=
  (cartierPrimalQuotientH0Data C E σ).homologyIso.toLinearEquiv.trans
    (((fullCechTruncationKernelEquiv ρ U).symm.baseChange R ℂ _ _).trans
      (((commonCechTruncationH0 C₀ Q).baseChange R ℂ _ _).trans
        (arithmeticOriginalQuotientH0 C₀ σ E O hO)))

/-- The actual point quotient on ALL original complex cone homology. -/
def originalCartierPrimalConeQuotientPointH0 :
    (CP).homology 0 ≃ₗ[ℂ] HR φ (S0).X₃ 0 := by
  letI := originalCartierPrimalConeCoefficients_homologyMap_isIso C E σ
  letI := originalCartierPrimalInsertionConeQuotientTotal_quasiIso C E
  letI : QuasiIso ((BC).map qR) := inferInstance
  exact (asIso (homologyMap coef 0)).symm.toLinearEquiv.trans
    ((asIso (homologyMap ((BC).map qR) 0)).toLinearEquiv.trans
      (originalCartierPrimalQuotientCechPointH0 C E σ))

/-- The actual complex cone cycle produced by scalar extension of its
original arithmetic cycle module. This is not a choice of representative. -/
def originalCartierPrimalTensorCycle : (ℂ ⊗[R] Z) →ₗ[ℂ] (CP).X 0 :=
  ((coef).f 0).hom.comp (((F).map ((CPR).sc 0).moduleCatLeftHomologyData.i).hom)

theorem originalCartierPrimalTensorCycle_closed (t : ℂ ⊗[R] Z) :
    (CP).d 0 1 (originalCartierPrimalTensorCycle C E σ t) = 0 := by
  have h := congrArg (fun f => f t) (((CPR).sc 0).moduleCatLeftHomologyData.map F).wi
  change ((BC).obj CPR).d 0 1 (((F).map ((CPR).sc 0).moduleCatLeftHomologyData.i) t) = 0 at h
  rw [originalCartierPrimalTensorCycle,LinearMap.comp_apply,
    ← ModuleCat.comp_apply,← HomologicalComplex.Hom.comm,ModuleCat.comp_apply,h,map_zero]

private theorem cartierPrimalQuotient_image_tensor (t : ℂ ⊗[R] Z) :
    ((BC).map qR).f 0 (((F).map ((CPR).sc 0).moduleCatLeftHomologyData.i) t) =
    (cartierPrimalQuotientH0Data C E σ).i
      ((((fullCechTruncationKernelEquiv ρ U).toLinearMap.comp
        (originalCartierPrimalConeQuotientSmart C E)).baseChange ℂ) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simpa only [map_add] using congrArg₂ (·+·) hx hy
  | tmul z x =>
    simp only [ModuleCat.ExtendScalars.map_tmul,
      LinearMap.baseChange_tmul,LinearMap.comp_apply,cartierPrimalQuotientH0Data,
      ShortComplex.LeftHomologyData.map_i,ModuleCat.ExtendScalars.map_tmul]
    apply congrArg (fun a => z ⊗ₜ[R] a)
    apply (primalQuotientSmart% cartierPNCoordinate C (S).X₃ 0).toLinearEquiv.injective
    simp only [originalCartierPrimalInsertionConeQuotientTotal,
      HomologicalComplex.comp_f,ModuleCat.comp_apply,mappingCone.descShortComplex,
      mappingCone.desc,HomologicalComplex.extend.leftHomologyData_i,
      fullCechH0Data,ShortComplex.moduleCatLeftHomologyData,
      originalCartierPrimalConeQuotientSmart,fullCechTruncationKernelEquiv,
      LinearEquiv.coe_ofEq_apply,primalQuotientSmart% cartierPrimalB,
      primalQuotientSmart% cartierPrimalImage]
    simpa only [← ModuleCat.comp_apply,Category.assoc,Iso.inv_hom_id_assoc] using
      congrArg (fun f => f ((primalQuotientSmart% cartierPrimalB) C E x))
        (primalQuotientSmart% cartierPNCoordinate_map C (S).g 0)

/-- The global quotient coordinate reads the SAME original arithmetic
cycle q, not an unrelated class selected by rank or by point trace. -/
theorem originalCartierPrimalConeQuotientPointH0_tensor (t : ℂ ⊗[R] Z) :
    originalCartierPrimalConeQuotientPointH0 C E σ
      (originalCartierTotalCycleClass CP 0 (originalCartierPrimalTensorCycle C E σ t)
        (originalCartierPrimalTensorCycle_closed C E σ t)) =
      originalCartierPrimalTensorCyclesPointH0 C E σ t := by
  let x := ((F).map ((CPR).sc 0).moduleCatLeftHomologyData.i) t
  have hx : ((BC).obj CPR).d 0 1 x = 0 :=
    congrArg (fun f => f t) (((CPR).sc 0).moduleCatLeftHomologyData.map F).wi
  change originalCartierPrimalQuotientCechPointH0 C E σ
    (homologyMap ((BC).map qR) 0
      (inv (homologyMap coef 0)
        (originalCartierTotalCycleClass CP 0 ((coef).f 0 x) _))) = _
  rw [← originalCartierTotalCycleClass_map coef 0 x hx,
    ← ModuleCat.comp_apply,IsIso.hom_inv_id,ModuleCat.id_apply,
    originalCartierTotalCycleClass_map,cartierPrimalQuotient_image_tensor,
    primalQuotientHR% cartierTotalCycleClass_data]
  change originalCartierPrimalQuotientCechPointH0 C E σ
    ((cartierPrimalQuotientH0Data C E σ).homologyIso.inv _) = _
  simp only [originalCartierPrimalQuotientCechPointH0,LinearEquiv.trans_apply,
    CategoryTheory.Iso.toLinearEquiv_apply,← ModuleCat.comp_apply,Iso.inv_hom_id,
    ModuleCat.id_apply,ShortComplex.LeftHomologyData.map_π,fullCechH0Data,
    HomologicalComplex.extend.leftHomologyData_π]
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simpa only [map_add] using congrArg₂ (·+·) hx hy
  | tmul z x =>
    simp only [LinearMap.baseChange_tmul,LinearEquiv.baseChange_tmul,
      LinearMap.comp_apply,LinearEquiv.symm_apply_apply,
      originalCartierPrimalTensorCyclesPointH0,originalCartierPrimalCycleArithmeticH0]
    rfl
end ArithCoh.Faltings.RiemannRochConstruction
